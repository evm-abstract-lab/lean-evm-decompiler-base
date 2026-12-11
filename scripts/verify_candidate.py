#!/usr/bin/env python3
"""Base-owned full-trace acceptance, independent of candidate Lake/CI commands.

Run this from a trusted checkout at the externally selected base revision. It
uses committed source blobs, fresh build products, a fixed theorem, a fixed
axiom policy, a precompiled proof auditor, and Lean's fresh checker. It is not a sandbox for hostile Lean
metaprograms; run unreviewed submissions in a disposable, unprivileged runner.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
import tomllib


BASE_PACKAGE = "lean_evm_decompiler_base"
BASE_URL = "https://github.com/evm-abstract-lab/lean-evm-decompiler-base"
HIR_PACKAGE = "lean_evm_ir"
LANG_URL = "https://github.com/evm-abstract-lab/lean-evm-lang"
HIR_URL = "https://github.com/evm-abstract-lab/lean-evm-ir"
EVM_URL = "https://github.com/evm-abstract-lab/evm-semantics"
MODULE = "DecompilerBaseAcceptance"
RESERVED_ROOTS = {"DecompilerBase", "EvmIR", "EvmLang", MODULE, "VerificationAudit", "EvmSemantics", "Batteries", "Init", "Lean", "Lake", "Std"}
ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


class Rejected(RuntimeError):
    """The candidate does not satisfy the fixed acceptance policy."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise Rejected(message)


def git(repository: Path, *args: str, data: bytes | None = None) -> bytes:
    return subprocess.run(
        ["git", "--no-replace-objects", "-C", str(repository), *args], input=data,
        check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    ).stdout


def snapshot(repository: Path, revision: str) -> dict[str, bytes]:
    """Read exact Git blobs, ignoring working files, .lake caches and archive filters."""
    require(re.fullmatch(r"[0-9a-f]{40}", revision) is not None,
            "revisions must be full lowercase 40-character commit IDs")
    actual = git(repository, "rev-parse", "--verify", revision + "^{commit}").decode().strip()
    require(actual == revision, "the requested object is not that exact commit")
    entries: list[tuple[str, str]] = []
    for record in git(repository, "ls-tree", "-r", "-z", revision).split(b"\0"):
        if not record:
            continue
        metadata, raw_path = record.split(b"\t", 1)
        mode, kind, object_id = metadata.decode().split()
        path = raw_path.decode("utf-8")
        parts = PurePosixPath(path).parts
        require(path == PurePosixPath(path).as_posix() and not path.startswith("/")
                and ".." not in parts and all(part.lower() != ".git" for part in parts),
                f"unsafe tracked path: {path}")
        require(kind == "blob" and mode in {"100644", "100755"},
                f"symlinks and submodules are not accepted: {path}")
        entries.append((path, object_id))
    ids = list(dict.fromkeys(object_id for _, object_id in entries))
    raw = git(repository, "cat-file", "--batch", data=("\n".join(ids) + "\n").encode())
    blobs: dict[str, bytes] = {}
    offset = 0
    for object_id in ids:
        end = raw.index(b"\n", offset)
        returned_id, kind, size = raw[offset:end].decode().split()
        require(returned_id == object_id and kind == "blob", "unexpected Git object response")
        start = end + 1
        offset = start + int(size)
        blobs[object_id] = raw[start:offset]
        require(raw[offset:offset + 1] == b"\n", "invalid Git batch boundary")
        offset += 1
    return {path: blobs[object_id] for path, object_id in entries}


def parse_json(files: dict[str, bytes], path: str) -> dict:
    require(path in files, f"missing {path}")
    return json.loads(files[path])


def trusted_dependencies(base: dict[str, bytes]) -> dict[str, dict]:
    packages = parse_json(base, "lake-manifest.json")["packages"]
    require(len({p["name"] for p in packages}) == len(packages), "duplicate trusted dependency names")
    for package in packages:
        require(package["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", package["rev"]),
                "trusted dependencies must use exact Git commits")
    dependencies = {p["name"]: p for p in packages}
    require(HIR_PACKAGE in dependencies and dependencies[HIR_PACKAGE]["url"] == HIR_URL,
            "trusted base must pin the independent HIR repository")
    require("evm_semantics" in dependencies and dependencies["evm_semantics"]["url"] == EVM_URL,
            "trusted base must pin the organization EVM model fork")
    require("lean_evm_lang" in dependencies and dependencies["lean_evm_lang"]["url"] == LANG_URL,
            "trusted base must pin the independent text language")
    return dependencies


def preflight(base: dict[str, bytes], candidate: dict[str, bytes], base_revision: str) -> None:
    require(candidate.get("lean-toolchain") == base.get("lean-toolchain"), "candidate changed lean-toolchain")
    require("lakefile.lean" not in candidate, "candidate lakefile.lean is not accepted")
    require("lakefile.toml" in candidate, "missing candidate lakefile.toml")
    config = tomllib.loads(candidate["lakefile.toml"].decode())
    dependencies = trusted_dependencies(base)
    approved = {**dependencies, BASE_PACKAGE: {"url": BASE_URL, "rev": base_revision, "type": "git"}}
    requirements = config.get("require", [])
    require(sum(item.get("name") == BASE_PACKAGE for item in requirements) == 1,
            "candidate must require the semantic base exactly once")
    for dependency in requirements:
        name = dependency.get("name")
        require(name in approved, f"unapproved direct dependency: {name}")
        expected = approved[name]
        require(dependency.get("git") == expected["url"] and dependency.get("rev") == expected["rev"],
                f"candidate changed the approved dependency pin: {name}")
        require(not any(key in dependency for key in ("path", "subDir", "options")),
                f"candidate supplied a dependency override: {name}")
    manifest = parse_json(candidate, "lake-manifest.json")
    packages = manifest["packages"]
    require(len(packages) == len(approved) and {p["name"] for p in packages} == set(approved),
            "candidate dependency closure differs from the approved closure")
    for package in packages:
        expected = approved[package["name"]]
        require(all(package.get(key) == expected[key] for key in ("url", "rev", "type")),
                f"candidate manifest changed dependency: {package['name']}")
        require(package.get("subDir") in (None, ""), "dependency subdirectories are not accepted")
    for path, contents in candidate.items():
        parsed_path = PurePosixPath(path)
        require(path == parsed_path.as_posix() and not parsed_path.is_absolute()
                and ".." not in parsed_path.parts,
                f"candidate path must be canonical and relative: {path}")
        require(all(part.lower() != ".git" for part in parsed_path.parts)
                and parsed_path.parts[0].lower() not in {"base", ".lake"},
                f"candidate uses a reserved verification directory: {path}")
        if not path.endswith(".lean"):
            continue
        root = path.split("/", 1)[0].removesuffix(".lean")
        require(root.lower() not in {name.lower() for name in RESERVED_ROOTS},
                f"candidate shadows a trusted module root: {path}")
        source = contents.decode("utf-8")
        # Scan raw text conservatively: Lean character/raw strings and quoted
        # identifiers must not hide runtime substitutions from a custom lexer.
        forbidden = re.search(r"\b(implemented_by|extern|unsafe|native_decide)\b", source)
        require(forbidden is None,
                f"candidate requires runtime/native-trust review: {path}: {forbidden.group(0) if forbidden else ''}")
    provenance = parse_json(base, "provenance.json")
    require(provenance["schema_version"] == 2, "unsupported boundary provenance schema")
    for item in provenance["files"]:
        require(hashlib.sha256(base[item["path"]]).hexdigest() == item["sha256"],
                f"base boundary provenance mismatch: {item['path']}")
    for item in provenance["compatibility_shims"]:
        legacy = item["path"]
        if legacy in candidate:
            require(candidate[legacy] == f"import {item['module']}\n".encode(),
                    f"legacy semantic module must remain an import-only compatibility shim: {legacy}")


def write_files(destination: Path, files: dict[str, bytes]) -> None:
    for relative, contents in files.items():
        path = destination / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(contents)


def clean_environment() -> dict[str, str]:
    return {key: value for key, value in os.environ.items()
            if not key.startswith(("LEAN_", "LAKE_", "LEANC_")) and key != "ELAN_TOOLCHAIN"}


def run(workspace: Path, log: Path, *args: str) -> None:
    print("verify:", " ".join(args), flush=True)
    with log.open("ab") as output:
        output.write(("\n$ " + " ".join(args) + "\n").encode())
        process = subprocess.run(args, cwd=workspace, env=clean_environment(), stdout=output, stderr=output)
    require(process.returncode == 0, f"command failed ({process.returncode}); see {log}")


def generated_config() -> str:
    return '''name = "decompiler_acceptance"
version = "0.1.0"
defaultTargets = ["DecompilerBaseAcceptance"]

[leanOptions]
autoImplicit = false
warningAsError = true

[[require]]
name = "lean_evm_decompiler_base"
path = "base"

[[lean_lib]]
name = "Decompiler"

[[lean_lib]]
name = "DecompilerBaseAcceptance"
'''


def verify_resolved_dependencies(workspace: Path, base: dict[str, bytes]) -> None:
    actual = json.loads((workspace / "lake-manifest.json").read_text())["packages"]
    expected = trusted_dependencies(base)
    require({p["name"] for p in actual} == {*expected, BASE_PACKAGE}, "fresh dependency closure changed")
    for package in actual:
        if package["name"] == BASE_PACKAGE:
            require(package["type"] == "path" and (workspace / package["dir"]).resolve() == workspace / "base",
                    "fresh workspace did not resolve the trusted base snapshot")
        else:
            approved = expected[package["name"]]
            require(all(package.get(key) == approved[key] for key in ("url", "rev", "type")),
                    f"fresh dependency pin differs: {package['name']}")
            location = workspace / ".lake" / "packages" / package["name"]
            require(git(location, "rev-parse", "HEAD").decode().strip() == approved["rev"],
                    f"dependency checkout differs: {package['name']}")
            require(not git(location, "diff", "HEAD", "--"), f"dependency source changed: {package['name']}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--base-revision", required=True)
    parser.add_argument("--candidate", required=True, type=Path)
    parser.add_argument("--candidate-revision", required=True)
    parser.add_argument("--workdir", type=Path, help="new directory for fresh sources, logs and result.json")
    parser.add_argument("--preflight-only", action="store_true", help="check policy only; never emits acceptance")
    args = parser.parse_args()
    base = snapshot(args.base.resolve(), args.base_revision)
    candidate = snapshot(args.candidate.resolve(), args.candidate_revision)
    require(Path(__file__).read_bytes() == base.get("scripts/verify_candidate.py"),
            "run the verifier from the requested trusted base revision")
    preflight(base, candidate, args.base_revision)
    if args.preflight_only:
        print("Preflight passed. No Lean proof has been accepted.")
        return 0
    if args.workdir:
        workspace = args.workdir.resolve()
        workspace.mkdir(parents=True, exist_ok=False)
    else:
        workspace = Path(tempfile.mkdtemp(prefix="decompiler-acceptance-"))
    print(f"verification workspace: {workspace}", flush=True)
    candidate_lean = {path: data for path, data in candidate.items() if path.endswith(".lean")}
    write_files(workspace, candidate_lean)
    write_files(workspace / "base", base)
    (workspace / "lean-toolchain").write_bytes(base["lean-toolchain"])
    (workspace / "lakefile.toml").write_text(generated_config())
    acceptance = base["verification/Acceptance.lean"]
    (workspace / f"{MODULE}.lean").write_bytes(acceptance)
    log = workspace / "verification.log"
    run(workspace, log, "lake", "--keep-toolchain", "update")
    verify_resolved_dependencies(workspace, base)
    # Build the data-only proof auditor before compiling any candidate source.
    # Its type construction and axiom traversal must not elaborate in an
    # environment affected by candidate macros, instances, or command handlers.
    run(workspace, log, "lake", "--no-cache", "build", f"@{BASE_PACKAGE}/decompiler-proof-audit")
    auditor = workspace / "base" / ".lake" / "build" / "bin" / "decompiler-proof-audit"
    auditor_digest = hashlib.sha256(auditor.read_bytes()).hexdigest()
    run(workspace, log, "lake", "--no-cache", "build", MODULE)
    run(workspace, log, "lake", "env", "leanchecker", "--fresh", MODULE)
    require(hashlib.sha256(auditor.read_bytes()).hexdigest() == auditor_digest,
            "trusted proof auditor changed during candidate compilation")
    run(workspace, log, "lake", "env", str(auditor))
    verify_resolved_dependencies(workspace, base)
    for relative, data in candidate_lean.items():
        require((workspace / relative).read_bytes() == data, f"candidate source changed during build: {relative}")
    for relative, data in base.items():
        require((workspace / "base" / relative).read_bytes() == data, f"trusted base changed during build: {relative}")
    require((workspace / f"{MODULE}.lean").read_bytes() == acceptance, "acceptance target changed during build")
    result = {
        "status": "accepted", "base_revision": args.base_revision,
        "candidate_revision": args.candidate_revision,
        "toolchain": base["lean-toolchain"].decode().strip(),
        "theorems": [f"{MODULE}.all_modes", f"{MODULE}.default_entry", f"{MODULE}.actual_execution",
                     f"{MODULE}.formal_text", f"{MODULE}.formal_wire", f"{MODULE}.expression_wire"],
        "semantic_dependencies": {
            name: {"url": package["url"], "revision": package["rev"]}
            for name, package in trusted_dependencies(base).items()
        },
        "allowed_axioms": ALLOWED_AXIOMS,
        "acceptance_source_sha256": hashlib.sha256(acceptance).hexdigest(),
        "proof_auditor_sha256": auditor_digest,
        "scope": "actual output HIR, optimized executor, typed formal delivery, source/status/text and optional expression of the Lean JSON value; excludes native I/O, UI and auxiliary mappings",
    }
    (workspace / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (Rejected, subprocess.CalledProcessError, KeyError, ValueError, OSError) as error:
        print(f"REJECTED: {error}", file=sys.stderr)
        raise SystemExit(1)
