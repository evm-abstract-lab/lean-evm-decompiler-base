#!/usr/bin/env python3
"""Check the reviewed repository ownership boundary and source provenance.

The former full dependency-closure extraction is archived under migration/.
This migration intentionally changes module ownership and the IR program type;
its semantic preservation is proved in the implementation's LanguageBoundary.
This source check does not replace the fixed Lean acceptance and kernel replay.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


UPSTREAM_COMMIT = "80c9adde9302d768e3d2cb47caa1c344a5362c1b"
CONTRACT_MODULES = {"Audit", "Contract", "Execution", "Observation", "Osaka", "Pass", "Semantics",
                    "Formal/Behavior", "Formal/Step", "Formal/Effects", "Formal/Derive", "Formal/Contract",
                    "Formal/Checkpoints", "Formal/Alignment", "Formal/Equivalence", "Formal/Structured",
                    "Formal/Bridge", "Formal/Navigation", "Formal/Witness", "Formal/StorageWitness"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_file(root, relative):
    path = root / relative
    require(not path.is_symlink(), f"unexpected symlink: {relative}")
    require(path.resolve().is_relative_to(root.resolve()), f"path escapes checkout: {relative}")
    return path.read_bytes()


def check(base, upstream):
    provenance = json.loads(read_file(base, "provenance.json"))
    require(provenance["schema_version"] == 2, "unexpected boundary provenance schema")
    require(provenance["upstream_commit"] == UPSTREAM_COMMIT, "unexpected upstream baseline")
    expected = {f"DecompilerBase/{name}.lean" for name in CONTRACT_MODULES}
    actual = {str(p.relative_to(base)) for p in (base / "DecompilerBase").rglob("*.lean")}
    require(actual == expected, "thin base contains unexpected or missing modules")
    protected = expected | {"DecompilerBase.lean", "VerificationAudit.lean", "StructuredAudit.lean",
                            "verification/Acceptance.lean"}
    require({entry["path"] for entry in provenance["files"]} == protected
            and len(provenance["files"]) == len(protected), "incomplete protected-source manifest")
    for entry in provenance["files"]:
        data = read_file(base, entry["path"])
        require(hashlib.sha256(data).hexdigest() == entry["sha256"],
                f"source SHA-256 mismatch: {entry['path']}")

    # The HIR is a standalone dependency. No base module may import the editable
    # decompiler, including its optimized executor and analysis certificates.
    for path in expected | {"DecompilerBase.lean", "StructuredAudit.lean"}:
        for line in read_file(base, path).decode().splitlines():
            if line.startswith("import "):
                require(re.fullmatch(r"import [A-Za-z_][\w.]*", line) is not None,
                        f"unsupported import syntax in {path}: {line}")
                module = line.split()[1]
                require(not module.startswith("Decompiler."),
                        f"implementation import in contract base: {path}: {module}")
                if module.startswith("DecompilerBase."):
                    require(module.replace(".", "/") + ".lean" in expected,
                            f"unlisted contract dependency: {module}")

    shims = provenance["compatibility_shims"]
    require(len({m["path"] for m in shims}) == len(shims), "duplicate compatibility shim")
    for entry in shims:
        require(re.fullmatch(r"Decompiler/(?:[A-Za-z_]\w*/)*[A-Za-z_]\w*\.lean", entry["path"]),
                f"invalid compatibility path: {entry['path']}")
        require(entry["module"].startswith(("EvmIR.", "DecompilerBase.")),
                f"untrusted compatibility destination: {entry['module']}")
    editable = set(provenance["implementation_owned_legacy_modules"])
    require(not editable.intersection(entry["path"] for entry in shims),
            "a module is both implementation-owned and a fixed semantic shim")

    if upstream is not None:
        head = subprocess.check_output(["git", "--no-replace-objects", "-C", str(upstream),
                                        "rev-parse", "HEAD"], text=True).strip()
        require(head == UPSTREAM_COMMIT, f"upstream HEAD differs: {head}")
    # Source observations and the Osaka adapter are unchanged except imports.
    for entry in provenance["unchanged_source_adapters"]:
        data = read_file(base, entry["path"])
        normalized = re.sub(rb"(?m)^import (?:DecompilerBase|EvmIR)(?=\.)", b"import Decompiler", data)
        require(hashlib.sha256(normalized).hexdigest() == entry["original_sha256"],
                f"source semantics changed: {entry['path']}")
        if upstream is not None:
            require(read_file(upstream, entry["original"]) == normalized,
                    f"source adapter differs from upstream: {entry['original']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="optional checkout at the pinned upstream baseline")
    args = parser.parse_args()
    try:
        check(Path(__file__).resolve().parents[1], args.upstream)
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    print("PASS: thin contract boundary, protected sources, fixed shim ownership, unchanged source observations/adapter.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
