#!/usr/bin/env python3
"""Check the semantic extraction against its committed provenance, offline.

An optional --upstream checkout additionally checks the original Git revision
and source bytes. This checks the source move; it does not replace Lean proof
checking or independent pinning of this checker and provenance.json.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


UPSTREAM_COMMIT = "80c9adde9302d768e3d2cb47caa1c344a5362c1b"
MODULE_COUNT = 48
PASS_HEADER = (
    "import DecompilerBase.Semantics\n\nnamespace Decompiler\n\n"
    "open EvmSemantics.EVM\n\n"
)
PASS_FOOTER = "\n\nend Decompiler\n"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_file(root, relative):
    path = root / relative
    require(not path.is_symlink(), f"unexpected symlink: {relative}")
    require(path.resolve().is_relative_to(root.resolve()),
            f"path escapes checkout: {relative}")
    return path.read_bytes()


def imports(data, path):
    result = []
    for line in data.decode("utf-8").splitlines():
        if line.startswith("import "):
            require(re.fullmatch(r"import [A-Za-z_][\w.]*", line) is not None,
                    f"unsupported import syntax in {path}: {line}")
            name = line.split()[1]
            require(not name.startswith("Decompiler."),
                    f"implementation import in base: {path}: {name}")
            result.append(name)
    return result


def upstream_snippets(upstream):
    original_pass = read_file(upstream, "Decompiler/Pass.lean").decode("utf-8")
    original_program = read_file(upstream, "Decompiler/Proof/Program.lean").decode("utf-8")
    return [
        original_pass[original_pass.index("/-- Every pass preserves"):
                      original_pass.index("def Pass.promoteMemory")].rstrip(),
        original_program[original_program.index("theorem Pass.fold_sound"):
                         original_program.rindex("end Decompiler")].rstrip(),
    ]


def check(base, upstream):
    provenance = json.loads(read_file(base, "provenance.json"))
    require(provenance["schema_version"] == 1, "unexpected provenance schema")
    require(provenance["upstream_commit"] == UPSTREAM_COMMIT,
            "unexpected upstream baseline commit")
    require(provenance["extraction_root"] == "Decompiler.Semantics",
            "unexpected semantic extraction root")
    require(provenance["module_prefix_from"] == "Decompiler"
            and provenance["module_prefix_to"] == "DecompilerBase"
            and provenance["declaration_namespace"] == "Decompiler",
            "unexpected module or declaration namespace")
    require(provenance["semantic_body_changes"] == [],
            "this extraction must not change semantic bodies")
    files = provenance["files"]
    require(provenance["module_count"] == MODULE_COUNT and len(files) == MODULE_COUNT,
            f"expected exactly {MODULE_COUNT} extracted modules")

    if upstream is not None:
        head = subprocess.check_output(
            ["git", "-C", str(upstream), "rev-parse", "HEAD"], text=True
        ).strip()
        require(head == UPSTREAM_COMMIT,
                f"upstream HEAD is {head}, expected {UPSTREAM_COMMIT}")

    graph = {}
    for entry in files:
        original, extracted = entry["original"], entry["extracted"]
        require(re.fullmatch(r"Decompiler/(?:[A-Za-z_]\w*/)*[A-Za-z_]\w*\.lean", original),
                f"invalid original module path: {original}")
        require(extracted == original.replace("Decompiler/", "DecompilerBase/", 1),
                f"unexpected extraction path for {original}")
        module = extracted.removesuffix(".lean").replace("/", ".")
        require(module not in graph, f"duplicate module: {module}")
        data = read_file(base, extracted)
        require(digest(data) == entry["extracted_sha256"],
                f"extracted SHA-256 mismatch: {extracted}")
        # Undo precisely the one transformation permitted by the extraction.
        normalized = re.sub(rb"(?m)^import DecompilerBase(?=\.)",
                            b"import Decompiler", data)
        require(digest(normalized) == entry["original_sha256"],
                f"normalized original SHA-256 mismatch: {extracted}")
        if upstream is not None:
            source = read_file(upstream, original)
            require(digest(source) == entry["original_sha256"] and source == normalized,
                    f"upstream source differs from extraction: {original}")
        graph[module] = [name for name in imports(data, extracted)
                         if name.startswith("DecompilerBase.")]

    # Every local import must be extracted, and every extracted file must belong
    # to the semantic root's actual import closure (no silently omitted files).
    visited = set()
    pending = ["DecompilerBase.Semantics"]
    while pending:
        name = pending.pop()
        require(name in graph, f"missing semantic dependency: {name}")
        if name not in visited:
            visited.add(name)
            pending.extend(graph[name])
    require(visited == set(graph), "provenance includes modules outside the semantic closure")

    pass_text = read_file(base, "DecompilerBase/Pass.lean").decode("utf-8")
    require(pass_text.startswith(PASS_HEADER) and pass_text.endswith(PASS_FOOTER),
            "Pass module wrapper differs from the reviewed extraction")
    body = pass_text[len(PASS_HEADER):-len(PASS_FOOTER)]
    parts = body.split("\n\ntheorem Pass.fold_sound", 1)
    require(len(parts) == 2, "missing Pass.fold_sound declaration")
    snippets = [parts[0], "theorem Pass.fold_sound" + parts[1]]
    expected = [
        ("Decompiler.Pass", "Decompiler/Pass.lean"),
        ("Decompiler.Pass.fold_sound", "Decompiler/Proof/Program.lean"),
    ]
    declarations = provenance["moved_declarations"]
    require(len(declarations) == len(expected), "expected exactly two moved declarations")
    for entry, snippet, (name, original) in zip(declarations, snippets, expected):
        require(entry["name"] == name and entry["original"] == original
                and entry["extracted"] == "DecompilerBase/Pass.lean",
                f"unexpected provenance for moved declaration: {name}")
        require(digest(snippet.encode("utf-8")) == entry["verbatim_sha256"],
                f"moved declaration SHA-256 mismatch: {name}")
    if upstream is not None:
        require(snippets == upstream_snippets(upstream),
                "Pass declarations differ from the upstream baseline")

    # Include new interface modules in the no-implementation-import check.
    for path in [base / "DecompilerBase.lean", *(base / "DecompilerBase").rglob("*.lean")]:
        imports(read_file(base, path.relative_to(base)), path.relative_to(base))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path,
                        help="optional local checkout at the pinned upstream commit")
    args = parser.parse_args()
    try:
        check(Path(__file__).resolve().parents[1], args.upstream)
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    suffix = " and pinned upstream checkout" if args.upstream is not None else " (offline)"
    print(f"PASS: {MODULE_COUNT} exact normalized modules, closed imports, "
          f"and 2 verbatim declarations{suffix}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
