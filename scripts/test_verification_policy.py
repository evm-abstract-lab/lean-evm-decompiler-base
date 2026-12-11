"""Negative checks for ways a candidate could accidentally change the contract."""

import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from verify_candidate import BASE_PACKAGE, BASE_URL, EVM_URL, HIR_PACKAGE, HIR_URL, Rejected, preflight, snapshot


BASE_REVISION = "b" * 40
SEMANTICS_REVISION = "e" * 40
HIR_REVISION = "a" * 40
BASE_SOURCE = b"def frozenContract := True\n"


def fixtures():
    dependency = {"name": "evm_semantics", "url": EVM_URL,
                  "rev": SEMANTICS_REVISION, "type": "git"}
    hir = {"name": HIR_PACKAGE, "url": HIR_URL, "rev": HIR_REVISION, "type": "git"}
    lang = {**hir, "name": "lean_evm_lang", "url": "https://github.com/evm-abstract-lab/lean-evm-lang"}
    base = {
        "lean-toolchain": b"leanprover/lean4:v4.33.0\n",
        "lake-manifest.json": json.dumps({"packages": [dependency, hir, lang]}).encode(),
        "DecompilerBase/Semantics.lean": BASE_SOURCE,
        "provenance.json": json.dumps({"schema_version": 2, "files": [{
            "path": "DecompilerBase/Semantics.lean", "sha256": hashlib.sha256(BASE_SOURCE).hexdigest(),
        }], "compatibility_shims": [
            {"path": "Decompiler/Observation.lean", "module": "DecompilerBase.Observation"},
            {"path": "Decompiler/IR/Run.lean", "module": "EvmIR.IR.Run"},
        ]}).encode(),
    }
    candidate = {
        "lean-toolchain": base["lean-toolchain"],
        "lakefile.toml": (
            'name = "lean_evm_decompiler"\n[[require]]\n'
            f'name = "{BASE_PACKAGE}"\ngit = "{BASE_URL}"\nrev = "{BASE_REVISION}"\n'
        ).encode(),
        "lake-manifest.json": json.dumps({"packages": [dependency, hir, lang, {
            "name": BASE_PACKAGE, "url": BASE_URL, "rev": BASE_REVISION, "type": "git",
        }]}).encode(),
        "Decompiler/Observation.lean": b"import DecompilerBase.Observation\n",
        "Decompiler/IR/Run.lean": b"import EvmIR.IR.Run\n",
    }
    return base, candidate


class VerificationPolicyTests(unittest.TestCase):
    def setUp(self):
        self.base, self.candidate = fixtures()

    def reject(self, message):
        with self.assertRaisesRegex(Rejected, message):
            preflight(self.base, self.candidate, BASE_REVISION)

    def test_unchanged_contract_is_accepted(self):
        preflight(self.base, self.candidate, BASE_REVISION)

    def test_legacy_semantics_cannot_be_redefined(self):
        self.candidate["Decompiler/Observation.lean"] += b"def weakened := True\n"
        self.reject("import-only compatibility shim")

    def test_import_path_cannot_shadow_base(self):
        self.candidate["DecompilerBase/Contract.lean"] = b"def Correct := True\n"
        self.reject("shadows a trusted module root")

    def test_formal_language_shadow_is_rejected(self):
        self.candidate["EvmLang/Semantics.lean"] = b"def run := []"
        self.reject("shadows a trusted module root")

    def test_standard_library_shadow_is_rejected(self):
        self.candidate["Lean/Util/CollectAxioms.lean"] = b"def collectAxioms := []\n"
        self.reject("shadows a trusted module root")

    def test_hir_module_shadow_is_rejected(self):
        self.candidate["EvmIR/Semantics.lean"] = b"def Allows := True\n"
        self.reject("shadows a trusted module root")

    def test_hir_legacy_interpreter_cannot_be_redefined(self):
        self.candidate["Decompiler/IR/Run.lean"] += b"def replacement := True\n"
        self.reject("import-only compatibility shim")

    def test_analysis_implementation_is_editable(self):
        self.candidate["Decompiler/Memory/ValueFlow.lean"] = b"def analysisBudget := 32\n"
        preflight(self.base, self.candidate, BASE_REVISION)

    def test_noncanonical_module_path_is_rejected(self):
        self.candidate["./DecompilerBase/Contract.lean"] = b"def weakened := True\n"
        self.reject("canonical and relative")

    def test_trusted_snapshot_directory_cannot_be_injected(self):
        self.candidate["base/DecompilerBase/Injected.lean"] = b"def injected := True\n"
        self.reject("reserved verification directory")

    def test_dependency_directory_cannot_be_injected(self):
        self.candidate[".lake/packages/evm_semantics/EvmSemantics/Injected.lean"] = b"def injected := True\n"
        self.reject("reserved verification directory")

    def test_git_internal_paths_are_rejected(self):
        self.candidate["Nested/.git/config"] = b"malicious git config\n"
        self.reject("reserved verification directory")

    def test_lean_version_cannot_change(self):
        self.candidate["lean-toolchain"] = b"leanprover/lean4:nightly\n"
        self.reject("changed lean-toolchain")

    def test_declared_base_revision_cannot_change(self):
        self.candidate["lakefile.toml"] = self.candidate["lakefile.toml"].replace(BASE_REVISION.encode(), b"main")
        self.reject("dependency pin")

    def test_manifest_base_revision_cannot_change(self):
        self.candidate["lake-manifest.json"] = self.candidate["lake-manifest.json"].replace(BASE_REVISION.encode(), b"0" * 40)
        self.reject("manifest changed dependency")

    def test_manifest_hir_revision_cannot_change(self):
        self.candidate["lake-manifest.json"] = self.candidate["lake-manifest.json"].replace(HIR_REVISION.encode(), b"0" * 40)
        self.reject("manifest changed dependency")

    def test_direct_hir_override_is_rejected(self):
        self.candidate["lakefile.toml"] += (
            f'\n[[require]]\nname = "{HIR_PACKAGE}"\ngit = "{HIR_URL}"\nrev = "main"\n'
        ).encode()
        self.reject("dependency pin")

    def test_hir_repository_cannot_change(self):
        self.candidate["lake-manifest.json"] = self.candidate["lake-manifest.json"].replace(
            HIR_URL.encode(), b"https://github.com/candidate/redefined-ir")
        self.reject("manifest changed dependency")

    def test_model_fork_cannot_be_swapped(self):
        self.candidate["lake-manifest.json"] = self.candidate["lake-manifest.json"].replace(
            EVM_URL.encode(), b"https://github.com/powdr-labs/evm-semantics")
        self.reject("manifest changed dependency")

    def test_base_must_pin_the_hir_dependency(self):
        manifest = json.loads(self.base["lake-manifest.json"])
        manifest["packages"] = [p for p in manifest["packages"] if p["name"] != HIR_PACKAGE]
        self.base["lake-manifest.json"] = json.dumps(manifest).encode()
        self.reject("pin the independent HIR")

    def test_new_dependency_cannot_enter_the_trusted_closure(self):
        manifest = json.loads(self.candidate["lake-manifest.json"])
        manifest["packages"].append({"name": "custom_native_backend", "type": "path", "dir": "evil"})
        self.candidate["lake-manifest.json"] = json.dumps(manifest).encode()
        self.reject("dependency closure")

    def test_native_runtime_substitution_requires_review(self):
        self.candidate["Decompiler/Fast.lean"] = b"@[implemented_by unchecked] def compile := checked\n"
        self.reject("runtime/native-trust review")

    def test_comments_and_strings_also_require_runtime_review(self):
        self.candidate["Decompiler/Notes.lean"] = (
            b'/- Nested /- implemented_by -/ comment -/\n-- extern\n'
            b'def explanation := "unsafe native_decide"\n'
        )
        self.reject("runtime/native-trust review")

    def test_character_literal_cannot_hide_runtime_substitution(self):
        self.candidate["Decompiler/Fast.lean"] = (
            b'def marker : Char := \'"\'\n'
            b"def unchecked : Nat := 42\n"
            b"@[implemented_by unchecked] def checked : Nat := 0\n"
            b'def closing : String := ""\n'
        )
        self.reject("runtime/native-trust review")

    def test_modified_base_provenance_is_rejected(self):
        self.base["DecompilerBase/Semantics.lean"] += b"def weakened := True\n"
        self.reject("base boundary provenance mismatch")

    def test_only_requested_git_commit_is_read(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            commands = [
                ["git", "init", "-q", directory],
                ["git", "-C", directory, "config", "user.name", "Verification test"],
                ["git", "-C", directory, "config", "user.email", "verification@example.invalid"],
            ]
            for command in commands:
                subprocess.run(command, check=True, capture_output=True)
            (root / "Source.lean").write_text("def original := 1\n")
            subprocess.run(["git", "-C", directory, "add", "Source.lean"], check=True)
            subprocess.run(["git", "-C", directory, "commit", "-qm", "fixture"], check=True)
            revision = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"]).decode().strip()
            (root / "Source.lean").write_text("def modified := 2\n")
            self.assertEqual(snapshot(root, revision)["Source.lean"], b"def original := 1\n")
            subprocess.run(["git", "-C", directory, "add", "Source.lean"], check=True)
            subprocess.run(["git", "-C", directory, "commit", "-qm", "replacement"], check=True)
            replacement = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"]).decode().strip()
            subprocess.run(["git", "-C", directory, "replace", revision, replacement], check=True)
            self.assertEqual(snapshot(root, revision)["Source.lean"], b"def original := 1\n")
            (root / "Symlink.lean").symlink_to("Source.lean")
            subprocess.run(["git", "-C", directory, "add", "Symlink.lean"], check=True)
            subprocess.run(["git", "-C", directory, "commit", "-qm", "symlink"], check=True)
            revision = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"]).decode().strip()
            with self.assertRaisesRegex(Rejected, "symlinks and submodules"):
                snapshot(root, revision)


if __name__ == "__main__":
    unittest.main()
