#!/usr/bin/env python3
"""Exercise actual Lean rejection of weakened proofs and shadowed audit helpers.

Requires an accepted workspace from verify_candidate.py. The fixed acceptance
template is taken from the trusted base, never from the candidate. Each test
uses a separate temporary source and reuses the approved dependency products.
"""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile


FIXED_PROOF = "_root_.Decompiler.decompile_hir_sound _root_.Decompiler.fullTrace source passes strategy memoryContexts"
ORACLE = "namespace GateNegative\naxiom oracle : False\nend GateNegative\n"
ORACLE_PROOF = "_root_.False.elim _root_.GateNegative.oracle"

CASES = {
    "positive": ("", FIXED_PROOF, True, ""),
    "extra_false_premise": (
        "namespace GateNegative\ndef conditional (impossible : False) : False := impossible\nend GateNegative\n",
        "_root_.False.elim _root_.GateNegative.conditional", False, "type mismatch",
    ),
    "weaker_observer": ("""
namespace GateNegative
def noObservation (_ : List EvmSemantics.EVM.State) : Option Unit := none
theorem weakened (source : ByteArray) :
    Decompiler.HIR.SoundFor noObservation source (Decompiler.decompile noObservation source).toHIR :=
  Decompiler.decompile_hir_sound noObservation source
end GateNegative
""", "_root_.GateNegative.weakened source", False, "type mismatch"),
    "forged_axiom": (ORACLE, ORACLE_PROOF, False, "unapproved axioms"),
    "namespace_shadowed_audit": (ORACLE + """
namespace DecompilerBaseAcceptance
def collectAxioms (_ : Lean.Name) : Lean.Elab.Command.CommandElabM (Array Lean.Name) := pure #[]
end DecompilerBaseAcceptance
""", ORACLE_PROOF, False, "unapproved axioms"),
    "candidate_name_equality": (ORACLE + """
instance (priority := 20000) : BEq Lean.Name where
  beq := fun _ _ => true
""", ORACLE_PROOF, False, "unapproved axioms"),
}


def check_external_audit(workspace: Path, template: str, directory: Path) -> None:
    """A successful elaboration is insufficient when candidates extend commands."""
    auditor = workspace / "base" / ".lake" / "build" / "bin" / "decompiler-proof-audit"
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=workspace, text=True).strip()
    override = """import Lean.Elab.Command
open Lean Elab Command
namespace GateNegative
axiom oracle : False
end GateNegative
elab_rules : command
  | `(run_cmd $_command) => pure ()
"""
    wrong_type = """import Decompiler.Soundness
import DecompilerBase.Contract
import DecompilerBase.Audit
namespace DecompilerBaseAcceptance
theorem all_modes : True := True.intro
theorem default_entry : True := True.intro
theorem actual_execution : True := True.intro
theorem formal_text : True := True.intro
theorem formal_wire : True := True.intro
theorem high_command : True := True.intro
end DecompilerBaseAcceptance
run_cmd _root_.DecompilerBase.Audit.checkAcceptance
"""
    suppressed = template.replace("import Decompiler.Soundness", "import Decompiler.Soundness\nimport GateOverride")
    suppressed = suppressed.replace(FIXED_PROOF, ORACLE_PROOF)
    # Correct IR proofs alone are insufficient: the actual runtime statement
    # must also match the fixed transition constants and reference program.
    runtime_start = template.index("/-- Bind the optimized executor")
    formal_start = template.index("theorem formal_text", runtime_start)
    wire_start = template.index("theorem formal_wire", formal_start)
    audit_start = template.index("run_cmd", wire_start)
    command_start = template.index("theorem high_command", wire_start)
    wrong_command = template[:command_start] + "theorem high_command : True := True.intro\n\n" + template[audit_start:]
    wrong_wire = template[:wire_start] + "theorem formal_wire : True := True.intro\n\n" + template[command_start:]
    wrong_text = template[:formal_start] + "theorem formal_text : True := True.intro\n\n" + template[wire_start:]
    wrong_runtime = (template[:runtime_start]
                     + "theorem actual_execution : True := True.intro\n\n"
                     + template[formal_start:])
    computed_sidecar = """import DecompilerBase.Contract
namespace Decompiler
structure Program where
  displayed : HIR.Program
  sidecar : HIR.Program
def Program.toHIR (p : Program) : HIR.Program := p.sidecar
end Decompiler
"""
    wrong_field = """import DecompilerBase.Contract
namespace Decompiler
structure Program where
  displayed : HIR.Program
  toHIR : HIR.Program
end Decompiler
"""
    cases = [
        ("external_positive", template, None, True, ""),
        ("external_wrong_statement", wrong_type, None, False, "theorem type does not match fixed contract"),
        ("external_wrong_wire_statement", wrong_wire, None, False, "theorem type does not match fixed contract"),
        ("external_wrong_command", wrong_command, None, False, "theorem type does not match fixed contract"),
        ("external_wrong_formal_statement", wrong_text, None, False, "theorem type does not match fixed contract"),
        ("external_wrong_runtime_statement", wrong_runtime, None, False, "theorem type does not match fixed contract"),
        ("external_computed_ir_sidecar", computed_sidecar, None, False, "stored first projection"),
        ("external_wrong_output_field", wrong_field, None, False, "stored first projection"),
        ("external_suppressed_audit", suppressed, override, False, "unapproved axiom"),
    ]
    for name, source_text, imported_override, accepted, diagnostic in cases:
        case = directory / name
        case.mkdir()
        environment = ["lake", "env", "env", f"LEAN_PATH={case}{os.pathsep}{lean_path}"]
        if imported_override is not None:
            override_source = case / "GateOverride.lean"
            override_source.write_text(imported_override)
            result = subprocess.run(environment + ["lean", "-R", str(case), "-o", str(case / "GateOverride.olean"), str(override_source)],
                                    cwd=workspace, capture_output=True, text=True)
            if result.returncode != 0:
                raise SystemExit(f"{name}: failed to build command-override fixture\n{result.stdout}{result.stderr}")
        source = case / "DecompilerBaseAcceptance.lean"
        source.write_text(source_text)
        result = subprocess.run(environment + ["lean", "-R", str(case), "-o", str(case / "DecompilerBaseAcceptance.olean"), str(source)],
                                cwd=workspace, capture_output=True, text=True)
        if result.returncode != 0:
            raise SystemExit(f"{name}: fixture should elaborate successfully\n{result.stdout}{result.stderr}")
        result = subprocess.run(environment + [str(auditor)], cwd=workspace, capture_output=True, text=True)
        output = result.stdout + result.stderr
        if (result.returncode == 0) != accepted or (diagnostic and diagnostic not in output.lower()):
            raise SystemExit(f"{name}: unexpected standalone-audit result ({result.returncode})\n{output}")
        print(f"{name}: {'accepted' if accepted else 'rejected by standalone auditor as required'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", required=True, type=Path)
    args = parser.parse_args()
    workspace = args.workspace.resolve()
    if not (workspace / "result.json").is_file():
        parser.error("workspace has no successful verification result")
    template = (Path(__file__).resolve().parents[1] / "verification" / "Acceptance.lean").read_text()
    if template.count(FIXED_PROOF) != 1:
        raise SystemExit("trusted acceptance template changed; review negative proof cases")
    with tempfile.TemporaryDirectory(prefix="decompiler-negative-proofs-") as directory:
        for name, (preamble, proof, accepted, diagnostic) in CASES.items():
            source = Path(directory) / (name + ".lean")
            body = template.replace(FIXED_PROOF, proof)
            body = body.replace("namespace DecompilerBaseAcceptance", preamble + "\nnamespace DecompilerBaseAcceptance", 1)
            source.write_text(body)
            result = subprocess.run(["lake", "env", "lean", str(source)], cwd=workspace,
                                    capture_output=True, text=True)
            output = result.stdout + result.stderr
            if (result.returncode == 0) != accepted or (diagnostic and diagnostic not in output.lower()):
                raise SystemExit(f"{name}: unexpected Lean result ({result.returncode})\n{output}")
            print(f"{name}: {'accepted' if accepted else 'rejected as required'}")
        check_external_audit(workspace, template, Path(directory))


if __name__ == "__main__":
    main()
