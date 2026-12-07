import EvmIR.Semantics

namespace DecompilerBase

open EvmSemantics EVM Decompiler

/-- Finite full-state checkpoints of a supplied executable transition system.
    This relation is fixed by the base; an implementation cannot redefine its
    `Allows` predicate and thereby change the runtime acceptance obligation. -/
inductive ExecutionTrace {σ : Type} (step : σ → σ) (done : σ → Bool)
    (observe : σ → State) : σ → List State → Prop where
  | nil (s) : ExecutionTrace step done observe s []
  | step {s tail} (active : ¬done s)
      (rest : ExecutionTrace step done observe (step s) tail) :
      ExecutionTrace step done observe s (observe (step s) :: tail)

/-- An actual executable entry emits exactly the fixed IR reference traces,
    including the initial observation. The independent acceptance file binds
    all five executable arguments to the public implementation's constants.
    No implementation-selected observer or trace predicate is accepted. -/
def ExecutionCorrect {σ : Type} (initial : σ) (step : σ → σ) (done : σ → Bool)
    (observe : σ → State) (reference : IR.Runtime) : Prop :=
  observe initial = reference.observe ∧
    ∀ tail, ExecutionTrace step done observe initial tail ↔ reference.Trace tail

end DecompilerBase
