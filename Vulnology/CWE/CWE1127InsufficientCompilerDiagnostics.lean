import Vulnology.Theories.CheckedInput

namespace CWE.CompilerDiagnostics

inductive Level where
  | disabled
  | warning
  | error
  deriving DecidableEq

def Level.rank : Level → Nat
  | .disabled => 0
  | .warning => 1
  | .error => 2

/-- An observed compilation supplies effective levels after all overrides.
It may have succeeded or failed; a plan that was never invoked supplies
no observation. -/
structure Compilation (Scope Diagnostic : Type) where
  scope : Scope
  effective : List (Diagnostic × Level)

structure Approval (Scope Diagnostic : Type) where
  scope : Scope
  required : List (Diagnostic × Level)

inductive Error (Diagnostic : Type) where
  | notInvoked
  | scopeMismatch
  | duplicateRequirement (diagnostic : Diagnostic)
  | missingEffectiveLevel (diagnostic : Diagnostic)
  | ambiguousEffectiveLevel (diagnostic : Diagnostic)
  deriving DecidableEq

/-- Report each required diagnostic whose observed level is too low. Both
missing evidence and a known disabled level are represented explicitly. -/
def belowRequired {Scope Diagnostic : Type} [DecidableEq Scope] [DecidableEq Diagnostic]
    (approval : Approval Scope Diagnostic) (observed : Option (Compilation Scope Diagnostic)) :
    Except (Error Diagnostic) (List Diagnostic) := do
  let compilation ← CheckedInput.require .notInvoked observed
  if compilation.scope != approval.scope then throw .scopeMismatch
  let (_, missing) ← approval.required.foldlM (fun (seen, missing) (diagnostic, minimum) => do
    if diagnostic ∈ seen then throw (.duplicateRequirement diagnostic)
    let actual ← CheckedInput.lookupUnique (.missingEffectiveLevel diagnostic) (.ambiguousEffectiveLevel diagnostic)
      diagnostic compilation.effective
    return (diagnostic :: seen, if actual.rank < minimum.rank then diagnostic :: missing else missing)) ([], [])
  return missing.reverse

/-- One confirmed shortfall suffices for a finding. The full assessment may
still fail if another required diagnostic has no effective-level evidence. -/
def isBelowMinimum {Scope Diagnostic : Type} [DecidableEq Scope] [DecidableEq Diagnostic]
    (approval : Approval Scope Diagnostic) (observed : Option (Compilation Scope Diagnostic))
    (diagnostic : Diagnostic) : Bool :=
  match observed with
  | none => false
  | some compilation =>
      if compilation.scope != approval.scope then false else
      match approval.required.filter (fun row => row.1 == diagnostic),
          compilation.effective.filter (fun row => row.1 == diagnostic) with
      | [(_, minimum)], [(_, actual)] => actual.rank < minimum.rank
      | _, _ => false

end CWE.CompilerDiagnostics

namespace CWE

def CompilationWithInsufficientDiagnostics {Scope Diagnostic : Type} [DecidableEq Scope] [DecidableEq Diagnostic]
    (approval : CompilerDiagnostics.Approval Scope Diagnostic)
    (observed : Option (CompilerDiagnostics.Compilation Scope Diagnostic)) : Prop :=
  ∃ requirement ∈ approval.required, CompilerDiagnostics.isBelowMinimum approval observed requirement.1 = true

instance {Scope Diagnostic : Type} [DecidableEq Scope] [DecidableEq Diagnostic]
    (approval : CompilerDiagnostics.Approval Scope Diagnostic)
    (observed : Option (CompilerDiagnostics.Compilation Scope Diagnostic)) :
    Decidable (CompilationWithInsufficientDiagnostics approval observed) := by
  unfold CompilationWithInsufficientDiagnostics
  infer_instance

end CWE
