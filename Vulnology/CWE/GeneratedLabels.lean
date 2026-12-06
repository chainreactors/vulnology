import Vulnology.CWE.GeneratedRuntime

namespace CWE.GeneratedLabels

/-- The generated module is one of two complete CommonJS forms. A top-level
require is evaluated at module load before the exported entry gets an input. -/
inductive Emit where
  | helper | nativeRest
  deriving DecidableEq

structure Label where
  first : String
  second : String

def Emit.execute (emit : Emit) (available : Bool) (input : Label) : Option String :=
  match emit, available with
  | .helper, false => none
  | _, _ => some input.second

def Emit.model (emit : Emit) (used : Bool) : GeneratedRuntime Unit Unit Label where
  used _ := used = true
  generated _ := True
  runtimeSupport _ := True
  inScope _ _ _ := True
  executes _ _ label available := (emit.execute available label).isSome = true

theorem dependency_iff (emit : Emit) (used : Bool) :
    RelianceOnRuntimeComponentInGeneratedCode (emit.model used) () () ↔ used = true ∧ emit = .helper := by
  cases emit with
  | helper =>
    constructor
    · intro h
      exact ⟨h.1, rfl⟩
    · intro h
      exact ⟨h.1, trivial, trivial, ⟨⟨"", ""⟩, trivial, rfl⟩, fun _ _ => Bool.noConfusion⟩
  | nativeRest =>
    constructor
    · intro h
      exact (GeneratedRuntime.independent_execution (m := Emit.model .nativeRest used)
        (a := ()) (c := ()) (e := ⟨"", ""⟩) trivial rfl h).elim
    · intro h
      cases h.2

end CWE.GeneratedLabels
