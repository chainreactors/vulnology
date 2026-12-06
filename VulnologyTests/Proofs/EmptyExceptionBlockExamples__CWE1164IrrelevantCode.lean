import VulnologyExamples.EmptyExceptionBlockExamples
import Vulnology.CWE.CWE1164IrrelevantCode

namespace VulnologyTests.Proofs.EmptyExceptionBlockExamples__CWE1164IrrelevantCode

theorem case_1071_empty_catch_changes_propagation_when_removed : (
open CWE CWE.EmptyExceptionBlock.Examples in
  let handle : Except String Unit → Except String Unit := fun input => match input with
    | .ok value => .ok value
    | .error _ => .ok ()
  let removal : CodeRemoval (Except String Unit) Nat (Except String Unit) :=
    ⟨fun site => site = empty.site, fun input outcome => outcome = handle input,
     fun site input outcome => outcome = (if site = empty.site then input else handle input)⟩
  EmptyCodeBlock empty.containsCode ∧ ¬ IrrelevantCode removal empty.site
) :=
by
  refine ⟨by decide, ?_⟩
  intro erased
  have lost := (erased.2 (.error "failure") (.ok ())).mp rfl
  cases lost

end VulnologyTests.Proofs.EmptyExceptionBlockExamples__CWE1164IrrelevantCode
