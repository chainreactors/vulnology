import Vulnology.CWE.CWE1127InsufficientCompilerDiagnostics
import Vulnology.Mod.CodingStandards

namespace VulnologyTests.Proofs.CWE1127InsufficientCompilerDiagnostics__CodingStandards

theorem case_1127_to_710_inspected_levels : (
open CWE in ∀ {S D Finding Failure : Type} [DecidableEq S] [DecidableEq D]
    (m : CodingStandards.Model (CompilerDiagnostics.Compilation S D) Finding Failure)
    (inspection : CodingStandards.Inspection m) (approval : CompilerDiagnostics.Approval S D),
    (inspection.sites = [] → ∀ diagnostic (required observed : D × CompilerDiagnostics.Level),
      approval.required.filter (fun row => row.1 == diagnostic) = [required] →
      m.assessment.artifact.effective.filter (fun row => row.1 == diagnostic) = [observed] →
      required.2.rank ≤ observed.2.rank) →
    CompilationWithInsufficientDiagnostics approval (some m.assessment.artifact) → ImproperAdherenceToCodingStandards m
) :=
open CWE in fun m inspection approval sound ⟨req,_,short⟩ => inspection.establishes (fun empty => by
  simp only [CompilerDiagnostics.isBelowMinimum] at short
  split at short
  · contradiction
  · split at short
    · rename_i expected minimum seen actual exactRequired exactObserved
      exact (Nat.not_lt_of_ge (sound empty req.1 (expected,minimum) (seen,actual) exactRequired exactObserved))
        (of_decide_eq_true short)
    · contradiction)

end VulnologyTests.Proofs.CWE1127InsufficientCompilerDiagnostics__CodingStandards
