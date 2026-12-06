import Vulnology.CWE.ParserInteractionInterpretation

namespace VulnologyTests.Proofs.ParserInteractionInterpretation

theorem case_1471_to_436_bound_dispatch : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserInteractionInterpretation in ∀ (k : Known) (contracts : Contracts) (report : Bool) (failure : Option Failure),
  k.leftKey ≠ k.rightKey →
  InsufficientlyControlledParserDifferential (ParserDifferentialInterpretation.model k ⟨some (receipts k), report, true, failure⟩) () →
  InterpretationConflict (model k ⟨some (receipts k), report, true, failure⟩ contracts) ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserInteractionInterpretation in fun k contracts report failure distinct discrepancy =>
  (conflict_iff _ _ _).mpr ⟨distinct, rfl, rfl, fun agrees =>
    ParserDifferentialInterpretation.receipt_agreement_excludes_witness k report true failure agrees discrepancy⟩

end VulnologyTests.Proofs.ParserInteractionInterpretation
