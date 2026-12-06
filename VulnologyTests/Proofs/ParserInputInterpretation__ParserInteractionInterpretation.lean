import Vulnology.CWE.ParserInputInterpretation
import Vulnology.CWE.ParserInteractionInterpretation

namespace VulnologyTests.Proofs.ParserInputInterpretation__ParserInteractionInterpretation

theorem case_115_to_436_peer_interprets_to_independent_specification : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserInteractionInterpretation in ∀ (k : Known) (contracts : Contracts) (spec : ParserInputInterpretation.Specification) (report : Bool) (failure : Option Failure),
  k.leftKey ≠ k.rightKey → spec.field = k.field →
  project k.field (parse spec.algorithm k.input) = rightView k →
  MisinterpretationOfInput (ParserInputInterpretation.model (receipts k).1 spec) () →
  InterpretationConflict (model k ⟨some (receipts k), report, true, failure⟩ contracts) ()
) :=
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserInteractionInterpretation in fun k contracts spec report failure distinct field peer misinterpreted => by
  have differing := ((ParserInputInterpretation.misinterpretation_iff _ _).mp misinterpreted).2
  rw [field] at differing
  exact (conflict_iff _ _ _).mpr ⟨distinct, rfl, rfl, fun agreement => differing (agreement.trans peer.symm)⟩

end VulnologyTests.Proofs.ParserInputInterpretation__ParserInteractionInterpretation
