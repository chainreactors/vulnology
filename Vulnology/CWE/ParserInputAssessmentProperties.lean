import Vulnology.CWE.ParserInputAssessment
import Vulnology.Theories.CheckedInputProperties

namespace CWE.ParserInputAssessment

open ParserDifferentialInput ParserDifferentialRuntime ParserInputInterpretation

/-- Successful receipt selection preserves the original component, complete
input and actual parse, with no fabricated or cross-component receipt. -/
theorem selected_receipt_is_actual (component : Key) (result : Result) (receipt : Receipt)
    (selected : observedReceipt component result = .ok receipt) :
    ∃ known observation, result = .completed known observation ∧
      observation.actual = some (receipts known) ∧
      (receipt = (receipts known).1 ∨ receipt = (receipts known).2) ∧
      receipt.component = component := by
  cases result with
  | unavailable reason request =>
    simp [observedReceipt, throw, throwThe, MonadExceptOf.throw] at selected
  | completed known observation =>
    cases pairFound : observation.actual with
    | none =>
      simp [observedReceipt, pairFound, CheckedInput.require, bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw] at selected
    | some pair =>
      by_cases consistent : pair = receipts known
      · subst pair
        have lookup : CheckedInput.lookupUnique Failure.missingComponent Failure.ambiguousComponent component
            [((receipts known).1.component, (receipts known).1),
             ((receipts known).2.component, (receipts known).2)] = .ok receipt := by
          simpa [observedReceipt, pairFound, CheckedInput.require, bind, Except.bind,
            pure, Except.pure] using selected
        have member := (CheckedInput.lookupUnique_success_exact lookup).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        refine ⟨known, observation, rfl, pairFound, ?_⟩
        rcases member with first | second
        · have same := congrArg Prod.snd first
          exact ⟨Or.inl same, (congrArg Receipt.component same).trans (congrArg Prod.fst first).symm⟩
        · have same := congrArg Prod.snd second
          exact ⟨Or.inr same, (congrArg Receipt.component same).trans (congrArg Prod.fst second).symm⟩
      · simp [observedReceipt, pairFound, consistent, CheckedInput.require, bind, Except.bind,
          throw, throwThe, MonadExceptOf.throw] at selected

/-- This is an actual source-result witness, stronger than classifying an
arbitrary receipt supplied by a candidate. Unknowns cannot produce it. -/
theorem positive_assessment_has_source_witness (specification : Specification) (result : Result)
    (positive : assess (some specification) result = .ok true) :
    ∃ known observation receipt, result = .completed known observation ∧
      observation.actual = some (receipts known) ∧
      (receipt = (receipts known).1 ∨ receipt = (receipts known).2) ∧
      receipt.component = specification.component ∧
      MisinterpretationOfInput (model receipt specification) () := by
  rcases (positive_assessment_iff _ _).mp positive with ⟨receipt, selected, misinterpreted⟩
  rcases selected_receipt_is_actual _ _ _ selected with ⟨known, observation, resultBound, receiptsBound, member, component⟩
  exact ⟨known, observation, receipt, resultBound, receiptsBound, member, component, misinterpreted⟩

end CWE.ParserInputAssessment
