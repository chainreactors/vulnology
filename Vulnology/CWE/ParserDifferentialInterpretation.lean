import Vulnology.CWE.ParserDifferentialModel
import Vulnology.CWE.ParserDifferentialRuntime

namespace CWE.ParserDifferentialInterpretation

open ParserDifferentialInput ParserDifferentialRuntime

/-- Actual parse receipts witness capability on one input. Absence of this
witness is only occurrence-local; it is not a proof about all possible inputs
of a deployment. Neither reporting nor downstream containment alters it. -/
def model (known : Known) (observation : Observation) :
    ParserDifferential Unit Key ParserKey Nat (List Cell) Parsed where
  inScope _ := True
  uses _ component parser := (component = known.leftKey ∧ parser = known.left.parser) ∨
    (component = known.rightKey ∧ parser = known.right.parser)
  sharedFormat _ left right format :=
    left = known.leftKey ∧ right = known.rightKey ∧ format = known.left.format ∧ format = known.right.format
  interprets _ parser format input meaning := ∃ pair, observation.actual = some pair ∧
    ((parser = pair.1.parser ∧ format = pair.1.format ∧ input = pair.1.input ∧ meaning = pair.1.parsed) ∨
     (parser = pair.2.parser ∧ format = pair.2.format ∧ input = pair.2.input ∧ meaning = pair.2.parsed))
  securityDifference _ _ a b := project known.field a ≠ project known.field b

theorem receipt_difference_establishes_1471 (known report dispatched failure)
    (components : known.leftKey ≠ known.rightKey) (parsers : known.left.parser ≠ known.right.parser)
    (format : known.left.format = known.right.format)
    (different : project known.field (parse known.left.algorithm known.input) ≠
      project known.field (parse known.right.algorithm known.input)) :
    InsufficientlyControlledParserDifferential
      (model known ⟨some (receipts known), report, dispatched, failure⟩) () := by
  refine ⟨True.intro, known.leftKey, known.rightKey, known.left.parser, known.right.parser,
    known.left.format, known.input, parse known.left.algorithm known.input, parse known.right.algorithm known.input,
    components, parsers, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, format⟩,
    ⟨receipts known, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩,
    ⟨receipts known, rfl, Or.inr ⟨rfl, format, rfl, rfl⟩⟩, different⟩

theorem same_input_agreement_excludes_witness (known pair report dispatched failure)
    (agree : pair.1.input = pair.2.input →
      project known.field pair.1.parsed = project known.field pair.2.parsed) :
    ¬ InsufficientlyControlledParserDifferential
      (model known ⟨some pair, report, dispatched, failure⟩) () := by
  rintro ⟨_, _, _, _, _, _, _, a, b, _, _, _, _, _, ⟨p, hp, ha⟩, ⟨q, hq, hb⟩, different⟩
  cases hp
  cases hq
  rcases ha with ⟨_, _, ia, rfl⟩ | ⟨_, _, ia, rfl⟩ <;>
    rcases hb with ⟨_, _, ib, rfl⟩ | ⟨_, _, ib, rfl⟩
  · exact different rfl
  · exact different (agree (ia.symm.trans ib))
  · exact different (agree (ib.symm.trans ia)).symm
  · exact different rfl

theorem receipt_agreement_excludes_witness (known report dispatched failure)
    (agree : project known.field (parse known.left.algorithm known.input) =
      project known.field (parse known.right.algorithm known.input)) :
    ¬ InsufficientlyControlledParserDifferential
      (model known ⟨some (receipts known), report, dispatched, failure⟩) () :=
  same_input_agreement_excludes_witness _ _ _ _ _ (fun _ => agree)

theorem no_receipts_excludes_witness (known report dispatched failure) :
    ¬ InsufficientlyControlledParserDifferential (model known ⟨none, report, dispatched, failure⟩) () := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, impossible, _⟩, _⟩
  cases impossible

theorem equal_algorithms_exclude_witness (known report dispatched failure)
    (same : known.left.algorithm = known.right.algorithm) :
    ¬ InsufficientlyControlledParserDifferential
      (model known ⟨some (receipts known), report, dispatched, failure⟩) () := by
  apply receipt_agreement_excludes_witness
  rw [same]

/-- Containment is proved independently of CWE classification: rejected
dispatch still retains the two actual interpretations and their difference. -/
theorem checked_dispatch_requires_agreement (known machine final observation)
    (completed : (runPair .checked known machine).2 = .completed final observation)
    (dispatched : observation.dispatched = true) :
    project final.field (parse final.left.algorithm final.input) =
      project final.field (parse final.right.algorithm final.input) := by
  dsimp only [runPair] at completed
  simp only [Result.completed.injEq] at completed
  rcases completed with ⟨rfl, rfl⟩
  have same : agrees known (receipts known) = true := by
    cases same : agrees known (receipts known) <;> simp_all [decision]
  simpa [agrees, receipts] using same

theorem checked_agreement_available (environment input machine request known)
    (admitted : admit environment input request = .ok known)
    (same : agrees known (receipts known) = true) (valid : accepted (receipts known) = true) :
    (evaluate .checked environment input machine request).1.dispatches =
      machine.dispatches ++ [receipts known] := by
  simp only [evaluate, admitted]
  dsimp only [runPair]
  simp [same, valid, decision]

theorem checked_evaluation_contains_difference (environment input machine request known observation)
    (completed : (evaluate .checked environment input machine request).2 = .completed known observation)
    (dispatched : observation.dispatched = true) :
    project known.field (parse known.left.algorithm known.input) =
      project known.field (parse known.right.algorithm known.input) := by
  cases admitted : admit environment input request with
  | error failure => simp [evaluate, admitted] at completed
  | ok actual =>
    simp only [evaluate, admitted] at completed
    exact checked_dispatch_requires_agreement _ _ _ _ completed dispatched

theorem admission_error_preserves_evidence (program environment input machine request failure history)
    (failed : admit environment input request = .error failure) :
    execute program environment input machine request history =
      ((machine, .unavailable failure request), history ++ [⟨request.occurrence, .unavailable failure⟩]) := by
  simp [execute, evaluate, failed, AuditedEvaluation.record, summarize]

theorem all_results_preserve_history (program environment input machine request history) :
    (execute program environment input machine request history).2 = history ++
      [⟨request.occurrence, summarize (evaluate program environment input machine request)⟩] := rfl

end CWE.ParserDifferentialInterpretation
