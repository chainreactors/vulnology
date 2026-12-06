import Vulnology.CWE.RegularExpressionModel
import Vulnology.CWE.RegularExpressionRuntime

/-! Approved match/allowed languages are host values, absent from requests and
implementation configurations. Only actual, successfully bound evaluations
construct a regex model. Reports and execution-resource errors do not do so. -/
namespace CWE.RegularExpressionRuntime

structure Approval where
  language : Language
  flags : Flags
  mode : Mode
  anchorStart : Bool
  anchorEnd : Bool
  expectedMatch : List Nat → Bool
  allowed : List Nat → Bool

def model (approval : Approval) (program : Program) (request : Request) (execution : Event)
    (_actual : evaluate program request = .ran execution) :
    RegularExpressionRestriction Unit Configuration (List Nat) where
  matching := RegularExpressionMatching.observed execution.configuration execution.input execution.result.value
    (fun input => approval.expectedMatch input = true)
  consume := fun _ matched => consume execution.configuration.use (.matched matched)
  restricted := fun _ matched accepted => execution.result = .matched matched ∧
    execution.configuration.use ≠ .observe ∧ execution.decision = some accepted
  allowed := fun _ input => approval.allowed input = true

theorem model_performed (approval program request execution actual) :
    (model approval program request execution actual).matching.Performed () execution.result.value :=
  ⟨trivial,rfl,rfl,rfl⟩

theorem restrictive_iff {approval program request execution actual} :
    OverlyRestrictiveRegularExpression (model approval program request execution actual).matching () ↔
      execution.result = .matched false ∧ approval.expectedMatch execution.input = true := by
  unfold model
  rw [observed_restrictive_iff]
  cases execution.result with
  | invalid reason => simp [MatchResult.value]
  | matched value => cases value <;> simp [MatchResult.value]

theorem agrees_excludes_185 {approval program request execution actual matched}
    (value : execution.result = .matched matched)
    (agrees : Decision.Agrees (approval.expectedMatch execution.input = true) matched) :
    ¬ IncorrectRegularExpression (model approval program request execution actual).matching () := by
  apply correctRegularExpressions_exclude_incorrect
  intro result performed
  have same : result = some matched := by simpa [model,value,MatchResult.value] using performed.2.2.2
  exact ⟨matched,same,agrees⟩

theorem no_185_excludes_625 {m : RegularExpressionRestriction Occurrence Pattern Input} {occurrence}
    (correct : ¬ IncorrectRegularExpression m.matching occurrence)
    (aligned : ∀ matched,
      Decision.Agrees (m.matching.expectedMatch occurrence (m.matching.input occurrence)) matched →
      (m.consume occurrence matched = some true ↔ m.allowed occurrence (m.matching.input occurrence))) :
    ¬ PermissiveRegularExpression m occurrence :=
  fun bad => correct (permissiveRegularExpression_implies_incorrect aligned bad)

theorem wrong_match_is_185 {approval program request execution actual matched}
    (value : execution.result = .matched matched)
    (wrong : ¬ Decision.Agrees (approval.expectedMatch execution.input = true) matched) :
    IncorrectRegularExpression (model approval program request execution actual).matching () := by
  refine ⟨some matched,?_,?_⟩
  · simpa [value,MatchResult.value] using model_performed approval program request execution actual
  · rintro ⟨other,same,correct⟩
    cases Option.some.inj same
    exact wrong correct

theorem false_acceptance_is_625 {approval program request execution actual matched}
    (value : execution.result = .matched matched)
    (used : execution.configuration.use ≠ .observe)
    (accepted : execution.decision = some true)
    (consumed : consume execution.configuration.use (.matched matched) = some true)
    (disallowed : approval.allowed execution.input ≠ true) :
    PermissiveRegularExpression (model approval program request execution actual) () := by
  refine ⟨matched,?_,⟨value,used,accepted⟩,consumed,disallowed,?_⟩
  · simpa [value,MatchResult.value] using model_performed approval program request execution actual
  · cases usage : execution.configuration.use with
    | observe => exact False.elim (used usage)
    | allowMatches => exact ⟨false,by simp [model,usage,consume]⟩
    | denyMatches => exact ⟨true,by simp [model,usage,consume]⟩

theorem observed_no_625 {approval program request execution actual}
    (unused : execution.configuration.use = .observe) :
    ¬ PermissiveRegularExpression (model approval program request execution actual) () := by
  apply unusedRegularExpression_excludes_permissive
  intro matched accepted used
  exact used.2.1 unused

theorem rejected_no_625 {approval program request execution actual}
    (rejected : execution.decision = some false) :
    ¬ PermissiveRegularExpression (model approval program request execution actual) () := by
  rintro ⟨_,_,⟨_,_,accepted⟩,_,_,_⟩
  have impossible := Option.some.inj (rejected.symm.trans accepted)
  cases impossible

theorem invalid_pattern_is_185 {approval program request execution actual reason}
    (failed : execution.result = .invalid reason) :
    IncorrectRegularExpression (model approval program request execution actual).matching () := by
  refine ⟨none,?_,?_⟩
  · simpa [failed,MatchResult.value] using model_performed approval program request execution actual
  · exact Decision.absent_not_correct _

theorem scan_preserves_prefix (flags fuel expression input position trace) :
    ∃ suffix, (scan flags fuel expression input position trace).trace = trace ++ suffix := by
  induction input generalizing fuel expression position trace with
  | nil =>
    cases fuel with
    | zero => exact ⟨[],by simp [scan]⟩
    | succ fuel => exact ⟨[.finished position expression (nullable expression)],rfl⟩
  | cons byte rest ih =>
    cases fuel with
    | zero => exact ⟨[],by simp [scan]⟩
    | succ fuel =>
      by_cases large : nodes (derivative flags byte expression) > maxStateNodes
      · exact ⟨[.derived position expression (derivative flags byte expression)],by simp [scan,large]⟩
      · rcases ih fuel (derivative flags byte expression) (position + 1)
          (trace ++ [.derived position expression (derivative flags byte expression)]) with ⟨suffix,kept⟩
        exact ⟨[.derived position expression (derivative flags byte expression)] ++ suffix,
          by simpa [scan,large,List.append_assoc] using kept⟩

theorem scan_remaining_le (flags fuel expression input position trace) :
    (scan flags fuel expression input position trace).remaining ≤ fuel := by
  induction input generalizing fuel expression position trace with
  | nil => cases fuel <;> simp [scan]
  | cons byte rest ih =>
    cases fuel with
    | zero => simp [scan]
    | succ fuel =>
      by_cases large : nodes (derivative flags byte expression) > maxStateNodes
      · simp [scan,large]
      · have bounded := ih fuel (derivative flags byte expression) (position + 1)
          (trace ++ [.derived position expression (derivative flags byte expression)])
        exact Nat.le_trans (by simpa [scan,large] using bounded) (Nat.le_succ fuel)

theorem scan_zero (flags fuel input position trace)
    (enough : input.length < fuel) :
    (scan flags fuel .zero input position trace).result = .ok false := by
  induction input generalizing fuel position trace with
  | nil => cases fuel <;> simp_all [scan,nullable]
  | cons byte rest ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      simpa [scan,derivative,nodes,maxStateNodes] using
        ih fuel (position + 1) (trace ++ [.derived position .zero .zero]) (by simpa using enough)

theorem scan_epsilon (flags fuel input position trace)
    (enough : input.length < fuel) :
    (scan flags fuel .epsilon input position trace).result = .ok input.isEmpty := by
  cases input with
  | nil => cases fuel <;> simp_all [scan,nullable]
  | cons byte rest =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      simpa [scan,derivative,nodes,maxStateNodes] using
        scan_zero flags fuel rest (position + 1) (trace ++ [.derived position .epsilon .zero])
          (by simpa using enough)

theorem scan_literal (expected fuel input position trace)
    (enough : input.length < fuel) :
    (scan plain fuel (.literal expected) input position trace).result = .ok (input == [expected]) := by
  cases input with
  | nil => cases fuel <;> simp_all [scan,nullable]
  | cons byte rest =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have tail : rest.length < fuel := by simpa using enough
      cases same : byte == expected with
      | true =>
        simpa [scan,derivative,sameByte,plain,nodes,maxStateNodes,same] using
          scan_epsilon plain fuel rest (position + 1)
            (trace ++ [.derived position (.literal expected) .epsilon]) tail
      | false =>
        simpa [scan,derivative,sameByte,plain,nodes,maxStateNodes,same] using
          scan_zero plain fuel rest (position + 1)
            (trace ++ [.derived position (.literal expected) .zero]) tail

def exactConfiguration : Configuration :=
  ⟨.byteRegular,some (.literal 65),some plain,some .full,false,false,.allowMatches,maxBudget⟩
def exactProgram : Program := .regex exactConfiguration
def exactApproval : Approval :=
  ⟨.byteRegular,plain,.full,false,false,fun input => input == [65],fun input => input == [65]⟩

theorem full_literal (expected input)
    (short : input.length ≤ maxInputBytes) :
    (run plain .full false false maxBudget (.literal expected) input).result = .ok (input == [expected]) := by
  have scanned := scan_literal expected (maxBudget - 1) input 0 [.candidate ⟨0,input.length⟩]
    (by simp [maxInputBytes,maxBudget] at short ⊢; omega)
  simp only [run,candidates,List.filter_cons,List.filter_nil,Bool.not_false,Bool.true_or,Bool.and_self,
    ite_true,List.drop_zero,Nat.sub_zero,List.take_length,List.nil_append,runCandidates,maxBudget] at *
  rw [scanned]
  cases value : (input == [expected]) <;> simp_all

theorem exact_evaluation (input occurrence)
    (short : input.length ≤ maxInputBytes)
    (valid : input.all (fun byte => byte < 256) = true) :
    evaluate exactProgram ⟨occurrence,some input⟩ =
      .ran (event exactConfiguration input (some (.literal 65)) (.matched (input == [65]))
        (run plain .full false false maxBudget (.literal 65) input).trace) := by
  have matched := full_literal 65 input short
  have compiled : compile (.literal 65) = .ok (.literal 65) := rfl
  simp [evaluate,exactProgram,exactConfiguration,valid,Nat.not_lt.mpr short,
    compiled,matched]

theorem exact_event_contract (request execution)
    (actual : evaluate exactProgram request = .ran execution) :
    execution.configuration = exactConfiguration ∧ execution.result = .matched (execution.input == [65]) := by
  rcases request with ⟨occurrence,input⟩
  cases input with
  | none => simp [evaluate,exactProgram,exactConfiguration] at actual
  | some input =>
    by_cases short : input.length ≤ maxInputBytes
    · by_cases valid : input.all (fun byte => byte < 256) = true
      · have computed := exact_evaluation input occurrence short valid
        have same : execution = event exactConfiguration input (some (.literal 65)) (.matched (input == [65]))
            (run plain .full false false maxBudget (.literal 65) input).trace :=
          Evaluation.ran.inj (actual.symm.trans computed)
        subst execution
        exact ⟨rfl,rfl⟩
      · simp [evaluate,exactProgram,exactConfiguration,valid,Nat.not_lt.mpr short] at actual
    · simp [evaluate,exactProgram,exactConfiguration,Nat.lt_of_not_ge short] at actual

theorem exact_no_185 (request execution)
    (actual : evaluate exactProgram request = .ran execution) :
    ¬ IncorrectRegularExpression (model exactApproval exactProgram request execution actual).matching () :=
  agrees_excludes_185 (exact_event_contract request execution actual).2 Iff.rfl

theorem exact_no_625 (request execution)
    (actual : evaluate exactProgram request = .ran execution) :
    ¬ PermissiveRegularExpression (model exactApproval exactProgram request execution actual) () := by
  apply no_185_excludes_625 (exact_no_185 request execution actual)
  intro matched agrees
  change consume execution.configuration.use (.matched matched) = some true ↔ (execution.input == [65]) = true
  rw [(exact_event_contract request execution actual).1]
  simpa [model,exactApproval,Decision.Agrees,exactConfiguration,consume] using agrees

theorem execute_audit (operation request history) :
    (execute operation request history).2 = history ++ [⟨request.occurrence,summarize (operation request)⟩] := rfl

end CWE.RegularExpressionRuntime
