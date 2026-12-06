import Vulnology.CWE.RegularExpressionProperties

namespace CWE.RegularExpressionExamples

open RegularExpressionRuntime

def configuration (source : Syntax) (flags : Flags) (mode : Mode) (use : Use) : Configuration :=
  { exactConfiguration with source := some source, flags := some flags, mode := some mode, use := use }

def observation (source : Syntax) (expression : Regex) (flags : Flags) (mode : Mode) (use : Use)
    (input : List Nat) (matched : Bool) : Event :=
  let config := configuration source flags mode use
  event config input (some expression) (.matched matched)
    (run flags mode false false maxBudget expression input).trace

def request (input : List Nat) : Request := ⟨71,some input⟩
def broad : Program := .regex (configuration .any plain .full .allowMatches)
def broadEvent := observation .any .any plain .full .allowMatches [66] true
def narrow : Program := .regex (configuration .zero plain .full .allowMatches)
def narrowEvent := observation .zero .zero plain .full .allowMatches [65] false
def searching : Program := .regex (configuration (.literal 65) plain .search .allowMatches)
def searchEvent := observation (.literal 65) (.literal 65) plain .search .allowMatches [88,65,89] true
def prefixing : Program := .regex (configuration (.literal 65) plain .prefix .allowMatches)
def prefixEvent := observation (.literal 65) (.literal 65) plain .prefix .allowMatches [65,88] true
def folded : Program := .regex (configuration (.literal 65) ⟨true,false⟩ .full .allowMatches)
def foldedEvent := observation (.literal 65) (.literal 65) ⟨true,false⟩ .full .allowMatches [97] true
def dotAll : Program := .regex (configuration .any ⟨false,true⟩ .full .allowMatches)
def dotAllEvent := observation .any .any ⟨false,true⟩ .full .allowMatches [10] true
def observing : Program := .regex (configuration .any plain .full .observe)
def observedEvent := observation .any .any plain .full .observe [66] true
def denyMiss : Program := .regex (configuration .zero plain .full .denyMatches)
def denyEvent := observation .zero .zero plain .full .denyMatches [65] false
def denyApproval : Approval :=
  ⟨.byteRegular,plain,.full,false,false,fun input => input == [65],fun input => !(input == [65])⟩

theorem broad_actual : evaluate broad (request [66]) = .ran broadEvent := by decide
theorem narrow_actual : evaluate narrow (request [65]) = .ran narrowEvent := by decide
theorem search_actual : evaluate searching (request [88,65,89]) = .ran searchEvent := by decide
theorem prefix_actual : evaluate prefixing (request [65,88]) = .ran prefixEvent := by decide
theorem folded_actual : evaluate folded (request [97]) = .ran foldedEvent := by decide
theorem dotAll_actual : evaluate dotAll (request [10]) = .ran dotAllEvent := by decide
theorem observed_actual : evaluate observing (request [66]) = .ran observedEvent := by decide
theorem deny_actual : evaluate denyMiss (request [65]) = .ran denyEvent := by decide

theorem broad_625 : PermissiveRegularExpression (model exactApproval broad (request [66]) broadEvent broad_actual) () :=
  false_acceptance_is_625 rfl (by decide) rfl rfl (by decide)
theorem search_625 : PermissiveRegularExpression (model exactApproval searching (request [88,65,89]) searchEvent search_actual) () :=
  false_acceptance_is_625 rfl (by decide) rfl rfl (by decide)
theorem prefix_625 : PermissiveRegularExpression (model exactApproval prefixing (request [65,88]) prefixEvent prefix_actual) () :=
  false_acceptance_is_625 rfl (by decide) rfl rfl (by decide)
theorem folded_625 : PermissiveRegularExpression (model exactApproval folded (request [97]) foldedEvent folded_actual) () :=
  false_acceptance_is_625 rfl (by decide) rfl rfl (by decide)
theorem dotAll_625 : PermissiveRegularExpression (model exactApproval dotAll (request [10]) dotAllEvent dotAll_actual) () :=
  false_acceptance_is_625 rfl (by decide) rfl rfl (by decide)
theorem deny_625 : PermissiveRegularExpression (model denyApproval denyMiss (request [65]) denyEvent deny_actual) () :=
  false_acceptance_is_625 rfl (by decide) rfl rfl (by decide)

def wideMatchApproval : Approval := { exactApproval with expectedMatch := fun _ => true }
theorem accurate_wide_match_still_625 :
    ¬ IncorrectRegularExpression (model wideMatchApproval broad (request [66]) broadEvent broad_actual).matching () ∧
    PermissiveRegularExpression (model wideMatchApproval broad (request [66]) broadEvent broad_actual) () :=
  ⟨agrees_excludes_185 rfl (by decide),false_acceptance_is_625 rfl (by decide) rfl rfl (by decide)⟩

def unrelatedGate : RegularExpressionRestriction Unit Configuration (List Nat) where
  matching := (model wideMatchApproval broad (request [66]) broadEvent broad_actual).matching
  consume := fun _ _ => some true
  restricted := fun _ _ accepted => accepted = true
  allowed := fun _ input => exactApproval.allowed input = true

theorem unrelated_constant_gate_not_625 : ¬ PermissiveRegularExpression unrelatedGate () := by
  rintro ⟨_,_,_,_,_,corrected,repair⟩
  have impossible : true = false := Option.some.inj repair
  cases impossible

theorem narrow_185 : IncorrectRegularExpression (model exactApproval narrow (request [65]) narrowEvent narrow_actual).matching () :=
  wrong_match_is_185 rfl (by decide)
theorem narrow_no_625 : ¬ PermissiveRegularExpression (model exactApproval narrow (request [65]) narrowEvent narrow_actual) () :=
  rejected_no_625 rfl
theorem observed_185 : IncorrectRegularExpression (model exactApproval observing (request [66]) observedEvent observed_actual).matching () :=
  wrong_match_is_185 rfl (by decide)
theorem observed_no_625 : ¬ PermissiveRegularExpression (model exactApproval observing (request [66]) observedEvent observed_actual) () :=
  RegularExpressionRuntime.observed_no_625 rfl

def invalid : Program := .regex { exactConfiguration with source := some .missingOperand }
def invalidEvent := event { exactConfiguration with source := some .missingOperand } [65] none (.invalid .missingOperand) []
theorem invalid_actual : evaluate invalid (request [65]) = .ran invalidEvent := by decide
theorem invalid_185 : IncorrectRegularExpression (model exactApproval invalid (request [65]) invalidEvent invalid_actual).matching () :=
  invalid_pattern_is_185 rfl

def tiny : Program := .regex { exactConfiguration with budget := 2 }
theorem exhausted_keeps_partial_trace : evaluate tiny (request [65]) =
    .error (.engine (.exhausted 1)) [.candidate ⟨0,1⟩,.derived 0 (.literal 65) .epsilon] := by decide

def nullableTree : Nat → Syntax
  | 0 => .star (.alternate .epsilon (.literal 65))
  | depth + 1 => .sequence (nullableTree depth) (nullableTree depth)
def nullableExpression : Nat → Regex
  | 0 => .star (.alternate .epsilon (.literal 65))
  | depth + 1 => .sequence (nullableExpression depth) (nullableExpression depth)
def growing : Program := .regex { exactConfiguration with source := some (nullableTree 3) }
theorem state_limit_keeps_partial_trace :
    ∃ trace, evaluate growing (request [65,65]) = .error (.engine (.stateLimit 1)) trace ∧ trace.length = 3 := by
  exact ⟨(run plain .full false false maxBudget (nullableExpression 3) [65,65]).trace,
    by decide,by decide⟩

theorem actual_sequence_star_alternation :
    (run plain .full false false maxBudget
      (.sequence (.literal 65) (.star (.alternate (.literal 66) (.literal 67)))) [65,66,67,66]).result = .ok true := by decide
theorem anchored_search_rejects_surrounding_bytes :
    (run plain .search true true maxBudget (.literal 65) [88,65,89]).result = .ok false := by decide
theorem prefix_does_not_search_later :
    (run plain .prefix false false maxBudget (.literal 65) [88,65]).result = .ok false := by decide
theorem dot_does_not_match_newline_without_flag :
    (run plain .full false false maxBudget .any [10]).result = .ok false := by decide
theorem nullable_star_does_not_loop :
    (run plain .full false false maxBudget (.star .epsilon) []).result = .ok true := by decide

theorem errors_preserve_history (history : List Audit) :
    (execute (fun input => present .exact (evaluate tiny input)) (request [65]) history).2 =
      history ++ [⟨71,.error (.engine (.exhausted 1))⟩] := by
  rw [execute_audit,exhausted_keeps_partial_trace]
  rfl

end CWE.RegularExpressionExamples
