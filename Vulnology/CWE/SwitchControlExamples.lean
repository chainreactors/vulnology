import Vulnology.CWE.SwitchControlProtocol

namespace CWE.SwitchControlExamples

open SwitchControlProtocol

def deadDefault : Program := .deadSwitch (some missingDefaultTokens)
def deadBreak : Program := .deadSwitch (some missingBreakTokens)
def lastTokens : List Token := [.label (.caseOf 0),.statement first,.breakSwitch,
  .label (.caseOf 1),.statement second]
def lastOnly : Program := .switch (some lastTokens)
def returnTokens : List Token := [.label (.caseOf 0),.statement first,.returnSwitch,
  .label (.caseOf 1),.statement second,.breakSwitch,.label .defaultCase,.statement .noop,.breakSwitch]
def returning : Program := .switch (some returnTokens)
def groupedTokens : List Token := [.label (.caseOf 0),.label (.caseOf 1),.statement second,.breakSwitch,
  .label .defaultCase,.statement .noop,.breakSwitch]
def grouped : Program := .switch (some groupedTokens)
def groupedBranches : List Branch := [⟨.caseOf 0,[],.fallthrough⟩,b,fallbackBranch]
def emptyStopTokens (stop : Token) : List Token := [
  .label (.caseOf 0),.label (.caseOf 1),stop,
  .label (.caseOf 2),.statement second,.breakSwitch,
  .label .defaultCase,.statement .noop,.breakSwitch]
def emptyBreak : Program := .switch (some (emptyStopTokens .breakSwitch))
def emptyReturn : Program := .switch (some (emptyStopTokens .returnSwitch))
def emptyStopBranches (stop : Stop) : List Branch := [
  ⟨.caseOf 0,[],.fallthrough⟩,⟨.caseOf 1,[],stop⟩,
  ⟨.caseOf 2,[second],.breakSwitch⟩,fallbackBranch]
def emptyNextTokens : List Token := [.label (.caseOf 0),.statement first,.label (.caseOf 1),.breakSwitch,
  .label .defaultCase,.statement .noop,.breakSwitch]
def emptyNext : Program := .switch (some emptyNextTokens)
def noopTokens : List Token := [.label (.caseOf 0),.statement .noop,
  .label (.caseOf 1),.statement .noop,.breakSwitch,.label .defaultCase,.statement .noop,.breakSwitch]
def noopSwitch : Program := .switch (some noopTokens)
def noopA : Branch := ⟨.caseOf 0,[.noop],.fallthrough⟩
def noopB : Branch := ⟨.caseOf 1,[.noop],.breakSwitch⟩
def oneCase : Program := .switch (some [.label (.caseOf 0),.statement first,.breakSwitch])
def oldAudit : Audit := ⟨5,.returned⟩

theorem dead_default_still_478 : MissingDefaultCase (staticModel deadDefault) () :=
  missing_default_is_478

theorem missing_default_even_exhaustive_domain :
    (∀ selector, admitted restricted.domain selector = true → selector = 0) ∧
    MissingDefaultCase (staticModel missingDefault) () := by
  refine ⟨?_,missing_default_is_478⟩
  intro selector allowed
  exact of_decide_eq_true allowed

theorem dead_no_484 : ¬ OmittedBreakInSwitch (switchModel approved deadBreak) () := by
  apply absent_execution_no_484
  intro request event impossible
  cases impossible

theorem return_stops_without_break : ¬ OmittedBreakInSwitch (switchModel approved returning) () := by
  apply stopped_switch_no_484 (branches := [{a with stop := .returnSwitch},b,fallbackBranch]) rfl
  intro branch member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> decide

theorem last_no_484 : ¬ OmittedBreakInSwitch (switchModel approved lastOnly) () := by
  apply at_most_one_code_branch_no_484
  intro request event actual
  rcases switch_event (branches := [a,{b with stop := .fallthrough}]) rfl actual with
    ⟨selector,before,_,_,_,rfl⟩
  by_cases zero : selector = 0
  · subst selector; change 1 ≤ 1; decide
  · by_cases one : selector = 1
    · subst selector; change 1 ≤ 1; decide
    · simp [run,select,suffixAt,a,b,zero,one,eq_comm,visits,codeTrace]

theorem grouped_single_code_branch {request event}
    (actual : evaluate approved grouped request = .ran event) :
    (codeTrace event.visited).length ≤ 1 := by
  rcases switch_event (branches := groupedBranches) rfl actual with
    ⟨selector,before,_,_,_,rfl⟩
  by_cases zero : selector = 0
  · subst selector; change 1 ≤ 1; decide
  · by_cases one : selector = 1
    · subst selector; change 1 ≤ 1; decide
    · simp [run,select,suffixAt,groupedBranches,b,fallbackBranch,zero,one,eq_comm,visits,codeTrace]

theorem grouped_labels_no_484 : ¬ OmittedBreakInSwitch (switchModel approved grouped) () :=
  at_most_one_code_branch_no_484 _ _ (fun _ _ => grouped_single_code_branch)

theorem grouped_labels_no_670 : ¬ AlwaysIncorrectControlFlowImplementation (flowModel approved grouped) :=
  at_most_one_code_branch_no_670 (branches := groupedBranches) rfl (fun _ _ => grouped_single_code_branch)

theorem grouped_label_actual_and_reference (before : Nat) :
    evaluate approved grouped ⟨41,some 0,some before⟩ =
      .ran ⟨[⟨.caseOf 0,[],.fallthrough⟩,b],[second],before + 1⟩ ∧
    reference approved groupedBranches 0 before = before + 1 := ⟨rfl,rfl⟩

theorem empty_stop_single_code_branch {token stop request event}
    (parsed : sourceParse (.switch (some (emptyStopTokens token))) = .ok (emptyStopBranches stop))
    (stops : stop ≠ .fallthrough)
    (actual : evaluate approved (.switch (some (emptyStopTokens token))) request = .ran event) :
    (codeTrace event.visited).length ≤ 1 := by
  rcases switch_event parsed actual with ⟨selector,before,_,_,_,rfl⟩
  by_cases zero : selector = 0
  · subst selector; simp [run,select,suffixAt,emptyStopBranches,visits,codeTrace,stops]
  · by_cases one : selector = 1
    · subst selector; simp [run,select,suffixAt,emptyStopBranches,visits,codeTrace,stops]
    · by_cases two : selector = 2
      · subst selector; change 1 ≤ 1; decide
      · simp [run,select,suffixAt,emptyStopBranches,fallbackBranch,zero,one,two,eq_comm,visits,codeTrace]

theorem empty_break_actual_and_reference (before : Nat) :
    evaluate approved emptyBreak ⟨41,some 0,some before⟩ =
      .ran ⟨[⟨.caseOf 0,[],.fallthrough⟩,⟨.caseOf 1,[],.breakSwitch⟩],[],before⟩ ∧
    reference approved (emptyStopBranches .breakSwitch) 0 before = before := ⟨rfl,rfl⟩

theorem empty_return_actual_and_reference (before : Nat) :
    evaluate approved emptyReturn ⟨41,some 0,some before⟩ =
      .ran ⟨[⟨.caseOf 0,[],.fallthrough⟩,⟨.caseOf 1,[],.returnSwitch⟩],[],before⟩ ∧
    reference approved (emptyStopBranches .returnSwitch) 0 before = before := ⟨rfl,rfl⟩

theorem empty_break_no_670 : ¬ AlwaysIncorrectControlFlowImplementation (flowModel approved emptyBreak) := by
  apply at_most_one_code_branch_no_670 (branches := emptyStopBranches .breakSwitch) rfl
  exact fun _ _ => empty_stop_single_code_branch rfl (by decide)

theorem empty_return_no_670 : ¬ AlwaysIncorrectControlFlowImplementation (flowModel approved emptyReturn) := by
  apply at_most_one_code_branch_no_670 (branches := emptyStopBranches .returnSwitch) rfl
  exact fun _ _ => empty_stop_single_code_branch rfl (by decide)

theorem empty_next_no_484 : ¬ OmittedBreakInSwitch (switchModel approved emptyNext) () := by
  apply at_most_one_code_branch_no_484
  intro request event actual
  rcases switch_event (branches := [{a with stop := .fallthrough},⟨.caseOf 1,[],.breakSwitch⟩,fallbackBranch]) rfl actual with
    ⟨selector,before,_,_,_,rfl⟩
  by_cases zero : selector = 0
  · subst selector; change 1 ≤ 1; decide
  · by_cases one : selector = 1
    · subst selector; change 0 ≤ 1; decide
    · simp [run,select,suffixAt,a,fallbackBranch,zero,one,eq_comm,visits,codeTrace]

theorem noops_still_484 : OmittedBreakInSwitch (switchModel approved noopSwitch) () := by
  refine ⟨trivial,sample,[],noopA,noopB,[],⟨0,rfl,rfl⟩,?_,?_,?_,?_,rfl,rfl⟩
  · exact ⟨run [noopA,noopB,fallbackBranch] 0 0,rfl,rfl⟩
  · decide
  · simp [switchModel,noopA]
  · simp [switchModel,noopB]

theorem noops_preserve_current_state (before : Nat) :
    evaluate approved noopSwitch ⟨41,some 0,some before⟩ =
      .ran ⟨[noopA,noopB],[.noop,.noop],before⟩ := rfl

theorem noop_fallthrough_preserves_all_results :
    ¬ AlwaysIncorrectControlFlowImplementation (flowModel approved noopSwitch) := by
  apply correctImplementations_exclude_alwaysIncorrect
  intro request event _ actual
  let branches := [noopA, noopB, fallbackBranch]
  have parsed : sourceParse noopSwitch = .ok branches := rfl
  obtain ⟨selector, before, selected, initial, _, rfl⟩ := switch_event parsed actual
  refine ⟨branches, selector, before, parsed, selected, initial, ?_⟩
  cases selector with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem one_case_no_478 : ¬ MissingDefaultCase (staticModel oneCase) () := by
  have parsed : sourceParse oneCase = .ok [a] := rfl
  simp [MissingDefaultCase,staticModel,parsed,caseLabels,a]

theorem no_parsed_switch_no_478 (program)
    (absent : ∀ branches, sourceParse program ≠ .ok branches) :
    ¬ MissingDefaultCase (staticModel program) () := by
  rintro ⟨_,_,⟨branches,parsed,_⟩,_⟩
  exact absent branches parsed

theorem missing_break_actual_double_increment (before : Nat) :
    evaluate approved missingBreak ⟨41,some 0,some before⟩ =
      .ran ⟨[{a with stop := .fallthrough},b],[first,second],before + 1 + 1⟩ := rfl

theorem legal_available (selector before : Nat) :
    evaluate approved repaired ⟨41,some selector,some before⟩ = .ran (run safeBranches selector before) := rfl

theorem legal_semantics (selector before : Nat) :
    (run safeBranches selector before).after =
      if selector = 0 ∨ selector = 1 then before + 1 else before := by
  by_cases zero : selector = 0
  · subst selector; simp [run,select,suffixAt,safeBranches,a,b,fallbackBranch,visits,statements,
      first,BlockControlProtocol.sequence,BlockControlProtocol.step]
  · by_cases one : selector = 1
    · subst selector; simp [run,select,suffixAt,safeBranches,a,b,fallbackBranch,visits,statements,
        second,BlockControlProtocol.sequence,BlockControlProtocol.step]
    · simp [run,select,suffixAt,safeBranches,a,b,fallbackBranch,zero,one,eq_comm,visits,statements,
        BlockControlProtocol.sequence,BlockControlProtocol.step]

end CWE.SwitchControlExamples
