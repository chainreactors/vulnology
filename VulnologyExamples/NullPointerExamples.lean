import Vulnology.CWE.UncheckedNullExecution

namespace CWE.NullPointerExamples

open NullPointerProtocol

abbrev heapEnvironment : TypedResourceProtocol.Environment := ⟨
  some [⟨1, .scalar, 1, 1⟩], some [⟨.scalar, 1, .scalar, 1, .scalar⟩]⟩
abbrev environment : NullPointerProtocol.Environment := ⟨heapEnvironment, some [], some .fault⟩
abbrev pointer : TypedResourceProtocol.Pointer := ⟨100, 1, ⟨.scalar, some 1⟩, none⟩
abbrev allocation : TypedResourceProtocol.OriginRequest := ⟨100, .scalar, 1, [42]⟩
abbrev failedCall : Call := ⟨0, .lookup 9, some .null, .failure⟩
abbrev failedState : NullPointerProtocol.State := (produce environment initial (.lookup 9)).1
abbrev failedRequest : Request := ⟨.returned 0, .scalar⟩
abbrev failedRead : NullPointerProtocol.Read := ⟨1, failedRequest, .null, some 0, .nullFault, none⟩

def failedContext : ReadContext unchecked environment where
  trace := [.produce (.lookup 9)]
  before := failedState
  reachable := .cons rfl (.nil _)
  request := failedRequest
  execution := failedRead
  actual := rfl
  sameRequest := rfl

theorem real_failed_return_reaches_actual_null_dereference :
    NullPointerDereference failedContext.model failedRead :=
  ⟨rfl, .null, ⟨rfl, rfl⟩, trivial, rfl⟩

theorem same_unchecked_failure_return_forms_complete_chain :
    UncheckedNullReturnDereference failedContext.chainModel failedCall failedRead :=
  ⟨List.mem_cons_self, List.mem_cons_self, trivial, rfl, .null, 0, 1,
    rfl, trivial, rfl, rfl, rfl, ⟨rfl, rfl⟩, trivial, rfl,
    ⟨List.mem_cons_self, rfl⟩, ⟨rfl, rfl⟩, (by change (0 : Nat) < 1; decide), ⟨rfl, rfl, rfl, rfl⟩⟩

theorem chain_reuses_same_unchecked_return_witness :
    UncheckedReturnValue failedContext.returnChecks failedCall :=
  uncheckedNullChain_starts_with_same_uncheckedReturn same_unchecked_failure_return_forms_complete_chain

theorem chain_has_same_actual_resultant_null_dereference :
    NullPointerDereference failedContext.model failedRead :=
  uncheckedNullChain_results_in_same_nullDereference same_unchecked_failure_return_forms_complete_chain

theorem whole_unchecked_caller_really_dereferences_null :
    (run unchecked environment initial (.lookup 9) .scalar).2 = .read failedRead := rfl

theorem checked_caller_performs_check_and_prevents_dereference :
    (run checked environment initial (.lookup 9) .scalar).2 = .stopped .exceptionalReturn ∧
    (run checked environment initial (.lookup 9) .scalar).1.reads = [] ∧
    ((run checked environment initial (.lookup 9) .scalar).1.checks.head?).map Check.exceptional = some true :=
  ⟨rfl, rfl, rfl⟩

theorem null_guard_refusal_is_not_an_actual_dereference :
    (read environment failedState failedRequest).2 = .refused .nullGuard ∧
    (read environment failedState failedRequest).1.reads = [] := ⟨rfl, rfl⟩

theorem returning_inspecting_and_comparing_null_do_not_dereference :
    failedCall.value = some .null ∧
    (inspect failedState (.returned 0)).2 = .inspected .null ∧
    (inspect failedState (.returned 0)).1.reads = [] ∧
    (check .correct failedState 0).1.reads = [] := ⟨rfl, rfl, rfl, rfl⟩

abbrev wrongState : NullPointerProtocol.State := (check .wrongFalse failedState 0).1
abbrev wrongRead : NullPointerProtocol.Read := ⟨2, failedRequest, .null, some 0, .nullFault, none⟩

def wrongContext : ReadContext wrongCheck environment where
  trace := [.produce (.lookup 9), .check 0]
  before := wrongState
  reachable := .cons rfl (.cons rfl (.nil _))
  request := failedRequest
  execution := wrongRead
  actual := rfl
  sameRequest := rfl

theorem wrong_performed_check_still_reaches_null_dereference :
    NullPointerDereference wrongContext.model wrongRead := ⟨rfl, .null, ⟨rfl, rfl⟩, trivial, rfl⟩
theorem wrong_check_reuses_incorrect_return_check_model :
    IncorrectReturnValueCheck wrongContext.returnChecks failedCall :=
  ⟨List.mem_cons_self, .null, rfl, trivial, rfl, rfl⟩
theorem a_performed_wrong_check_is_not_the_unchecked_chain :
    ¬ UncheckedNullReturnDereference wrongContext.chainModel failedCall wrongRead := by
  apply checkedReturns_exclude_uncheckedNullChain
  intro value returned _
  have equal : Nullable.null = value := Option.some.inj returned
  subst value
  intro impossible
  cases impossible

theorem whole_wrong_check_caller_reaches_actual_null_read :
    (run wrongCheck environment initial (.lookup 9) .scalar).2 = .read wrongRead := rfl

abbrev ignoredState : NullPointerProtocol.State := (check .correct failedState 0).1

def ignoredContext : ReadContext ignoreCorrectCheck environment where
  trace := [.produce (.lookup 9), .check 0]
  before := ignoredState
  reachable := .cons rfl (.cons rfl (.nil _))
  request := failedRequest
  execution := wrongRead
  actual := rfl
  sameRequest := rfl

theorem ignoring_a_correct_check_is_still_null_dereference :
    NullPointerDereference ignoredContext.model wrongRead := ⟨rfl, .null, ⟨rfl, rfl⟩, trivial, rfl⟩
theorem ignored_correct_check_is_not_missing_check_chain :
    ¬ UncheckedNullReturnDereference ignoredContext.chainModel failedCall wrongRead := by
  apply checkedReturns_exclude_uncheckedNullChain
  intro value returned _
  have equal : Nullable.null = value := Option.some.inj returned
  subst value
  intro impossible
  cases impossible

abbrev literalRequest : Request := ⟨.literal (some .null), .scalar⟩
abbrev literalRead : NullPointerProtocol.Read := ⟨0, literalRequest, .null, none, .nullFault, none⟩

def literalContext : ReadContext unchecked environment where
  trace := []
  before := initial
  reachable := .nil _
  request := literalRequest
  execution := literalRead
  actual := rfl
  sameRequest := rfl

theorem direct_null_dereference_needs_no_function_failure :
    NullPointerDereference literalContext.model literalRead := ⟨rfl, .null, ⟨rfl, rfl⟩, trivial, rfl⟩
theorem no_call_means_no_unchecked_return_chain (call : Call) :
    ¬ UncheckedNullReturnDereference literalContext.chainModel call literalRead := by
  intro chain
  exact List.not_mem_nil chain.1

abbrev pureCall : Call := ⟨0, .constantNull, some .null, .success⟩
abbrev pureState : NullPointerProtocol.State := (produce environment initial .constantNull).1

def pureContext : ReadContext unchecked environment where
  trace := [.produce .constantNull]
  before := pureState
  reachable := .cons rfl (.nil _)
  request := failedRequest
  execution := failedRead
  actual := rfl
  sameRequest := rfl

theorem legitimate_null_return_can_still_be_misused_by_dereference :
    NullPointerDereference pureContext.model failedRead := ⟨rfl, .null, ⟨rfl, rfl⟩, trivial, rfl⟩
theorem successful_pure_null_return_is_not_failure_chain :
    ¬ UncheckedNullReturnDereference pureContext.chainModel pureCall failedRead := by
  intro chain
  exact chain.2.2.1

abbrev twoCallsState : NullPointerProtocol.State := (produce environment failedState .constantNull).1
abbrev secondPureCall : Call := ⟨1, .constantNull, some .null, .success⟩
abbrev secondRequest : Request := ⟨.returned 1, .scalar⟩
abbrev secondRead : NullPointerProtocol.Read := ⟨2, secondRequest, .null, some 1, .nullFault, none⟩

def unrelatedContext : ReadContext unchecked environment where
  trace := [.produce (.lookup 9), .produce .constantNull]
  before := twoCallsState
  reachable := .cons rfl (.cons rfl (.nil _))
  request := secondRequest
  execution := secondRead
  actual := rfl
  sameRequest := rfl

theorem both_leaf_weaknesses_without_the_actual_chain :
    UncheckedReturnValue unrelatedContext.returnChecks failedCall ∧
    NullPointerDereference unrelatedContext.model secondRead ∧
    ¬ UncheckedNullReturnDereference unrelatedContext.chainModel failedCall secondRead := by
  refine ⟨⟨List.mem_cons_self, .null, rfl, trivial, rfl⟩,
    ⟨rfl, .null, ⟨rfl, rfl⟩, trivial, rfl⟩, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, flow⟩
  have impossible : some (1 : Nat) = some 0 := flow.2.1
  cases impossible

theorem equal_null_values_do_not_prove_same_source :
    failedCall.value = secondPureCall.value ∧ secondRead.source ≠ some failedCall.occurrence :=
  ⟨rfl, by decide⟩

end CWE.NullPointerExamples
