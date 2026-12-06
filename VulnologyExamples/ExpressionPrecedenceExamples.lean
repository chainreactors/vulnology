import Vulnology.CWE.PrecedenceControlFlow

namespace CWE.ExpressionPrecedenceExamples

open ExpressionPrecedenceProtocol

def coincidental : Request := ⟨21, some 0, some 1, some 2⟩
def differing : Request := ⟨21, some 1, some 1, some 2⟩
def coincidentalEvent : Event := ⟨⟨actual, true⟩, ⟨0, 1, 2⟩, 2⟩
def differingEvent : Event := ⟨⟨actual, true⟩, ⟨1, 1, 2⟩, 3⟩
def oldAudit : Audit := ⟨1, .returned⟩

theorem current_coincidence_still_783 :
    OperatorPrecedenceLogicError (model approvedParser approved mistaken coincidental coincidentalEvent rfl) () ∧
      (calculation approvedParser approved mistaken coincidental coincidentalEvent rfl).correct () coincidentalEvent.value :=
  ⟨mistaken_is_783 _ _ rfl, rfl⟩

theorem actual_logic_difference :
    evaluate approvedParser approved mistaken differing = .computed differingEvent ∧
      differingEvent.value ≠ denote intended differingEvent.context := ⟨rfl, by decide⟩

theorem algebraically_equal_trees : sumLeft ≠ sumRight ∧ ∀ context, denote sumLeft context = denote sumRight context :=
  ⟨by decide, sums_equal⟩

abbrev pathModel := expressionPath approvedParser approved mistaken

theorem coincidental_path_not_670 : ¬ AlwaysIncorrectControlFlowImplementation pathModel := by
  rintro ⟨⟨⟩, _, wrong⟩
  exact wrong coincidental coincidentalEvent trivial rfl trivial rfl

theorem zero_domain_no_783 (request event)
    (execution : evaluate approvedParser zeros mistaken request = .computed event) :
    ¬ OperatorPrecedenceLogicError (model approvedParser zeros mistaken request event execution) () := by
  rcases expression_event (parsed := ⟨actual, true⟩) rfl execution with ⟨context, _, _, same⟩
  cases same
  rintro ⟨_, tree, intended, inputs, result, ⟨rfl, rfl, rfl⟩, rfl, _, _, _, ⟨witness, allowed, different⟩⟩
  have zero : witness.a = 0 := by simpa [zeros] using allowed
  simp [denote, actual, ExpressionPrecedenceProtocol.intended, atomValue, zeros, zero] at different

def changedOperators : Environment := ⟨sumLeft, fun _ => true⟩
def swappedTree : Tree := .binary .multiply (.binary .add (.atom .b) (.atom .a)) (.atom .c)
def changedOperands : Environment := ⟨swappedTree, fun _ => true⟩

theorem changed_operators_no_783 (request event)
    (execution : evaluate approvedParser changedOperators mistaken request = .computed event) :
    ¬ OperatorPrecedenceLogicError (model approvedParser changedOperators mistaken request event execution) () := by
  rcases expression_event (parsed := ⟨actual, true⟩) rfl execution with ⟨context, _, _, same⟩
  cases same
  apply nonRegrouping_excludes_precedenceError
  rintro tree intended inputs result ⟨rfl, rfl, rfl⟩ rfl
  change ¬ tokensOf actual = tokensOf sumLeft
  decide

theorem changed_operands_no_783 (request event)
    (execution : evaluate approvedParser changedOperands mistaken request = .computed event) :
    ¬ OperatorPrecedenceLogicError (model approvedParser changedOperands mistaken request event execution) () := by
  rcases expression_event (parsed := ⟨actual, true⟩) rfl execution with ⟨context, _, _, same⟩
  cases same
  apply nonRegrouping_excludes_precedenceError
  rintro tree intended inputs result ⟨rfl, rfl, rfl⟩ rfl
  change ¬ tokensOf actual = tokensOf swappedTree
  decide

theorem non_grouping_logic_differences :
    ChangesLogic changedOperators actual changedOperators.intended ∧
    ChangesLogic changedOperands actual changedOperands.intended :=
  ⟨⟨⟨1,1,2⟩, rfl, by decide⟩, ⟨⟨1,1,2⟩, rfl, by decide⟩⟩

end CWE.ExpressionPrecedenceExamples
