import Vulnology.CWE.BooleanExpressionProtocol

namespace CWE.BooleanExpressionExamples

open BooleanExpressionProtocol

def oldAudit : Audit := ⟨5,.returned⟩
def literalTrue : Program := .expression (some (.literal true))
def literalFalse : Program := .expression (some (.literal false))
def atZero : Request := ⟨51,some 0⟩
def atOne : Request := ⟨52,some 1⟩

def failsOnOne (input : Nat) : Evaluation :=
  if input = 1 then .error .denied else evaluate approved tautology ⟨51,some input⟩

def failingModel : BooleanExpressionEvaluation Unit Nat Expression :=
  { model approved tautology with
    evaluates := fun _ expression input value => failsOnOne input = .computed ⟨expression,input,value⟩ }

theorem one_failed_input_no_always (value : Bool) :
    ¬ ExpressionAlwaysEvaluatesTo failingModel () value := by
  apply failed_input_excludes_always (input := 1) rfl
  intro expression _ result impossible
  cases impossible

theorem tautology_no_570 : ¬ ExpressionAlwaysFalse (model approved tautology) () := by
  intro uniform
  have impossible := ((always_iff (expression := trueExpression) rfl false).1 uniform).2 0 rfl
  cases impossible

theorem contradiction_no_571 : ¬ ExpressionAlwaysTrue (model approved contradiction) () := by
  intro uniform
  have impossible := ((always_iff (expression := falseExpression) rfl true).1 uniform).2 0 rfl
  cases impossible

theorem literal_true_is_571 : ExpressionAlwaysTrue (model approved literalTrue) () := by
  apply (always_iff (expression := .literal true) rfl true).2
  exact ⟨⟨0,rfl⟩,fun _ _ => rfl⟩

theorem literal_false_is_570 : ExpressionAlwaysFalse (model approved literalFalse) () := by
  apply (always_iff (expression := .literal false) rfl false).2
  exact ⟨⟨0,rfl⟩,fun _ _ => rfl⟩

theorem constant_return_no_always (value result : Bool) :
    ¬ ExpressionAlwaysEvaluatesTo (model approved (.constant value)) () result := by
  apply no_parsed_source_no_always
  intro expression impossible
  cases impossible

theorem rejected_no_always (value : Bool) :
    ¬ ExpressionAlwaysEvaluatesTo (model approved .reject) () value := by
  apply no_parsed_source_no_always
  intro expression impossible
  cases impossible

theorem missing_source_no_always (value : Bool) :
    ¬ ExpressionAlwaysEvaluatesTo (model approved (.expression none)) () value := by
  apply no_parsed_source_no_always
  intro expression impossible
  cases impossible

theorem source_single (environment program occurrence first second)
    (knownFirst : (model environment program).sourceExpression occurrence first)
    (knownSecond : (model environment program).sourceExpression occurrence second) : first = second :=
  Except.ok.inj (knownFirst.symm.trans knownSecond)

theorem both_constant_properties_impossible (environment program) :
    ¬ (ExpressionAlwaysTrue (model environment program) () ∧
      ExpressionAlwaysFalse (model environment program) ()) :=
  always_true_and_false_exclusive (source_single environment program) ()

theorem true_expression_available (input : Nat) :
    evaluate approved tautology ⟨51,some input⟩ = .computed ⟨trueExpression,input,true⟩ := by
  change evaluate approved tautology ⟨1,some input⟩ = _
  rw [expression_available approved tautology trueExpression rfl input rfl,true_denotation]

theorem false_expression_available (input : Nat) :
    evaluate approved contradiction ⟨51,some input⟩ = .computed ⟨falseExpression,input,false⟩ := by
  change evaluate approved contradiction ⟨1,some input⟩ = _
  rw [expression_available approved contradiction falseExpression rfl input rfl,false_denotation]

end CWE.BooleanExpressionExamples
