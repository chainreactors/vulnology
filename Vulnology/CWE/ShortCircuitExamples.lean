import Vulnology.CWE.ShortCircuitResume

namespace CWE.ShortCircuit.Examples

def visited : Trial := ⟨(false,false),some false,false,true,.right⟩
def bypassed : Trial := ⟨(true,false),none,false,false,.showBranch⟩
def either : Observation := ⟨.disjunction,[visited,bypassed]⟩

theorem reachable : either.meaning ∧ either.masked true ∧ ¬ either.masked false := by decide

theorem unreachable : ¬ (Observation.mk .disjunction [bypassed]).meaning ∧
    ¬ (Observation.mk .disjunction [{visited with leftChanged := true, rightChanged := false}]).meaning := by decide

theorem missed_only_with_evidence : either.missed true [(true,false)] visited true false ∧
    ¬ either.missed true [(false,false)] visited true false ∧
    ¬ either.missed true [(true,false)] visited false false ∧
    ¬ either.missed true [(true,false)] visited true true := by decide

theorem permitted_short_circuit : either.meaning ∧ bypassed ∈ either.trials ∧
    ¬ IncorrectControlFlowScoping (bypassed.resume [.showBranch]).model () :=
  ⟨reachable.1,by decide,fun h => ((resume_iff ..).mp h) (by decide)⟩

/-- The general condition admits arbitrarily many non-leading occurrences. Only
the third occurrence writes the product, and a distinct run cannot supply the effect. -/
def third (sameRun : Bool) : Condition Nat Bool Unit :=
  ⟨0,[1,2],fun _ => True,fun r site => r = true ∧ site = 2,fun r site _ => r = sameRun ∧ site = 2⟩

theorem third_operand : IncorrectShortCircuitEvaluation (third true) ∧ ¬ IncorrectShortCircuitEvaluation (third false) := by
  refine ⟨⟨2,by decide,by decide,true,(),trivial,⟨rfl,rfl⟩,rfl,rfl⟩,?_⟩
  rintro ⟨_,_,_,_,_,_,⟨rfl,_⟩,bad,_⟩
  cases bad

end CWE.ShortCircuit.Examples
