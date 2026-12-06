import Vulnology.Mod.InputListProtection
import Vulnology.CWE.ComparisonModel

namespace CWE

def withDenylistFactors (list : InputListProtection Input Key)
    (independent : FactorComparison Input Entity Result Factor)
    (tested : Input → Key → Prop) (represents : Input → Key → Factor → Prop) :
    FactorComparison Input Entity Result Factor :=
  { independent with examined := fun input factor =>
    independent.examined input factor ∨
      ∃ key, key ∈ list.entries ∧ tested input key ∧ represents input key factor }

theorem incompleteDenylist_omits_a_required_comparison_factor :
    ∀ {Input Key Entity Result Factor : Type} {list : InputListProtection Input Key}
      {independent : FactorComparison Input Entity Result Factor}
      {tested : Input → Key → Prop} {represents : Input → Key → Factor → Prop}
      {input : Input} {factor : Factor} {result : Result},
    IncompleteDenylist list input →
    independent.comparison.Performed input result →
    independent.MultipleRequired input →
    (¬ list.validation.property input → independent.required input factor) →
    (∀ key, represents input key factor ↔ key = list.project input) →
    ¬ independent.examined input factor →
    ComparisonWithMissingFactors (withDenylistFactors list independent tested represents) input := by
  intro Input Key Entity Result Factor list independent tested represents input factor result
    child compared multiple required unique unchecked
  obtain ⟨_, _, unlisted, disallowed⟩ := child
  refine ⟨⟨result, compared⟩, multiple, factor, required disallowed, ?_⟩
  rintro (external | ⟨key, listed, _, represented⟩)
  · exact unchecked external
  · apply unlisted
    change list.project input ∈ list.entries
    rwa [← (unique key).mp represented]

namespace DenylistFactorExamples

open ListProtectionExamples

def inspection (additional : Bool) : FactorComparison Nat Nat Bool Bool where
  comparison := {
    inScope := fun _ => True
    reached := fun _ => True
    left := id
    right := fun _ => 0
    result := incomplete.validation.site.check
    securityRelevant := fun _ => True
    correct := fun input _ _ result => result = decide (safe input) }
  required := fun _ _ => True
  permitted := fun _ _ => True
  examined := fun _ factor => factor = false ∨ additional = true

def rules (additional : Bool) (represents : Nat → Nat → Bool → Prop) :=
  withDenylistFactors incomplete (inspection additional) (fun _ key => key = 0) represents

def factorOf (_ key : Nat) (factor : Bool) : Prop := factor = decide (key = 10)

end DenylistFactorExamples
end CWE
