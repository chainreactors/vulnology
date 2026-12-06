import Vulnology.CWE.MemberField
import Vulnology.Theories.DistinctValues

namespace CWE

/-- At most one distinct Create action can have this class as its target. -/
def SingletonClass (targets : Action → Class → Prop) (owner : Class) : Prop :=
  ∀ first second, targets first owner → targets second owner → first = second

def StaticMemberDataElementOutsideOfSingleton (f : MemberField Class) (targets : Action → Class → Prop) : Prop :=
  f.mutableStatic = true ∧ ¬ SingletonClass targets f.owner

namespace SingletonClass

theorem not_of_two {targets : Action → Class → Prop} {owner first second}
    (a : targets first owner) (b : targets second owner) (distinct : first ≠ second) :
    ¬ SingletonClass targets owner := fun one => distinct (one first second a b)

theorem not_singleton_iff {targets : Action → Class → Prop} {owner} :
    ¬ SingletonClass targets owner ↔ ∃ a b, targets a owner ∧ targets b owner ∧ a ≠ b := by
  classical
  constructor
  · intro multiple
    apply Classical.byContradiction
    exact fun none => multiple (fun a b ha hb => Classical.byContradiction
      (fun diff => none ⟨a, b, ha, hb, diff⟩))
  · rintro ⟨_, _, ha, hb, different⟩
    exact not_of_two ha hb different

/-- Sites are witnesses from one admitted region. Further actions elsewhere
may exist. Positive and negative verdicts must survive all such extensions. -/
structure Evidence where
  field : MemberField Nat
  sites : List Nat
  sufficient : field.mutableStatic = true → ∃ a ∈ sites, ∃ b ∈ sites, a ≠ b

def Evidence.Compatible (e : Evidence) (targets : Nat → Nat → Prop) : Prop :=
  ∀ site ∈ e.sites, targets site e.field.owner

theorem Evidence.transfer (e : Evidence) (compatible : e.Compatible targets) :
    e.field.mutableStatic = true ↔ StaticMemberDataElementOutsideOfSingleton e.field targets := by
  constructor
  · intro mutableField
    obtain ⟨a, ha, b, hb, different⟩ := e.sufficient mutableField
    exact ⟨mutableField, not_of_two (compatible a ha) (compatible b hb) different⟩
  · exact And.left

def Evidence.meaning (e : Evidence) : Prop :=
  ∀ targets, e.Compatible targets → StaticMemberDataElementOutsideOfSingleton e.field targets

theorem Evidence.correct (e : Evidence) : e.field.mutableStatic = true ↔ e.meaning := by
  constructor
  · exact fun flag _ agree => (e.transfer agree).mp flag
  · intro all
    exact (all (fun _ _ => True) (fun _ _ => True.intro)).1

abbrev twoSites (sites : List Nat) := DistinctValues.containsTwo sites

theorem twoSites_sound {sites} (two : twoSites sites = true) :
    ∃ a ∈ sites, ∃ b ∈ sites, a ≠ b := DistinctValues.sound two

end SingletonClass
end CWE
