import Vulnology.CWE.ObservedEnvironmentValues
import Vulnology.CWE.CredentialProvenanceModel

namespace CWE.HardCodedCredential

def selection (m : HardCodedCredential O D C) (binding : O → B) (key : B)
    (variation : D → D → EnvironmentValueUse.Variation) : EnvironmentValueUse D C :=
  EnvironmentValueUse.ofUses m.use.deployment (fun site value => binding site = key ∧ m.use.Used site value) variation

theorem embeddedBindingAcrossDeployments :
    ∀ {O D C B : Type} {m : HardCodedCredential O D C} {binding : O → B}
      {variation : D → D → EnvironmentValueUse.Variation} {first second : O},
    UseOfHardCodedCredentials m first →
    binding second = binding first →
    (∃ value, m.use.Used second value) →
    (∀ site value, binding site = binding first → m.use.Used site value →
      m.use.credential site = m.use.credential first) →
    m.use.deployment first ≠ m.use.deployment second →
    variation (m.use.deployment first) (m.use.deployment second) ≠ .stable →
    UseOfInvariantValueInDynamicallyChangingContext (m.selection binding (binding first) variation) := by
  intro O D C B m binding variation first second defect sameBinding used uniform distinct varies
  obtain ⟨value, firstUse, _, _⟩ := defect
  obtain ⟨other, secondUse⟩ := used
  apply EnvironmentValueUse.invariant_of_uses (first := first) (second := second) (value := value)
    ⟨rfl, firstUse⟩ ⟨other, sameBinding, secondUse⟩ _ distinct varies
  rintro site actual ⟨bound, observed⟩
  exact Option.some.inj (observed.2.2.1.symm.trans ((uniform site actual bound observed).trans firstUse.2.2.1))

namespace Examples

inductive Site where | first | second | third
  deriving DecidableEq

def source (thirdValue : Nat) : HardCodedCredential Site Site Nat where
  use := {
    inScope := fun _ => True
    reached := fun _ => True
    deployment := id
    credential := fun site => some (if site = .third then thirdValue else 5)
    kind := fun _ => .other
    purpose := fun _ => .inboundAuthentication
    uses := fun site value => value = (if site = .third then thirdValue else 5)
    potentiallyCritical := fun _ => True }
  embedded site value := site = .first ∧ value = 5
  canReplace site _ := site ≠ .first

def binding (shared : Bool) (site : Site) : Bool := if site = .first then true else shared

abbrev comparison (third : Nat) (shared : Bool) (mode : EnvironmentValueUse.Variation) :=
  (source third).selection (binding shared) true (fun _ _ => mode)

theorem embedded (third : Nat) : UseOfHardCodedCredentials (source third) .first :=
  ⟨5, ⟨trivial, trivial, rfl, rfl⟩, ⟨rfl, rfl⟩, fun replace => replace rfl⟩

theorem invariant :
    UseOfHardCodedCredentials (source 5) .first ∧
      UseOfInvariantValueInDynamicallyChangingContext (comparison 5 true .required) := by
  refine ⟨embedded _, embeddedBindingAcrossDeployments (binding := binding true) (first := .first) (second := .second)
    (embedded _) rfl ⟨5, trivial, trivial, rfl, rfl⟩ ?_ (by decide) (by decide)⟩
  intro site _ _ _
  cases site <;> rfl

theorem thirdValue :
    UseOfHardCodedCredentials (source 9) .first ∧
      ¬ UseOfInvariantValueInDynamicallyChangingContext (comparison 9 true .required) := by
  refine ⟨embedded _, EnvironmentValueUse.different_values_exclude_invariance _
    (a := .first) (x := 5) ⟨Site.first, rfl, rfl, trivial, trivial, rfl, rfl⟩
    (b := .third) (y := 9) ⟨Site.third, rfl, rfl, trivial, trivial, rfl, rfl⟩ (by decide)⟩

theorem otherBinding :
    UseOfHardCodedCredentials (source 5) .first ∧
      ¬ UseOfInvariantValueInDynamicallyChangingContext (comparison 5 false .permitted) := by
  refine ⟨embedded _, EnvironmentValueUse.one_environment_excludes (only := Site.first) ?_⟩
  rintro site _ ⟨bound, _⟩
  cases site <;> first | rfl | cases bound

theorem stablePolicy :
    UseOfHardCodedCredentials (source 5) .first ∧
      ¬ UseOfInvariantValueInDynamicallyChangingContext (comparison 5 true .stable) :=
  ⟨embedded _, EnvironmentValueUse.stable_use_excludes _ _⟩

end Examples
end CWE.HardCodedCredential
