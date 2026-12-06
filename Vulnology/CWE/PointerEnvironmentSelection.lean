import Vulnology.CWE.ObservedEnvironmentValues
import Vulnology.CWE.PointerAssignmentModel

namespace CWE.PointerLiteralAssignment

def assigned (m : PointerLiteralAssignment O P A) (nonliteral : O → P → A → Prop) (pointer : P)
    (site : O) (address : A) : Prop :=
  m.inScope site ∧ (m.assignsLiteral site pointer address ∨ nonliteral site pointer address)

abbrev selection (m : PointerLiteralAssignment O P A) (nonliteral : O → P → A → Prop) (pointer : P)
    (environment : O → E) (variation : E → E → EnvironmentValueUse.Variation) :=
  EnvironmentValueUse.ofUses environment (m.assigned nonliteral pointer) variation

theorem literalAssignmentAcrossEnvironments :
    ∀ {O P A E : Type} {m : PointerLiteralAssignment O P A} {nonliteral : O → P → A → Prop}
      {pointer : P} {environment : O → E} {variation : E → E → EnvironmentValueUse.Variation} {first second : O},
    FixedNonNullPointerAssignment m first →
    (∀ p a, m.assignsLiteral first p a → ¬ m.isNull a → p = pointer) →
    (∀ a, m.assignsLiteral first pointer a → ¬ m.isNull a →
      ∀ site actual, m.assigned nonliteral pointer site actual → actual = a) →
    (∃ a, m.assigned nonliteral pointer second a) →
    environment first ≠ environment second →
    variation (environment first) (environment second) ≠ .stable →
    UseOfInvariantValueInDynamicallyChangingContext (m.selection nonliteral pointer environment variation) := by
  intro O P A E m nonliteral pointer environment variation first second defect samePointer uniform used distinct varies
  obtain ⟨scope, p, address, literal, nonnull⟩ := defect
  obtain rfl := samePointer p address literal nonnull
  exact EnvironmentValueUse.invariant_of_uses ⟨scope, Or.inl literal⟩ used (uniform address literal nonnull) distinct varies

namespace Examples

def source : PointerLiteralAssignment Bool Unit Nat where
  inScope _ := True
  assignsLiteral site _ address := site = false ∧ address = 1
  isNull address := address = 0

def resolved (record : Option Nat) (site : Bool) (_ : Unit) (address : Nat) : Prop :=
  site = true ∧ record = some address

abbrev comparison (record : Option Nat) (mode : EnvironmentValueUse.Variation) :=
  source.selection (resolved record) () id (fun _ _ => mode)

theorem firstLiteral : FixedNonNullPointerAssignment source false :=
  ⟨trivial, (), 1, ⟨rfl, rfl⟩, (by decide : (1 : Nat) ≠ 0)⟩

theorem invariant :
    FixedNonNullPointerAssignment source false ∧
      UseOfInvariantValueInDynamicallyChangingContext (comparison (some 1) .permitted) := by
  refine ⟨firstLiteral, literalAssignmentAcrossEnvironments (second := true) firstLiteral
    (fun _ _ _ _ => rfl) ?_ ⟨1, trivial, Or.inr ⟨rfl, rfl⟩⟩ (by decide) (by decide)⟩
  rintro _ ⟨_, rfl⟩ _ _ actual ⟨_, literal | dynamic⟩
  · exact literal.2
  · exact (Option.some.inj dynamic.2).symm

theorem resolvedDifferently :
    FixedNonNullPointerAssignment source false ∧
      ¬ UseOfInvariantValueInDynamicallyChangingContext (comparison (some 2) .permitted) := by
  refine ⟨firstLiteral, EnvironmentValueUse.different_values_exclude_invariance _
    (a := false) (x := 1) ⟨false, rfl, trivial, Or.inl ⟨rfl, rfl⟩⟩
    (b := true) (y := 2) ⟨true, rfl, trivial, Or.inr ⟨rfl, rfl⟩⟩ (by decide)⟩

theorem onlyOneAssignment :
    FixedNonNullPointerAssignment source false ∧
      ¬ UseOfInvariantValueInDynamicallyChangingContext (comparison none .required) := by
  refine ⟨firstLiteral, EnvironmentValueUse.one_environment_excludes (only := false) ?_⟩
  rintro site actual ⟨_, literal | dynamic⟩
  · exact literal.1
  · cases dynamic.2

theorem stablePolicy :
    FixedNonNullPointerAssignment source false ∧
      ¬ UseOfInvariantValueInDynamicallyChangingContext (comparison (some 1) .stable) :=
  ⟨firstLiteral, EnvironmentValueUse.stable_use_excludes _ _⟩

end Examples
end CWE.PointerLiteralAssignment
