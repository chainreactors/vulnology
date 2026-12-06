import Vulnology.CWE.RandomScheme

namespace CWE

/-- An application has its own length requirement for the varying part of its
session identifiers. A measurement must be supplied in the unit of that
requirement, for the generator configured in this application. -/
structure SessionLengthConfig (Application Generator LengthUnit : Type) where
  schemes : RandomScheme Application Generator
  javaEnterprise : Application → Prop
  required : Application → Option (LengthUnit × Nat)
  measured : Application → Generator → LengthUnit → Option Nat

variable {App Gen U Value : Type}

def SessionLengthConfig.short (c : SessionLengthConfig App Gen U) (a : App) (g : Gen) : Prop :=
  ∃ unit minimum actual, c.required a = some (unit,minimum) ∧
    c.measured a g unit = some actual ∧ actual < minimum

def J2EEInsufficientSessionIDLength (c : SessionLengthConfig App Gen U) (a : App) : Prop :=
  c.javaEnterprise a ∧ c.schemes.Failure a (c.short a)

/-- The finite space must describe this generator. The capacity at the
observed length must also fall below the parent's own cardinality threshold. -/
theorem SessionLengthConfig.to_small_space {c : SessionLengthConfig App Gen U} {a : App}
    {r : SpaceRule Gen Value} (bad : J2EEInsufficientSessionIDLength c a)
    (capacity : U → Nat → Nat)
    (bounded : ∀ g u n, c.schemes.applied a g → c.measured a g u = some n →
      ∃ space ∈ r.enumerate g, space.values.length ≤ capacity u n)
    (policy : ∀ u m n, c.required a = some (u,m) → n < m → capacity u n < r.minimum) :
    SmallSpaceOfRandomValues c.schemes a r := by
  obtain ⟨_,g,applied,u,m,n,required,measured,short⟩ := bad
  obtain ⟨space,recorded,bound⟩ := bounded g u n applied measured
  exact ⟨g,applied,space,recorded,Nat.lt_of_le_of_lt bound (policy u m n required short)⟩

namespace SessionLength

/-- One varying octet has two hexadecimal digits. A node label is fixed
metadata for this comparison and contributes to neither reading. -/
inductive LengthUnit where | bytes | hexDigits
  deriving DecidableEq

def LengthUnit.read (u : LengthUnit) (bytes : Nat) : Nat := match u with
  | .bytes => bytes
  | .hexDigits => 2 * bytes

structure Observation where
  bytes : Nat
  unit : LengthUnit
  minimum : Nat

def Observation.config (e : Observation) : SessionLengthConfig Unit Unit LengthUnit :=
  ⟨.observed (),fun _ => True,fun _ => some (e.unit,e.minimum),fun _ _ u => some (u.read e.bytes)⟩

def Observation.finding (e : Observation) := J2EEInsufficientSessionIDLength e.config ()

theorem Observation.finding_iff (e : Observation) : e.finding ↔ e.unit.read e.bytes < e.minimum := by
  simp [Observation.finding, J2EEInsufficientSessionIDLength, Observation.config, SessionLengthConfig.short]
  constructor
  · rintro ⟨u,m,⟨hu,hm⟩,h⟩
    simpa [← hu, ← hm] using h
  · exact fun h => ⟨e.unit,e.minimum,⟨rfl,rfl⟩,h⟩

instance (e : Observation) : Decidable e.finding := decidable_of_iff _ e.finding_iff.symm

end SessionLength
end CWE
