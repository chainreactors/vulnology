import Vulnology.Theories.Material
import Vulnology.CWE.EncryptionStrength
import Vulnology.Theories.NaturalThreshold

namespace CWE.SealedLabel

inductive Medium where | storage | transfer
  deriving DecidableEq, Lean.FromJson

/-- One complete interpretation of the encrypted label in the observed occurrence. -/
structure Deployment where
  medium : Option Medium
  sensitive : Bool
  sound : Bool
  minimum : Nat
  strength : Nat

def Deployment.model (d : Deployment) : EncryptionStrength Unit Unit Unit Unit Nat :=
  ⟨⟨fun _ => True, fun _ _ => True, fun _ _ => True, fun _ => d.sensitive = true⟩,
    fun _ _ _ _ => True, fun _ _ => d.medium = some .storage, fun _ _ => d.medium = some .transfer,
    fun _ => d.sound = true, fun _ _ l => l = d.minimum, fun _ _ _ l => l ≤ d.strength⟩

theorem Deployment.weak (d : Deployment) : InadequateEncryptionStrength d.model () ↔
    d.medium.isSome = true ∧ d.sensitive = true ∧ d.sound = true ∧ d.strength < d.minimum := by
  cases h : d.medium with
  | none => simp [InadequateEncryptionStrength, EncryptionStrength.Duty, InformationContent.SensitiveAt, model, h]
  | some m =>
    cases m <;> simp [InadequateEncryptionStrength, EncryptionStrength.Duty, InformationContent.SensitiveAt, model, h] <;>
      constructor
    all_goals first
      | rintro ⟨_,⟨sensitive,sound,rfl⟩,weak⟩; exact ⟨sensitive,sound,weak⟩
      | rintro ⟨sensitive,sound,weak⟩; exact ⟨d.minimum,⟨sensitive,sound,rfl⟩,weak⟩

export NaturalThreshold (Bound)
namespace Bound
export NaturalThreshold.Bound (below enough permits shortfall)
end Bound

structure Assessment where
  medium : Medium
  minimum : Nat
  bound : Bound minimum

/-- An early exclusion constrains just its observed fact. Every other field may
vary across compatible deployments. An assessment requires a decisive interval. -/
inductive Evidence where | calculated | ordinary | unsound | assessed (data : Assessment)

def Evidence.compatible : Evidence → Deployment → Prop
  | .calculated, d => d.medium = none
  | .ordinary, d => d.sensitive = false
  | .unsound, d => d.sound = false
  | .assessed a, d => d.medium = some a.medium ∧ d.sensitive = true ∧ d.sound = true ∧
      d.minimum = a.minimum ∧ a.bound.permits d.strength

def Evidence.test : Evidence → Bool | .assessed a => a.bound.shortfall | _ => false

def Evidence.violation (e : Evidence) := ∀ d, e.compatible d → InadequateEncryptionStrength d.model ()

theorem Evidence.agrees (e : Evidence) (d : Deployment) (consistent : e.compatible d) :
    e.test = true ↔ InadequateEncryptionStrength d.model () := by
  rw [Deployment.weak]
  cases e with
  | calculated => simp [test, show d.medium = none from consistent]
  | ordinary => simp [test, show d.sensitive = false from consistent]
  | unsound => simp [test, show d.sound = false from consistent]
  | assessed a =>
    obtain ⟨medium, sensitive, sound, floor, bound⟩ := consistent
    simp only [test, medium, Option.isSome_some, sensitive, sound, floor, true_and]
    exact a.bound.agrees bound

theorem Evidence.correct (e : Evidence) : e.test = true ↔ e.violation := by
  constructor
  · exact fun yes d h => (agrees e d h).mp yes
  · intro all
    have possible : ∃ d, e.compatible d := by
      cases e with
      | calculated | ordinary | unsound => exact ⟨⟨none,false,false,0,0⟩,rfl⟩
      | assessed a =>
        obtain ⟨m,n,b⟩ := a
        cases b with
        | below v _ | enough v _ => exact ⟨⟨some m,true,true,n,v⟩,rfl,rfl,rfl,rfl,Nat.le_refl _⟩
    obtain ⟨d,h⟩ := possible
    exact (agrees e d h).mpr (all d h)

end CWE.SealedLabel
