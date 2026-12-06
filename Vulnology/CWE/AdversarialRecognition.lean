import Vulnology.CWE.ComparisonModel
import Vulnology.CWE.ProtectionMechanism

namespace CWE.AdversarialRecognition

/-- `truth` is the reviewed concept of an input that `perturbed` places within
the reviewed modification budget. `handled` means the product detects the input
or routes it away from the recognition-based decision. -/
structure Model (Input Concept : Type) where
  recognize : Input → Option Concept
  truth : Input → Concept
  perturbed : Input → Prop
  protects : Input → Prop
  handled : Input → Prop

variable {I C : Type}

abbrev _root_.CWE.InadequateAdversarialPerturbationHandling (m : Model I C) (x : I) : Prop :=
  m.protects x ∧ m.perturbed x ∧ (∃ c, m.recognize x = some c ∧ c ≠ m.truth x) ∧ ¬ m.handled x

def Model.comparison (m : Model I C) : Comparison I I C :=
  ⟨m.protects,fun _ => True,id,id,m.recognize,m.protects,fun x _ _ c => c = m.truth x⟩

def Model.protection (m : Model I C) : Protection I Unit Unit :=
  ⟨fun x _ => m.protects x ∧ m.perturbed x,fun _ _ => True,fun _ _ => True,
    fun _ x _ => m.handled x ∨ m.recognize x = some (m.truth x)⟩

theorem to_697 {m : Model I C} {x : I} (h : InadequateAdversarialPerturbationHandling m x) :
    IncorrectComparison m.comparison x := by
  obtain ⟨guard,_,⟨c,recognized,wrong⟩,_⟩ := h
  exact ⟨guard,c,⟨guard,trivial,recognized⟩,wrong⟩

theorem to_693 {m : Model I C} {x : I} (h : InadequateAdversarialPerturbationHandling m x) :
    ProtectionMechanismFailure m.protection x () := by
  obtain ⟨guard,perturbed,⟨c,recognized,wrong⟩,unhandled⟩ := h
  refine ⟨⟨guard,perturbed⟩,fun ⟨_,_,_,covered⟩ => ?_⟩
  rcases covered with handled | correct
  · exact unhandled handled
  · exact wrong (Option.some.inj (recognized.symm.trans correct))

/-- `recognized` is `none` when the mechanism gives no concept, `some true` for
the reviewed concept and `some false` for a different one. -/
structure Sample where
  protects : Bool
  perturbed : Bool
  recognized : Option Bool
  handled : Bool

def Sample.model (s : Sample) : Model Unit Nat where
  recognize _ := s.recognized.map fun correct => if correct then 0 else 1
  truth _ := 0
  perturbed _ := s.perturbed = true
  protects _ := s.protects = true
  handled _ := s.handled = true

abbrev Sample.finding (s : Sample) := InadequateAdversarialPerturbationHandling s.model ()

theorem Sample.finding_iff (s : Sample) : s.finding ↔
    s.protects = true ∧ s.perturbed = true ∧ s.recognized = some false ∧ s.handled = false := by
  obtain ⟨protects,perturbed,recognized,handled⟩ := s
  cases protects <;> cases perturbed <;> cases handled <;> rcases recognized with _ | _ | _ <;>
    simp [Sample.finding,InadequateAdversarialPerturbationHandling,Sample.model]

instance (s : Sample) : Decidable s.finding := decidable_of_iff _ s.finding_iff.symm

def escalated : Sample := ⟨true,true,some false,true⟩

def abstained : Sample := ⟨true,true,none,false⟩

theorem escalated_misrecognition : IncorrectComparison escalated.model.comparison () ∧ ¬ escalated.finding :=
  ⟨⟨rfl,1,⟨rfl,trivial,rfl⟩,show (1 : Nat) ≠ 0 by decide⟩,by decide⟩

theorem abstained_recognition : ProtectionMechanismFailure abstained.model.protection () () ∧ ¬ abstained.finding := by
  refine ⟨⟨⟨rfl,rfl⟩,fun ⟨_,_,_,covered⟩ => ?_⟩,by decide⟩
  rcases covered with handled | correct
  · exact Bool.noConfusion handled
  · exact Option.noConfusion correct

end CWE.AdversarialRecognition
