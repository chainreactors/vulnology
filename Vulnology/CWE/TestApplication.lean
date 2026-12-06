import Vulnology.CWE.InformationExposure

namespace CWE.TestApplication

/-- Each test application contains its own data and operations. Reachability
is scoped to a deployment occurrence and visitor. -/
structure Model (Run App Data Operation Actor : Type) where
  content : InformationContent Run App (Sum Data Operation)
  testUse : Run → App → Prop
  accessible : Run → App → Actor → Prop

end CWE.TestApplication

namespace CWE

def InclusionOfSensitiveInformationInTestCode (m : TestApplication.Model R A D F V) (r : R) (a : A) (v : V) : Prop :=
  m.testUse r a ∧ m.accessible r a v ∧ ∃ member, m.content.SensitiveAt r a member

namespace TestApplication

structure Observation where
  testUse : Bool
  accessible : Bool
  dataSensitive : Bool
  operationSensitive : Bool

def Observation.model (e : Observation) : Model Unit Unit Unit Unit Unit where
  content := ⟨fun _ => True, fun _ _ => True, fun _ _ => True,
    fun member => match member with | .inl _ => e.dataSensitive = true | .inr _ => e.operationSensitive = true⟩
  testUse _ _ := e.testUse = true
  accessible _ _ _ := e.accessible = true

def Observation.meaning (e : Observation) := InclusionOfSensitiveInformationInTestCode e.model () () ()

theorem Observation.meaning_iff (e : Observation) : e.meaning ↔
    e.testUse = true ∧ e.accessible = true ∧ (e.dataSensitive = true ∨ e.operationSensitive = true) := by
  constructor
  · rintro ⟨test, access, member, _, _, _, classified⟩
    cases member with
    | inl d => exact ⟨test, access, Or.inl classified⟩
    | inr f => exact ⟨test, access, Or.inr classified⟩
  · rintro ⟨test, access, data | operation⟩
    · exact ⟨test,access,.inl (),trivial,trivial,trivial,data⟩
    · exact ⟨test,access,.inr (),trivial,trivial,trivial,operation⟩

instance (e : Observation) : Decidable e.meaning := decidable_of_iff _ e.meaning_iff.symm

theorem independent_inputs :
    (Observation.mk true true true false).meaning ∧ (Observation.mk true true false true).meaning ∧
    ¬ (Observation.mk true false true true).meaning ∧ ¬ (Observation.mk false true true true).meaning ∧
    ¬ (Observation.mk true true false false).meaning := by decide

end TestApplication
end CWE
