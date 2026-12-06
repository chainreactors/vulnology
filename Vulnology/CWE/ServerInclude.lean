import Vulnology.CWE.NeutralizationModel

namespace CWE.ServerInclude

/-- `served` pages are parsed for server-side include directives when the web
server delivers them. `directive` marks that this input supplies a directive
that this processor evaluates in the same page. -/
structure Model (I W M : Type) where
  code : CodeFlow I W M
  webPage : W → Prop
  served : W → Prop
  directive : I → W → Prop

variable {I W M : Type}

def Model.context (m : Model I W M) (i : I) (w : W) (_ : Option M) : Prop :=
  m.code.reaches i w (m.code.use i) ∧ m.webPage w ∧ m.served w ∧ m.directive i w

abbrev _root_.CWE.ImproperServerSideIncludeNeutralization (m : Model I W M) (i : I) : Prop :=
  InjectionInContext m.code.elements m.context i ∧ m.code.use i = .savedExecutable

theorem to_96 {m : Model I W M} {i : I} (h : ImproperServerSideIncludeNeutralization m i) :
    SavedCodeInjection m.code i := by
  obtain ⟨⟨a,b,c,d,w,o,change,reach,_⟩,use⟩ := h
  exact ⟨⟨a,b,c,d,w,o,change,reach⟩,use⟩

structure Sample where
  external : Bool
  directive : Bool
  saved : Bool
  webPage : Bool
  served : Bool

def Sample.model (s : Sample) : Model Unit Unit Bool where
  code := {
    elements := {
      flow := ⟨fun _ => True,fun _ _ => True,fun _ o => o = some s.directive,fun _ m => m = false⟩
      received _ := True
      externallyInfluenced _ := s.external = true
      constructed _ := True
      special _ _ := s.directive = true
      intended _ o := o = some false }
    use _ := if s.saved then .savedExecutable else .generated
    reaches _ _ _ := True }
  webPage _ := s.webPage = true
  served _ := s.served = true
  directive _ _ := s.directive = true

abbrev Sample.finding (s : Sample) := ImproperServerSideIncludeNeutralization s.model ()

theorem Sample.finding_iff (s : Sample) : s.finding ↔ s.external = true ∧ s.directive = true ∧
    s.saved = true ∧ s.webPage = true ∧ s.served = true := by
  obtain ⟨external,directive,saved,page,served⟩ := s
  cases external <;> cases directive <;> cases saved <;> cases page <;> cases served <;>
    simp [Sample.finding,ImproperServerSideIncludeNeutralization,InjectionInContext,SpecialElementChange,
      Model.context,Sample.model]

instance (s : Sample) : Decidable s.finding := decidable_of_iff _ s.finding_iff.symm

def unparsed : Sample := ⟨true,true,true,true,false⟩

theorem unparsed_page : SavedCodeInjection unparsed.model.code () ∧ ¬ unparsed.finding :=
  ⟨⟨⟨trivial,trivial,rfl,trivial,(),some true,⟨trivial,rfl,rfl,fun same => Bool.noConfusion (Option.some.inj same)⟩,trivial⟩,rfl⟩,by decide⟩

end CWE.ServerInclude
