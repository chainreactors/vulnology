import Vulnology.CWE.NeutralizationModel

namespace CWE.PromptConstruction

abbrev language : CommandLanguage := .other "LLM prompt"

/-- `directiveAuthority` holds when the constructed prompt places part of this
input where the model interface reads developer directives. -/
structure Model (I W M : Type) where
  command : CommandFlow I W M
  directiveAuthority : I → W → Prop

variable {I W M : Type}

def Model.context (m : Model I W M) (i : I) (w : W) (o : Option M) : Prop :=
  m.command.interpretCommand (m.command.language i) w o ∧ m.directiveAuthority i w

abbrev _root_.CWE.ImproperLLMPromptNeutralization (m : Model I W M) (i : I) : Prop :=
  InjectionInContext m.command.elements m.context i ∧ m.command.language i = language

theorem to_77 {m : Model I W M} {i : I} (h : ImproperLLMPromptNeutralization m i) : CommandInjection m.command i := by
  obtain ⟨⟨a,b,c,d,w,o,change,read,_⟩,_⟩ := h
  exact ⟨a,b,c,d,w,o,change,read⟩

structure Sample where
  external : Bool
  instruction : Bool
  followed : Bool
  authority : Bool
  llm : Bool

def Sample.model (s : Sample) : Model Unit Unit Bool where
  command := {
    elements := {
      flow := ⟨fun _ => True,fun _ _ => True,fun _ o => o = some s.followed,fun _ m => m = false⟩
      received _ := True
      externallyInfluenced _ := s.external = true
      constructed _ := True
      special _ _ := s.instruction = true
      intended _ o := o = some false }
    language _ := if s.llm then language else .operatingSystem
    interpretCommand _ _ _ := True }
  directiveAuthority _ _ := s.authority = true

abbrev Sample.finding (s : Sample) := ImproperLLMPromptNeutralization s.model ()

theorem Sample.finding_iff (s : Sample) : s.finding ↔ s.external = true ∧ s.instruction = true ∧
    s.followed = true ∧ s.authority = true ∧ s.llm = true := by
  obtain ⟨external,instruction,followed,authority,llm⟩ := s
  cases external <;> cases instruction <;> cases followed <;> cases authority <;> cases llm <;>
    simp [Sample.finding,ImproperLLMPromptNeutralization,InjectionInContext,SpecialElementChange,
      Model.context,Sample.model]

instance (s : Sample) : Decidable s.finding := decidable_of_iff _ s.finding_iff.symm

def separated : Sample := ⟨true,true,true,false,true⟩

def shell : Sample := ⟨true,true,true,true,false⟩

private theorem followed (s : Sample) (h : s.external = true) (i : s.instruction = true) (f : s.followed = true) :
    CommandInjection s.model.command () :=
  ⟨trivial,trivial,h,trivial,(),some true,⟨trivial,i,by simp [Sample.model,f],
    fun same => Bool.noConfusion (Option.some.inj same)⟩,trivial⟩

theorem role_separated : CommandInjection separated.model.command () ∧ ¬ separated.finding :=
  ⟨followed separated rfl rfl rfl,by decide⟩

theorem other_language : CommandInjection shell.model.command () ∧ ¬ shell.finding :=
  ⟨followed shell rfl rfl rfl,by decide⟩

end CWE.PromptConstruction
