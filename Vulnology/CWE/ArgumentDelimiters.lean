import Vulnology.CWE.LiteralDelivery

namespace CWE.ArgumentDelimiter

open LiteralDelivery (Frame)

/-- The string produced for this command and the downstream interpretation share
one witness. The cause evidence must concern the delimiter on that very wire. -/
structure Model (Run : Type) where
  command : CommandFlow Run String Frame
  separateComponent : Run → Prop
  anotherControlSphere : Run → Prop
  delimiterCause : Run → String → Option Frame → Prop

end CWE.ArgumentDelimiter
namespace CWE

def ImproperNeutralizationOfArgumentDelimiters {Run : Type} (m : ArgumentDelimiter.Model Run) (r : Run) : Prop :=
  m.command.elements.flow.inScope r ∧ m.command.elements.constructed r ∧
  m.separateComponent r ∧ m.anotherControlSphere r ∧ ∃ wire outcome,
    SpecialElementChange m.command.elements r wire outcome ∧ m.delimiterCause r wire outcome ∧
    m.command.interpretCommand (m.command.language r) wire outcome

namespace ArgumentDelimiter
open LiteralDelivery (Frame)

theorem to_77 {Run : Type} {m : Model Run} {r : Run}
    (bad : ImproperNeutralizationOfArgumentDelimiters m r)
    (received : m.command.elements.received r) (external : m.command.elements.externallyInfluenced r) :
    CommandInjection m.command r := by
  obtain ⟨scope, constructed, _, _, wire, result, changed, _, parsed⟩ := bad
  exact ⟨scope, received, external, constructed, wire, result, changed, parsed⟩

theorem to_74 {Run : Type} {m : Model Run} {r : Run}
    (bad : ImproperNeutralizationOfArgumentDelimiters m r)
    (received : m.command.elements.received r) (external : m.command.elements.externallyInfluenced r) :
    DownstreamInjection m.command.elements r :=
  injectionInContext_implies_downstreamInjection (to_77 bad received external)

structure Observation where
  wire : String
  decoded : Option Frame
  intended : Frame
  groupingPreserved : Option Frame
  delimiterPresent : Bool
  forCommand : Bool
  separateComponent : Bool
  anotherControlSphere : Bool
  received : Bool
  externalInput : Bool

private def paletteLanguage := CommandLanguage.other "swatch instructions"

private def Observation.interpret (o : Observation) (wire : String) (actual : Option Frame) :=
  wire = o.wire ∧ actual = o.decoded

def Observation.model (o : Observation) : Model Unit where
  command := {
    elements := {
      flow := {
        inScope := fun _ => True
        produced := fun _ w => w = o.wire
        interpret := o.interpret
        acceptable := fun _ v => v = o.intended }
      received := fun _ => o.received
      externallyInfluenced := fun _ => o.externalInput
      constructed := fun _ => True
      special := fun _ _ => o.delimiterPresent
      intended := fun _ value => value = some o.intended }
    language := fun _ => paletteLanguage
    interpretCommand := fun lang wire actual => lang = paletteLanguage ∧ o.interpret wire actual ∧ o.forCommand }
  separateComponent := fun _ => o.separateComponent
  anotherControlSphere := fun _ => o.anotherControlSphere
  delimiterCause := fun _ wire actual => o.interpret wire actual ∧ o.groupingPreserved = some o.intended

abbrev Observation.finding (o : Observation) := ImproperNeutralizationOfArgumentDelimiters o.model ()

theorem Observation.decision (o : Observation) : o.finding ↔
    o.separateComponent ∧ o.anotherControlSphere ∧ o.forCommand ∧ o.delimiterPresent ∧
      o.groupingPreserved = some o.intended ∧ o.decoded ≠ some o.intended := by
  constructor
  · rintro ⟨_, _, component, sphere, wire, actual, ⟨_, marked, result, changed⟩, grouped, command⟩
    exact ⟨component, sphere, command.2.2, marked, grouped.2, result.2 ▸ changed⟩
  · rintro ⟨component, sphere, command, marked, grouped, changed⟩
    exact ⟨trivial, trivial, component, sphere, o.wire, o.decoded, ⟨rfl, marked, ⟨rfl, rfl⟩, changed⟩, ⟨⟨rfl, rfl⟩, grouped⟩, rfl, ⟨rfl, rfl⟩, command⟩

instance (o : Observation) : Decidable o.finding := decidable_of_iff _ o.decision.symm

def requested : Frame := ⟨["swatch"], ["sky blue", "matte"]⟩
def separated : Observation := ⟨"swatch sky blue matte", some ⟨["swatch"], ["sky", "blue", "matte"]⟩,
  requested, some requested, true, true, true, true, true, true⟩

theorem independentlyComposed : ({separated with externalInput := false}).finding ∧
    ¬ CommandInjection ({separated with externalInput := false}).model.command () ∧
    ¬ DownstreamInjection ({separated with externalInput := false}).model.command.elements () := by
  exact ⟨by decide, fun h => Bool.noConfusion h.2.2.1, fun h => Bool.noConfusion h.2.1⟩

end ArgumentDelimiter
end CWE
