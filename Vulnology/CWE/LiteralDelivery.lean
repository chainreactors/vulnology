import Vulnology.Theories.Material
import Vulnology.CWE.NeutralizationModel

namespace CWE.LiteralDelivery

/-- A frame records control structure separately from its ordered data operands.
The source adapter supplies both the submitted frame and the receiver's actual
interpretation. The intended frame comes from the independent review policy. -/
structure Frame where
  control : List String
  operands : List String
  deriving DecidableEq, Lean.FromJson

inductive Sink where
  | argv | sqlite | expression
  deriving DecidableEq, Lean.FromJson

structure Observation (kind : Sink) where
  input : String
  wire : Frame
  decoded : Frame
  intended : Frame
  deriving DecidableEq

abbrev Observation.preserves (o : Observation k) := o.decoded = o.intended

abbrev Observation.elements (o : Observation k) (special : String → Frame → Prop) :
    SpecialElementFlow String Frame Frame where
  flow := {
    inScope := (· = o.input)
    produced := fun i w => i = o.input ∧ w = o.wire
    interpret := fun w outcome => w = o.wire ∧ outcome = some o.decoded
    acceptable := fun i value => i = o.input ∧ value = o.intended }
  received := (· = o.input)
  externallyInfluenced := (· = o.input)
  constructed := (· = o.input)
  special := special
  intended := fun i outcome => i = o.input ∧ outcome = some o.intended

private theorem preserved_excludes_context {o : Observation k} (h : o.preserves) (special context) :
    ¬ InjectionInContext (o.elements special) context o.input := by
  intro injected
  obtain ⟨_, _, wire, outcome, _, _, interpreted, changed⟩ :=
    (injectionInContext_implies_downstreamInjection injected).1
  exact changed ⟨rfl, interpreted.2.trans (congrArg some h)⟩

abbrev Observation.command (o : Observation .argv) (special : String → Frame → Prop) : CommandFlow String Frame Frame where
  elements := o.elements special
  language _ := .operatingSystem
  interpretCommand lang w result := lang = .operatingSystem ∧ (o.elements special).flow.interpret w result

abbrev Observation.query (o : Observation .sqlite) (special : String → Frame → Prop) : QueryFlow String Frame Frame where
  elements := o.elements special
  language _ := .sql
  accessesDataStore := (o.elements special).flow.produced
  interpretQuery lang w result := lang = .sql ∧ (o.elements special).flow.interpret w result

abbrev Observation.code (o : Observation .expression) (special : String → Frame → Prop) : CodeFlow String Frame Frame where
  elements := o.elements special
  use _ := .generated
  reaches i w use := use = .generated ∧ (o.elements special).flow.produced i w

/-- Establish the observed sink on the selected wire as well as preservation.
The special-element interpretation is a parameter even for this one receipt. -/
theorem command_preserved {o : Observation .argv} (h : o.preserves) (special) :
    (o.command special).interpretCommand .operatingSystem o.wire (some o.decoded) ∧
      ¬ CommandInjection (o.command special) o.input ∧ ¬ OSCommandInjection (o.command special) o.input := by
  have safe : ¬ CommandInjection (o.command special) o.input := preserved_excludes_context h special _
  exact ⟨⟨rfl, rfl, rfl⟩, safe, fun wrong => safe wrong.1⟩

theorem command_changed_iff (o : Observation .argv) (special : String → Frame → Prop) :
    OSCommandInjection (o.command special) o.input ↔ special o.input o.wire ∧ o.decoded ≠ o.intended := by
  constructor
  · rintro ⟨⟨_, _, _, _, wire, result, ⟨⟨_, rfl⟩, marked, ⟨_, rfl⟩, changed⟩, _⟩, _⟩
    exact ⟨marked, fun same => changed ⟨rfl, congrArg some same⟩⟩
  · rintro ⟨marked, changed⟩
    exact ⟨⟨rfl, rfl, rfl, rfl, o.wire, some o.decoded,
      ⟨⟨rfl, rfl⟩, marked, ⟨rfl, rfl⟩, fun h => changed (Option.some.inj h.2)⟩,
      rfl, rfl, rfl⟩, rfl⟩

theorem query_preserved {o : Observation .sqlite} (h : o.preserves) (special) :
    (o.query special).accessesDataStore o.input o.wire ∧
      (o.query special).interpretQuery .sql o.wire (some o.decoded) ∧
      ¬ QueryInjection (o.query special) o.input ∧ ¬ SQLInjection (o.query special) o.input := by
  have safe : ¬ QueryInjection (o.query special) o.input := preserved_excludes_context h special _
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, safe, fun wrong => safe wrong.1⟩

theorem code_preserved {o : Observation .expression} (h : o.preserves) (special) :
    (o.code special).reaches o.input o.wire .generated ∧ ¬ CodeInjection (o.code special) o.input :=
  ⟨⟨rfl, rfl, rfl⟩, preserved_excludes_context h special _⟩

end CWE.LiteralDelivery
