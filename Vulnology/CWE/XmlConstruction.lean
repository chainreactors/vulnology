import Vulnology.Theories.Material
import Vulnology.CWE.SpecialElementModel

namespace CWE.XMLConstruction

inductive Facet where | syntax | content | commands
  deriving DecidableEq, Lean.FromJson

/-- The actual end system uses XML for this same output. Each control relation
attributes a change to the input's influence over the specified aspect. -/
structure Model (Input Wire Meaning : Type) where
  elements : SpecialElementFlow Input Wire Meaning
  xmlReader : Wire → Option Meaning → Prop
  control : Input → Wire → Option Meaning → Facet → Prop

variable {I W M : Type}

def Model.context (m : Model I W M) (i : I) (w : W) (o : Option M) : Prop :=
  m.xmlReader w o ∧ ∃ facet, m.control i w o facet

end CWE.XMLConstruction

namespace CWE

variable {I W M : Type}

abbrev XMLInjection (m : XMLConstruction.Model I W M) (i : I) : Prop :=
  InjectionInContext m.elements m.context i

namespace XMLConstruction

theorem to_74 {m : Model I W M} {i} (h : XMLInjection m i) : DownstreamInjection m.elements i :=
  injectionInContext_implies_downstreamInjection h

theorem preserved {m : Model I W M} {i}
    (literal : ∀ w o, m.elements.flow.produced i w → m.elements.flow.interpret w o →
      m.xmlReader w o → m.elements.intended i o) : ¬ XMLInjection m i := by
  rintro ⟨_, _, _, _, w, o, ⟨made, _, parsed, changed⟩, xml, _⟩
  exact changed (literal w o made parsed xml)

/-- A finite semantic projection for a reviewed record. The field data may
legitimately vary while the element/attribute structure stays fixed. -/
structure Projection where
  shape : List String
  values : List String
  commands : List String
  deriving DecidableEq

def Projection.changed (before after : Projection) : Facet → Bool
  | .syntax => before.shape != after.shape
  | .content => before.values != after.values
  | .commands => before.commands != after.commands

structure Assessment where
  external : Bool
  special : Bool
  consumedAsXML : Bool
  intended : Projection
  actual : Projection
  controlled : List Facet

def Assessment.model (e : Assessment) : Model Unit Unit Projection where
  elements := {
    flow := ⟨fun _ => True, fun _ _ => True, fun _ o => o = some e.actual, fun _ v => v = e.intended⟩
    received := fun _ => True
    externallyInfluenced := fun _ => e.external = true
    constructed := fun _ => True
    special := fun _ _ => e.special = true
    intended := fun _ o => o = some e.intended }
  xmlReader _ _ := e.consumedAsXML = true
  control _ _ _ f := f ∈ e.controlled ∧ e.intended.changed e.actual f = true

theorem Assessment.violation_iff (e : Assessment) : XMLInjection e.model () ↔
    e.external = true ∧ e.special = true ∧ e.consumedAsXML = true ∧
      ∃ f ∈ e.controlled, e.intended.changed e.actual f = true := by
  constructor
  · rintro ⟨_, _, external, _, _, _, ⟨_, special, _, _⟩, xml, f, member, different⟩
    exact ⟨external, special, xml, f, member, different⟩
  · rintro ⟨external, special, xml, f, member, different⟩
    refine ⟨trivial, trivial, external, trivial, (), some e.actual,
      ⟨trivial, special, rfl, ?_⟩, xml, f, member, different⟩
    intro same
    have equal : e.actual = e.intended := Option.some.inj same
    cases f <;> simp [Projection.changed, equal] at different

instance (e : Assessment) : Decidable (XMLInjection e.model ()) := decidable_of_iff _ e.violation_iff.symm

/-- A changed literal under another grammar can meet the generic parent. -/
theorem different_grammar :
    let e : Assessment := ⟨true, true, false, ⟨[],["blue"],[]⟩, ⟨[],["green"],[]⟩, [.content]⟩
    DownstreamInjection e.model.elements () ∧ ¬ XMLInjection e.model () := by
  refine ⟨⟨⟨trivial, trivial, (), _, trivial, rfl, rfl, ?_⟩, rfl, trivial⟩, by decide⟩
  change ¬ some (Projection.mk [] ["green"] []) = some (Projection.mk [] ["blue"] [])
  decide

end XMLConstruction
end CWE
