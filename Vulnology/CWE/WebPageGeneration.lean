import Vulnology.CWE.SpecialElementModel

namespace CWE

/-- A wire identifies one generated page instance (including a client-side
update). Contribution follows the input's provenance through that generation.
The principal who chose the input can differ from the HTTP requester. -/
structure WebPageGeneration (Input Page Meaning User : Type) where
  elements : SpecialElementFlow Input Page Meaning
  contributes : User → Input → Page → Prop
  servedTo : Page → User → Prop
  /-- This input can supply browser-active content under this reader's page
  interpretation. This is a capability, independent of actual execution. -/
  browserControl : Input → Page → User → Meaning → Prop

variable {I W M U : Type}

def WebPageGeneration.context (g : WebPageGeneration I W M U) (i : I) (w : W) (o : Option M) : Prop :=
  ∃ author reader meaning, author ≠ reader ∧ g.contributes author i w ∧ g.servedTo w reader ∧
    o = some meaning ∧ g.browserControl i w reader meaning

abbrev ImproperNeutralizationDuringWebPageGeneration (g : WebPageGeneration I W M U) (i : I) : Prop :=
  InjectionInContext g.elements g.context i

theorem WebPageGeneration.to_downstream {g : WebPageGeneration I W M U} {i : I}
    (h : ImproperNeutralizationDuringWebPageGeneration g i) : DownstreamInjection g.elements i :=
  injectionInContext_implies_downstreamInjection h

theorem WebPageGeneration.literal_result {g : WebPageGeneration I W M U} {i : I}
    (preserved : ∀ w o, g.elements.flow.produced i w → g.elements.flow.interpret w o →
      g.elements.intended i o) : ¬ ImproperNeutralizationDuringWebPageGeneration g i := by
  rintro ⟨_, _, _, _, w, o, ⟨made, _, interpreted, changed⟩, _⟩
  exact changed (preserved w o made interpreted)

end CWE
