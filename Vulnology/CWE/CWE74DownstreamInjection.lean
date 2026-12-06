import Vulnology.CWE.MessageFlowModel
import Vulnology.CWE.CWE138SpecialElements

/-! CWE-74, Class. Constructed downstream output uses externally influenced
input whose unneutralized special elements can alter parsing/interpretation. -/
namespace CWE

abbrev DownstreamInjection (s : SpecialElementFlow Input Wire Meaning) (input : Input) : Prop :=
  ImproperSpecialElementNeutralization s input ∧
    s.externallyInfluenced input ∧ s.constructed input

/-- A specialized sink must use the SAME output and interpretation witness.
Merely classifying an input as SQL/OS/eval does not establish that binding. -/
abbrev InjectionInContext (s : SpecialElementFlow Input Wire Meaning)
    (context : Input → Wire → Option Meaning → Prop) (input : Input) : Prop :=
  s.flow.inScope input ∧ s.received input ∧ s.externallyInfluenced input ∧
    s.constructed input ∧ ∃ wire outcome, SpecialElementChange s input wire outcome ∧
      context input wire outcome

theorem injectionInContext_implies_downstreamInjection
    {s : SpecialElementFlow Input Wire Meaning}
    {context : Input → Wire → Option Meaning → Prop} {input : Input}
    (h : InjectionInContext s context input) : DownstreamInjection s input := by
  rcases h.2.2.2.2 with ⟨wire, outcome, changed, _⟩
  exact ⟨⟨h.1, h.2.1, wire, outcome, changed⟩, h.2.2.1, h.2.2.2.1⟩

theorem downstreamInjection_with_safety_binding_implies_improperNeutralization
    {s : SpecialElementFlow Input Wire Meaning} {input : Input}
    (h : DownstreamInjection s input)
    (binding : ∀ outcome, s.flow.SafeResult input outcome → s.intended input outcome) :
    ImproperNeutralization s.flow input :=
  specialElements_with_safety_binding_imply_improperNeutralization h.1 binding

end CWE
