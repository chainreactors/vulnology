import Vulnology.CWE.ControlElementFilter

namespace VulnologyTests.Proofs.ControlElementFilter

theorem case_75_separated : (
open CWE in ∀ {I W M E : Type} {m : ControlElementFilter I W M E} {i : I}, (∀ e w, m.contributes i e → m.dataOnly i e → m.elements.flow.produced i w →
    ¬ m.canControl i e w) → ¬ FailureToSanitizeIntoDataPlane m i
) :=
@CWE.ControlElementFilter.separated

theorem case_75_to_74 : (
open CWE in ∀ {I W M E : Type} {m : ControlElementFilter I W M E} {i : I}, FailureToSanitizeIntoDataPlane m i →
    (∀ e, m.contributes i e → m.elements.externallyInfluenced i) → m.elements.constructed i →
    (∀ e w, m.canControl i e w → m.elements.special i w) →
    (∀ e w, m.dataOnly i e → m.elements.flow.produced i w → m.canControl i e w →
      ∃ outcome, m.elements.flow.interpret w outcome ∧ ¬ m.elements.intended i outcome) →
    DownstreamInjection m.elements i
) :=
@CWE.ControlElementFilter.to_downstream

theorem case_75_before_construction : (
open CWE in ∃ f : ControlElementFilter Unit Unit Unit Unit,
    FailureToSanitizeIntoDataPlane f () ∧ ¬ DownstreamInjection f.elements ()
) :=
CWE.ControlElementFilter.before_construction

end VulnologyTests.Proofs.ControlElementFilter
