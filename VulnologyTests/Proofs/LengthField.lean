import Vulnology.CWE.LengthField

namespace VulnologyTests.Proofs.LengthField

theorem case_130_intended_handling : (
open CWE in ∀ {I W V : Type} {m : HandlingObservation I W V ParsedLength} {i : I}, (∀ w v, m.flow.produced i w → m.flow.interpret w v → m.intended i v) → ¬ ImproperLengthParameterHandling m i
) :=
by intro I W V m i respected; unfold CWE.ImproperLengthParameterHandling; exact CWE.correctHandling_excludes_handlingObservationFailure respected

theorem case_130_missing_field : (
open CWE in ∀ {I F V : Type} {decode : I → Option F} (measure : F → ParsedLength) (handle : F → Option V) (intended : I → Option V → Prop) {i}, decode i = none → ¬ ImproperLengthParameterHandling (ParsedLength.parsing decode measure handle intended) i
) :=
by intro I F V decode measure handle intended i absent h; obtain ⟨f, parsed, _⟩ := CWE.ParsedLength.parsing_iff.mp h; rw [absent] at parsed; cases parsed

end VulnologyTests.Proofs.LengthField
