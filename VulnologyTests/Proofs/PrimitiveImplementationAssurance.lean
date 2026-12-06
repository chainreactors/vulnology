import Vulnology.CWE.PrimitiveImplementationAssurance

namespace VulnologyTests.Proofs.PrimitiveImplementationAssurance

theorem case_1240_maintained_selected_implementation : (
open CWE CWE.PrimitiveImplementation in ∀ {P A I S Actor : Type} {u : Use P A I S} {fs : List (Finding P A I S)} {subject : PrimitiveImplementation P A I}, u.selected = some subject → UseOfCryptographicPrimitiveWithRiskyImplementation u fs → ∀ (m : ComponentMaintenance I Actor) (a : Actor), m.authorized subject.implementation a → m.activeSupport subject.implementation a → (∃ f ∈ fs, f.subject = subject ∧ f.standard ∈ u.applicable) ∧ ¬ UseOfUnmaintainedThirdPartyComponent m subject.implementation
) :=
@CWE.PrimitiveImplementation.maintained_implementation

end VulnologyTests.Proofs.PrimitiveImplementationAssurance
