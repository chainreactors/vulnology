import Vulnology.CWE.HttpMethodAssurance

namespace VulnologyTests.Proofs.HttpMethodAssurance

theorem case_650_independent_classification : (
open CWE CWE.HTTPMethod in ∀ {R : Type} {m : Protection R}, (∀ r, m.inScope r → ¬ m.certifiesReadOnly r "GET" .verb) → ¬ TrustingHTTPPermissionMethods m
) :=
@CWE.HTTPMethod.independent

theorem case_650_changed_and_used : (
open CWE CWE.HTTPMethod in ∀ {R A : Type} {m : Protection R} (d : Dispatch R A) {r a} (conforms : R → Role → Prop), TrustingHTTPPermissionMethods m → m.inScope r → d.observedEffect r = some .changes → d.produced r a → d.becauseOfMethod r a → ¬ d.correct r a → InterpretationConflict (d.interaction m conforms) r
) :=
@CWE.HTTPMethod.to_436

end VulnologyTests.Proofs.HttpMethodAssurance
