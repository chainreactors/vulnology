import Vulnology.CWE.SourceCorrelationRelations

namespace VulnologyTests.Proofs.SourceCorrelationRelations

theorem source_correlation_1293_to_345 : (
open CWE CWE.SourceCorrelation in ∀ {D R : Type} (m : Model D R) (d : D), MissingSourceCorrelation m d → ∀ a : DataAuthenticity D, a.verification.Applies d → (∀ r, m.single d r → a.verification.site.check d = some true ∧ a.accepts d) → ¬ a.valid d → (a.verification.property d → a.valid d) → a.rejectedWithAdequateVerification d → InsufficientVerificationOfDataAuthenticity a d
) :=
@CWE.SourceCorrelation.to_345

theorem source_correlation_valid_receipt : (
open CWE CWE.SourceCorrelation in ∀ a : DataAuthenticity Unit, a.valid () → MissingSourceCorrelation uncorrelated.model () ∧ ¬ InsufficientVerificationOfDataAuthenticity a ()
) :=
CWE.SourceCorrelation.valid_data

theorem source_correlation_restricted_source_factor : (
open CWE CWE.SourceCorrelation in ∀ {D R C F V T : Type} (m : Model D R) (d : D), MissingSourceCorrelation m d → ∀ (a : AccessDecision D C F V T) (t : T), a.restrictedTarget d = some t → ∀ inputOf : R → F, (∀ r, m.single d r → a.factor d (inputOf r) = some .entityIntegrity ∧ a.reliesOn d (inputOf r)) → RelianceOnSingleFactorInSecurityDecision a d t
) :=
@CWE.SourceCorrelation.restricted_source_factor

theorem source_correlation_public_decision : (
open CWE CWE.SourceCorrelation in ∀ {C F V T : Type} (a : AccessDecision Unit C F V T), a.restrictedTarget () = none → ∀ t, MissingSourceCorrelation uncorrelated.model () ∧ ¬ RelianceOnSingleFactorInSecurityDecision a () t
) :=
@CWE.SourceCorrelation.public_decision

theorem source_correlation_overlap : (
open CWE CWE.SourceCorrelation in ∀ w : StagedAccessDecision.Workload, MissingSourceCorrelation uncorrelated.model () ∧ RelianceOnSingleFactorInSecurityDecision (StagedAccessDecision.review StagedAccessDecision.primaryOnly w) () ()
) :=
CWE.SourceCorrelation.overlapping_access

theorem source_correlation_peer_only : (
open CWE CWE.SourceCorrelation in ∀ w : StagedAccessDecision.Workload, ¬ MissingSourceCorrelation corroborated.model () ∧ RelianceOnSingleFactorInSecurityDecision (StagedAccessDecision.review StagedAccessDecision.primaryOnly w) () ()
) :=
CWE.SourceCorrelation.access_only

end VulnologyTests.Proofs.SourceCorrelationRelations
