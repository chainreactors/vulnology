import Vulnology.CWE.SourceCorrelation
import Vulnology.CWE.DataAuthenticity
import Vulnology.CWE.StagedAccessDecision

namespace CWE.SourceCorrelation

theorem to_345 (m : Model D R) (d : D) (bad : MissingSourceCorrelation m d) (a : DataAuthenticity D)
    (scope : a.verification.Applies d)
    (accepted : ∀ r, m.single d r → a.verification.site.check d = some true ∧ a.accepts d)
    (invalid : ¬ a.valid d) (property : a.verification.property d → a.valid d)
    (wouldReject : a.rejectedWithAdequateVerification d) : InsufficientVerificationOfDataAuthenticity a d := by
  obtain ⟨_,_,r,one⟩ := bad
  obtain ⟨passed,used⟩ := accepted r one
  exact ⟨scope,fun correct => invalid (property (Decision.accepted_implies_property correct passed)),used,invalid,wouldReject⟩

theorem valid_data (a : DataAuthenticity Unit) (valid : a.valid ()) :
    MissingSourceCorrelation uncorrelated.model () ∧ ¬ InsufficientVerificationOfDataAuthenticity a () :=
  ⟨by decide,DataAuthenticity.valid_receipt valid⟩

theorem restricted_source_factor {D R C F V T : Type} (m : Model D R) (d : D) (bad : MissingSourceCorrelation m d)
    (a : AccessDecision D C F V T) (t : T) (restricted : a.restrictedTarget d = some t) (inputOf : R → F)
    (controls : ∀ r, m.single d r → a.factor d (inputOf r) = some .entityIntegrity ∧ a.reliesOn d (inputOf r)) :
    RelianceOnSingleFactorInSecurityDecision a d t := by
  obtain ⟨_,_,r,one⟩ := bad
  obtain ⟨kind,relies⟩ := controls r one
  exact ⟨restricted,inputOf r,.entityIntegrity,kind,relies⟩

theorem public_decision {C F V T : Type} (a : AccessDecision Unit C F V T) (publicUse : a.restrictedTarget () = none) (t : T) :
    MissingSourceCorrelation uncorrelated.model () ∧ ¬ RelianceOnSingleFactorInSecurityDecision a () t := by
  refine ⟨by decide,?_⟩
  rintro ⟨restricted,_⟩
  simp [publicUse] at restricted

theorem overlapping_access (w : StagedAccessDecision.Workload) :
    MissingSourceCorrelation uncorrelated.model () ∧
    RelianceOnSingleFactorInSecurityDecision (StagedAccessDecision.review StagedAccessDecision.primaryOnly w) () () :=
  ⟨by decide,StagedAccessDecision.primary_exclusive w⟩

theorem access_only (w : StagedAccessDecision.Workload) :
    ¬ MissingSourceCorrelation corroborated.model () ∧
    RelianceOnSingleFactorInSecurityDecision (StagedAccessDecision.review StagedAccessDecision.primaryOnly w) () () :=
  ⟨by decide,StagedAccessDecision.primary_exclusive w⟩

end CWE.SourceCorrelation
