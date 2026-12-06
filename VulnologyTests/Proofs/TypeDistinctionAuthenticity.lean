import Vulnology.CWE.TypeDistinctionAuthenticity

namespace VulnologyTests.Proofs.TypeDistinctionAuthenticity

theorem case_351_origin_bound_admission : (
open CWE in ∀ {K E R : Type} (o : DistinctionObservation K E) (kinds : List K) (insecure : E → Prop)
    (m : DataAuthenticity R) (r : R) (_required : m.verification.Applies r)
    (_unchecked : o.assumed ≠ some o.actual → m.verification.site.check r = none)
    (_receipt : insecure o.effect → m.accepts r ∧ ¬ m.valid r)
    (_control : ¬ insecure o.correctedEffect → m.rejectedWithAdequateVerification r)
    (_bad : InsufficientTypeDistinction o kinds insecure), InsufficientVerificationOfDataAuthenticity m r
) :=
@CWE.ElementType.origin_admission

theorem case_351_authentic_but_mistyped : (
open CWE in ∃ (o : DistinctionObservation Bool Bool) (m : DataAuthenticity Unit),
      InsufficientTypeDistinction o [false,true] (· = true) ∧ ¬ InsufficientVerificationOfDataAuthenticity m ()
) :=
@CWE.ElementType.authentic_element

end VulnologyTests.Proofs.TypeDistinctionAuthenticity
