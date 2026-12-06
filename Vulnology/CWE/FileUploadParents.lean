import Vulnology.CWE.FileUpload
import Vulnology.CWE.DataAuthenticity
import Vulnology.CWE.SphereTransfer

namespace CWE.FileUpload

/-- A name-directed action can establish the missing authenticity check only
when this accepted receipt is invalid and adequate checking would stop it. -/
theorem naming_to_345 {m : Naming C F N A} {c f x y} (auth : DataAuthenticity R) (receipt : R)
    (bad : RelianceOnFileNameOrExtension m c f x y)
    (applies : auth.verification.Applies receipt)
    (accepts : m.externallyUploaded c f → auth.accepts receipt)
    (noCheck : EffectiveChoice.Changes (m.reachable c f) (m.handling c f) x y →
      auth.verification.site.check receipt = none)
    (invalid : ¬ auth.valid receipt) (corrected : auth.rejectedWithAdequateVerification receipt) :
    InsufficientVerificationOfDataAuthenticity auth receipt := by
  refine ⟨applies,?_,accepts bad.1,invalid,corrected⟩
  change ¬ Decision.Correct _ (auth.verification.site.check receipt)
  rw [noCheck bad.2]
  exact Decision.absent_not_correct _

/-- Admission and automatic processing alone grant no control. The transfer
must cross the boundary and introduce an independently denied capability. -/
theorem intake_to_669 {m : Intake R G F K} {r f} (t : SphereTransfer G A F B) {actor : A} {action : B}
    (bad : UnrestrictedUploadOfFileWithDangerousType m r t.destination f)
    (across : t.across) (crossed : m.admits r t.destination f → t.crossed f)
    (prior : ¬ t.control.provided false t.destination actor f action)
    (control : m.dangerous t.destination (m.kind f) → m.automatic r t.destination f →
      t.control.provided true t.destination actor f action)
    (denied : t.control.intended true t.destination actor f action = some false) :
    IncorrectResourceTransferBetweenSpheres t :=
  ⟨across,t.destination,actor,f,action,crossed bad.1,prior,control bad.2.1 bad.2.2,denied⟩

end CWE.FileUpload
