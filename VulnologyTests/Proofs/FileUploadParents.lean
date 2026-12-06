import Vulnology.CWE.FileUploadParents

namespace VulnologyTests.Proofs.FileUploadParents

theorem case_646_to_345 : (
open CWE CWE.FileUpload in ∀ {C F N A R : Type} {m : Naming C F N A} {c : C} {f : F} {x y : N} (auth : DataAuthenticity R) (receipt : R), RelianceOnFileNameOrExtension m c f x y → auth.verification.Applies receipt → (m.externallyUploaded c f → auth.accepts receipt) → (EffectiveChoice.Changes (m.reachable c f) (m.handling c f) x y → auth.verification.site.check receipt = none) → ¬ auth.valid receipt → auth.rejectedWithAdequateVerification receipt → InsufficientVerificationOfDataAuthenticity auth receipt
) :=
@CWE.FileUpload.naming_to_345

theorem case_434_to_669 : (
open CWE CWE.FileUpload in ∀ {R G F K A B : Type} {m : Intake R G F K} {r : R} {f : F} (t : SphereTransfer G A F B) {actor : A} {action : B}, UnrestrictedUploadOfFileWithDangerousType m r t.destination f → t.across → (m.admits r t.destination f → t.crossed f) → ¬ t.control.provided false t.destination actor f action → (m.dangerous t.destination (m.kind f) → m.automatic r t.destination f → t.control.provided true t.destination actor f action) → t.control.intended true t.destination actor f action = some false → IncorrectResourceTransferBetweenSpheres t
) :=
@CWE.FileUpload.intake_to_669

end VulnologyTests.Proofs.FileUploadParents
