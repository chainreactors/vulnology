import Vulnology.CWE.RetainedInformationTransfer

namespace VulnologyTests.Proofs.RetainedInformationTransfer

theorem case_212_to_669_crossed_artifact_grants_a_new_read : (
open CWE CWE.InformationRemoval in ∀ {Site Resource Artifact Information Target Actor Sphere : Type}
      {m : InformationRemoval Site Resource Artifact Information Target Actor}
      {site : Site} {handoff : Handoff Site Sphere Actor Artifact Information Target},
    ImproperRemovalBeforeStorageOrTransfer m site →
    handoff.origin ≠ handoff.destination →
    (∀ resource artifact information target actor, m.originalContains site resource information →
      m.preparedFrom site resource artifact → m.activeIntentionalSharing site resource target →
      m.available site artifact target actor information → m.authorization actor information = some false →
      handoff.sphereOf target = handoff.destination ∧ handoff.arrived site artifact target ∧
      ¬ handoff.prior handoff.destination actor artifact information ∧
      handoff.readPolicy handoff.destination actor artifact information = m.authorization actor information) →
    IncorrectResourceTransferBetweenSpheres (transfer m site handoff)
) :=
@CWE.InformationRemoval.retainedInformationGrantsNewReadAcrossSpheres

end VulnologyTests.Proofs.RetainedInformationTransfer
