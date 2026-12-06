import Vulnology.CWE.InformationTransferModel
import Vulnology.CWE.SphereTransfer

namespace CWE.InformationRemoval

structure Handoff (Site Sphere Actor Artifact Information Target : Type) where
  origin : Sphere
  destination : Sphere
  arrived : Site → Artifact → Target → Prop
  sphereOf : Target → Sphere
  prior : Sphere → Actor → Artifact → Information → Prop
  readPolicy : Sphere → Actor → Artifact → Information → Option Bool

def transfer {Site Resource Artifact Information Target Actor Sphere : Type}
    (m : InformationRemoval Site Resource Artifact Information Target Actor)
    (site : Site) (handoff : Handoff Site Sphere Actor Artifact Information Target) :
    SphereTransfer Sphere Actor Artifact Information where
  product := handoff.origin
  origin := handoff.origin
  destination := handoff.destination
  crossed artifact := ∃ target, handoff.sphereOf target = handoff.destination ∧ handoff.arrived site artifact target
  control := {
    provided := fun delivered sphere actor artifact information =>
      handoff.prior sphere actor artifact information ∨ delivered = true ∧ sphere = handoff.destination ∧
        ∃ target, handoff.sphereOf target = sphere ∧ handoff.arrived site artifact target ∧
          m.available site artifact target actor information
    intended := fun _ => handoff.readPolicy }

theorem retainedInformationGrantsNewReadAcrossSpheres :
    ∀ {Site Resource Artifact Information Target Actor Sphere : Type}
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
    IncorrectResourceTransferBetweenSpheres (transfer m site handoff) := by
  intro Site Resource Artifact Information Target Actor Sphere m site handoff defect separate bind
  obtain ⟨resource, artifact, information, target, actor, _, original, prepared, sharing, available, denied⟩ := defect
  obtain ⟨destination, arrived, newRead, policy⟩ := bind resource artifact information target actor original prepared sharing available denied
  refine ⟨⟨separate, Or.inl rfl⟩, handoff.destination, actor, artifact, information,
    ⟨target, destination, arrived⟩, ?_, Or.inr ⟨rfl, rfl, target, destination, arrived, available⟩, policy.trans denied⟩
  rintro (prior | ⟨impossible, _⟩)
  · exact newRead prior
  · cases impossible

end CWE.InformationRemoval
