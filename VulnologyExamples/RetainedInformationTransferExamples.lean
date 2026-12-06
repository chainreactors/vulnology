import Vulnology.CWE.RetainedInformationTransfer
import VulnologyExamples.InformationTransferExamples

namespace CWE.InformationRemoval.Examples

open InformationTransferRuntime InformationTransferExamples

abbrev removal := removalModel environment (workflow raw)

def handoff (destination : Bool) (existing : Bool) (confirmArrival : Bool) :
    Handoff Unit Bool Receiver Snapshot Nat Target where
  origin := false
  destination := destination
  sphereOf _ := destination
  arrived _ snapshot target := confirmArrival = true ∧ ∃ event,
    verifiedShare environment (workflow raw) event ∧ event.snapshot = snapshot ∧ event.receiver.target = target
  prior _ _ _ _ := existing = true
  readPolicy _ receiver _ information := InformationTransferRuntime.authorization environment receiver.actor information

theorem newReadAcrossSpheres : IncorrectResourceTransferBetweenSpheres (transfer removal () (handoff true false true)) := by
  apply retainedInformationGrantsNewReadAcrossSpheres actual_unremoved_active_resource_is_212 (by decide)
  intro resource artifact information target actor _ _ _ available _
  obtain ⟨atTarget, event, content, shared, sameArtifact, sameActor, _⟩ := available
  exact ⟨rfl, ⟨rfl, event, shared, sameArtifact, (congrArg Receiver.target sameActor).trans atTarget⟩,
    (by decide : false ≠ true), rfl⟩

theorem existingRead : ¬ IncorrectResourceTransferBetweenSpheres (transfer removal () (handoff true true true)) := by
  apply SphereTransfer.no_new_control
  exact fun _ _ _ _ _ _ => Or.inl rfl

theorem noCrossingRecorded : ¬ IncorrectResourceTransferBetweenSpheres (transfer removal () (handoff true false false)) := by
  rintro ⟨_, _, _, _, _, ⟨_, _, impossible, _⟩, _⟩
  cases impossible

end CWE.InformationRemoval.Examples
