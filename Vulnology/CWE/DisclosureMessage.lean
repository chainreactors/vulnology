import Vulnology.CWE.DisclosureCondition
import Vulnology.CWE.InformationExposureSamples

namespace CWE.DisclosureMessage
open InformationExposureRuntime InformationExposureExamples

/-- Reuse the ordinary message fixture and vary its independent authorization
for the one sensitive item. The read itself is held fixed across decisions. -/
def request (allow : Bool) : Request :=
  { sample .message with authorization := some [((7, 0), true), ((7, 8421), allow)] }

def classified (allow : Bool) : Prepared :=
  { prepared .message with authorizations := [((7, 0), true), ((7, 8421), allow)] }

theorem delivered (allow : Bool) : evaluate raw (request allow) = .done (classified allow) (effects .message) := by
  cases allow <;> rfl

def model (allow : Bool) : InformationExposure Unit Artifact Nat Nat :=
  exposureModel raw (request allow) (classified allow) (effects .message) (delivered allow)

/-- Identify the actual recipient, the delivered sensitive item and that
recipient's independently checked authorization. Works for any selected policy. -/
theorem disclosure_iff (allow : Bool) (condition : Nat → Nat → Option Bool → Prop) :
    (model allow).DisclosesWhere () condition ↔ condition 7 8421 (some allow) := by
  constructor
  · rintro ⟨_, info, actor, sensitive, ⟨_, _, read, _, _⟩, selected⟩
    have sameActor : actor = 7 := by cases read; rfl
    have member : (info, true) ∈ (classified allow).classified := sensitive.2.2.2
    have sameInfo : info = 8421 := by simpa [classified, prepared] using member
    subst actor
    subst info
    exact selected
  · intro selected
    refine ⟨(effects .message).artifact, 8421, 7, ?_, ?_, selected⟩
    · refine ⟨trivial, rfl, ?_, ?_⟩
      · change 8421 ∈ (effects .message).artifact.content
        decide
      · change (8421, true) ∈ (prepared .message).classified
        decide
    · exact ⟨9, [0, 8421], rfl, rfl, by decide⟩

theorem authorized_excludes_parent : ¬ ExposureOfSensitiveInformation (model true) () :=
  fun h => (by decide : some true ≠ some false) ((disclosure_iff true (fun _ _ a => a = some false)).mp h)

end CWE.DisclosureMessage
