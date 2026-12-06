import Vulnology.CWE.TemporaryPermissionsFrameProperties

/-! Membership and suffix consequences for extensions of original execution frames. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

theorem frame_extension_weaken {first second : Frame → Prop}
    {before after : State} (extension : FrameExtension first before after)
    (implies : ∀ frame, first frame → second frame) : FrameExtension second before after := by
  rcases extension with ⟨suffix, frames, permitted⟩
  exact ⟨suffix, frames, fun frame member => implies frame (permitted frame member)⟩

theorem created_member_before_noncreation_extension
    {before after : State} (extension : FrameExtension NoCreatedFrame before after)
    (frame : Frame) (member : frame ∈ after.frames)
    (creator group : Nat) (file directory : Resource) (mode : CreationMode)
    (created : frame.effect = .created creator group file directory mode) :
    frame ∈ before.frames := by
  rcases extension with ⟨suffix, frames, permitted⟩
  rw [frames] at member
  rcases List.mem_append.mp member with old | added
  · exact old
  · exact False.elim (permitted frame added creator group file directory mode created)

theorem new_member_of_frame_extension {allowed : Frame → Prop}
    {before after : State} (extension : FrameExtension allowed before after)
    (frame : Frame) (member : frame ∈ after.frames) (new : frame ∉ before.frames) :
    frame ∈ after.frames.drop before.frames.length := by
  rcases extension with ⟨suffix, frames, _⟩
  rw [frames] at member ⊢
  rw [List.drop_left]
  exact (List.mem_append.mp member).resolve_left new

end CWE.TemporaryFileExecution
