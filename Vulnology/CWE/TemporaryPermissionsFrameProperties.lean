import Vulnology.CWE.TemporaryPermissionsExecutionCore
import Vulnology.Theories.ExceptStateInvariantProperties

/-! Shared transcript-extension rules over the original retained state. The
weak relation permits real snapshot changes; the precise relation retains the
original snapshot, command and continuous emit numbering for local observers.
No action, command language or alternate evaluator is defined here. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- Preserve every original frame and constrain only the appended suffix. -/
def FrameExtension (allowed : Frame → Prop) (before after : State) : Prop :=
  ∃ suffix, after.frames = before.frames ++ suffix ∧
    ∀ frame ∈ suffix, allowed frame

/-- A local probe record cannot manufacture a creation receipt. -/
def NoCreatedFrame (frame : Frame) : Prop :=
  ∀ (creator group : Nat) (file directory : Resource) (mode : CreationMode),
    frame.effect ≠ .created creator group file directory mode

theorem FrameExtension.refl (allowed : Frame → Prop) (state : State) :
    FrameExtension allowed state state := by
  exact ⟨[], by simp, by simp⟩

theorem FrameExtension.trans {allowed : Frame → Prop} {before middle after : State}
    (first : FrameExtension allowed before middle)
    (second : FrameExtension allowed middle after) :
    FrameExtension allowed before after := by
  rcases first with ⟨firstSuffix, firstFrames, firstAllowed⟩
  rcases second with ⟨secondSuffix, secondFrames, secondAllowed⟩
  refine ⟨firstSuffix ++ secondSuffix, ?_, ?_⟩
  · simp only [secondFrames, firstFrames, List.append_assoc]
  · intro frame member
    rcases List.mem_append.mp member with earlier | later
    · exact firstAllowed frame earlier
    · exact secondAllowed frame later

theorem FrameExtension.of_frames_eq (allowed : Frame → Prop) (before after : State)
    (same : after.frames = before.frames) : FrameExtension allowed before after := by
  exact ⟨[], by simpa using same, by simp⟩

/-- Frame-neutral updates may change files.trace or any other execution field.
The invariant only depends on the unchanged original frame transcript. -/
theorem frame_neutral_update_preserves_frame_extension
    (allowed : Frame → Prop) (origin : State) (update : State → State)
    (same : ∀ state, (update state).frames = state.frames) :
    ExceptState.Preserves (FrameExtension allowed origin) (modify update : Action Unit) := by
  apply ExceptState.preserves_modify
  intro before valid
  exact valid.trans (FrameExtension.of_frames_eq allowed before (update before) (same before))

/-- The frame is the original emit frame, with its original snapshot and indices.
No bound is placed on unrelated execution fields or on the action's result. -/
theorem recording_allowed_effect_preserves_frame_extension
    (allowed : Frame → Prop) (origin : State) (effect : Effect)
    (admitted : ∀ number command snapshot, allowed ⟨number, command, snapshot, effect⟩) :
    ExceptState.Preserves (FrameExtension allowed origin) (emit effect) := by
  intro before valid
  rw [recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot]
  apply valid.trans
  refine ⟨[⟨before.frames.length, before.commandIndex, before.snapshot, effect⟩], rfl, ?_⟩
  intro frame member
  have same := List.mem_singleton.mp member
  subst frame
  exact admitted _ _ _

/-- Precise local observer extensions share the original snapshot and command.
Each appended frame keeps its original indices and supplied semantic premise. -/
def SnapshotFrameExtension (allowed : Frame → Prop) (before after : State) : Prop :=
  after.snapshot = before.snapshot ∧ after.commandIndex = before.commandIndex ∧
    ∃ suffix, after.frames = before.frames ++ suffix ∧
      suffix.map Frame.number = List.range' before.frames.length suffix.length ∧
      ∀ frame ∈ suffix,
        frame.command = before.commandIndex ∧ frame.snapshot = before.snapshot ∧ allowed frame

theorem SnapshotFrameExtension.refl (allowed : Frame → Prop) (state : State) :
    SnapshotFrameExtension allowed state state := by
  exact ⟨rfl, rfl, [], by simp, by simp, by simp⟩

/-- One original emit frame extends a precise transcript. Number arithmetic and
the ordered history join are shared across local observation protocols. -/
theorem SnapshotFrameExtension.append_one {allowed : Frame → Prop} {origin before : State}
    (history : SnapshotFrameExtension allowed origin before) (frame : Frame)
    (number : frame.number = before.frames.length)
    (command : frame.command = before.commandIndex)
    (snapshot : frame.snapshot = before.snapshot) (admitted : allowed frame) :
    SnapshotFrameExtension allowed origin {before with frames := before.frames ++ [frame]} := by
  rcases history with ⟨sameSnapshot, sameCommand, suffix, frames, numbers, earlier⟩
  refine ⟨sameSnapshot, sameCommand, suffix ++ [frame], ?_, ?_, ?_⟩
  · simp only [frames, List.append_assoc]
  · have length : before.frames.length = origin.frames.length + suffix.length := by
      rw [frames, List.length_append]
    calc
      (suffix ++ [frame]).map Frame.number = suffix.map Frame.number ++ [before.frames.length] := by
        simp [number]
      _ = List.range' origin.frames.length suffix.length ++
          List.range' (origin.frames.length + suffix.length) 1 := by
        rw [numbers, length]
        rfl
      _ = List.range' origin.frames.length (suffix.length + 1) := List.range'_append_1
      _ = List.range' origin.frames.length (suffix ++ [frame]).length := by simp
  · intro next member
    rcases List.mem_append.mp member with old | added
    · exact earlier next old
    · have same := List.mem_singleton.mp added
      subst next
      exact ⟨command.trans sameCommand, snapshot.trans sameSnapshot, admitted⟩

/-- Forgetting snapshot and numbering conditions preserves the same ordered
suffix and semantic premises; no converse or snapshot equality is inferred. -/
theorem SnapshotFrameExtension.to_frame_extension {allowed : Frame → Prop}
    {before after : State} (precise : SnapshotFrameExtension allowed before after) :
    FrameExtension allowed before after := by
  rcases precise with ⟨_, _, suffix, frames, _, admitted⟩
  refine ⟨suffix, frames, ?_⟩
  intro frame member
  exact (admitted frame member).2.2

end CWE.TemporaryFileExecution
