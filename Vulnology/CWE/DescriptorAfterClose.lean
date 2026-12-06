import Vulnology.CWE.CWE672OperationAfterRelease

/-! CWE-910. Each descriptor denotes one process-local binding lifetime.
The history may begin after open or fork. A close is a completed release
(including an implicit close), and use is an actual descriptor operation. -/
namespace CWE

structure FileDescriptorHistory (Descriptor Moment : Type _) where
  history : ResourceHistory Descriptor Moment
  closed : Descriptor → Moment → Prop
  closeReleases : ∀ {d t}, closed d t → history.released d t

abbrev UseOfFileDescriptorAfterClose (m : FileDescriptorHistory Descriptor Moment)
    (fd : Descriptor) (now : Moment) : Prop :=
  m.history.inScope fd now ∧ m.history.operates fd now ∧
    ∃ earlier, m.history.before earlier now ∧ m.closed fd earlier

theorem FileDescriptorHistory.afterRelease {m : FileDescriptorHistory Descriptor Moment}
    {fd : Descriptor} {now : Moment} (h : UseOfFileDescriptorAfterClose m fd now) :
    OperationAfterRelease m.history fd now := by
  obtain ⟨scope, use, closed, earlier, done⟩ := h
  exact ⟨scope, use, closed, earlier, Or.inl (m.closeReleases done)⟩

end CWE
