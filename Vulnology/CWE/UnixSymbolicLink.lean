import Vulnology.Mod.LinkAccess

namespace CWE

/-- The additional operation identifies an open of a file or directory on
the same request, supplied name and resolved target as the access attempt. -/
abbrev UnixSymbolicLinkFollowing (m : LinkAccess R N O L) (opens : R → N → O → Prop) (r : R) : Prop :=
  m.Failure (fun platform kind => platform = .unix ∧ kind = .symbolic)
    (fun request name target => m.attempts request name target ∧ opens request name target) r

namespace UnixSymbolicLink

theorem to_59 {m : LinkAccess R N O L} {opens : R → N → O → Prop} {r : R}
    (h : UnixSymbolicLinkFollowing m opens r) : ImproperLinkResolution m r :=
  linkFailure_weaken (operation := fun q n o => m.attempts q n o ∧ opens q n o)
    (fun _ _ _ => trivial) (fun _ _ op => op.1) h

theorem excluded_by_open_target {m : LinkAccess R N O L} {opens : R → N → O → Prop} {r : R}
    (bound : ∀ n target, opens r n target → m.reference.intended r target) :
    ¬ UnixSymbolicLinkFollowing m opens r := by
  rintro ⟨_, n, _, _, target, _, ⟨_, opening⟩, _, _, outside⟩
  exact outside (bound n target opening)

/-- The guard certifies an opened object only when its returned identity is
the identity consumed by the open and its policy agrees with the intended sphere. -/
theorem guarded_open {m : LinkAccess R N Nat L} {opens : R → N → Nat → Prop} {r : R}
    {select : (Nat → Bool) → Option LinkExamples.Result → Option LinkExamples.Result}
    (checked : ∀ allowed resolved returned, select allowed resolved = some returned → allowed returned.target = true)
    (allowed : Nat → Bool)
    (policy : ∀ target, allowed target = true → m.reference.intended r target)
    (binding : ∀ name target, opens r name target →
      ∃ resolved returned, select allowed resolved = some returned ∧ returned.target = target) :
    ¬ UnixSymbolicLinkFollowing m opens r := by
  apply excluded_by_open_target
  intro n target op
  obtain ⟨resolved, returned, selected, rfl⟩ := binding n target op
  exact policy _ (checked allowed resolved returned selected)

open LinkExamples

theorem symbolic_open : UnixSymbolicLinkFollowing (unguarded .unix) (fun _ _ _ => True) "symbolic" := by
  have trace := attempt_witness (platform := .unix) (follows := allLinks) (completed := true)
    (request := "symbolic") (location := "symbolic") (link := 0) (result := ⟨1, [("symbolic", 0)]⟩)
    (classifies := fun p k => p = .unix ∧ k = .symbolic) rfl (by simp) ⟨rfl, rfl⟩ (by decide)
  exact linkFailure_weaken (other := fun q n o => (unguarded .unix).attempts q n o ∧ True)
    (fun _ _ h => h) (fun _ _ op => ⟨op, trivial⟩) trace

theorem non_open_boundary : ImproperLinkResolution (unguarded .unix) "symbolic" ∧
    ¬ UnixSymbolicLinkFollowing (unguarded .unix) (fun _ _ _ => False) "symbolic" :=
  ⟨to_59 symbolic_open, excluded_by_open_target (fun _ _ h => h.elim)⟩

theorem hard_link_boundary : ImproperLinkResolution (unguarded .unix) "hard" ∧
    ¬ UnixSymbolicLinkFollowing (unguarded .unix) (fun _ _ _ => True) "hard" := by
  refine ⟨unixHardLink_implies_improperLinkResolution unix_hard_link, ?_⟩
  apply trace_excludes_failure (result := ⟨1, [("hard", 1)]⟩) rfl
  intro step member
  simp only [List.mem_singleton] at member
  cases member
  decide

end UnixSymbolicLink
end CWE
