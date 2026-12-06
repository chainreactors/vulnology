import Vulnology.CWE.FileOperandReference
import Vulnology.CWE.ArchiveSphereSource

namespace CWE.ControlledReference.Archive

open FileOperandControl.Python

/-- Both checks use the same actual calls. Only the independently reviewed
set of intended resources changes the filename model's reference policy. -/
abbrev Evidence.file (e : Evidence) : FileOperandControl Unit Bool Nat :=
  { e.observed.model with reference := e.model.reference }

private theorem other_choice (m : FileOperandControl A Bool R) (bad : ExternalControlOfFileNameOrPath m)
    (c : Bool) (n : String) (selected : m.operand c = some n) : m.subject.externallyControlled c n := by
  obtain ⟨u,a,b,user,h⟩ := bad
  have different : a ≠ b := by
    rintro rfl
    obtain ⟨_,_,x,y,hx,hy,ne⟩ := h
    exact ne (Option.some.inj (hx.symm.trans hy))
  refine ⟨selected,u,!c,user,?_⟩
  cases a <;> cases b <;> cases c <;> first | exact h | exact h.reverse | contradiction

theorem Evidence.same_crossing (e : Evidence) (checked : e.observed.check = true)
    (control : ExternalControlOfFileNameOrPath e.file) :
    e.meaning ↔ ∃ c, ExternallyControlledReferenceToAnotherSphere e.file.subject c := by
  constructor
  · rintro ⟨c,n,r,scope,supplied,_,resolved,used,outside⟩
    exact ⟨c,n,r,scope,supplied,other_choice e.file control c n supplied,resolved,used,outside⟩
  · rintro ⟨c,n,r,scope,supplied,_,resolved,used,outside⟩
    exact ⟨c,n,r,scope,supplied,⟨checked,supplied⟩,resolved,used,outside⟩

/-- The original file assessment and the sphere inspector must agree on the
same effective choices, calls and opened descriptor identities. -/
theorem joined {r : Report} {source sr rr : String} {a : Review} {crossed : Bool}
    (child : FileOperandControl.Python.assess r source sr rr a.toReview = .ok true)
    (parent : rule.assess r source sr rr a = .ok crossed)
    (same : ∃ e, inspect r source sr rr a = .ok e ∧
      FileOperandControl.Python.inspect r source sr rr a.toReview = .ok e.observed) :
    ∃ e, inspect r source sr rr a = .ok e ∧ ExternalControlOfFileNameOrPath e.file ∧
      (if crossed then ∃ c, ExternallyControlledReferenceToAnotherSphere e.file.subject c
       else ∀ c, ¬ ExternallyControlledReferenceToAnotherSphere e.file.subject c) := by
  obtain ⟨e,outer,inner⟩ := same
  obtain ⟨observed,was,control⟩ := (FileOperandControl.Python.positive_iff _ _ _ _ _).mp child
  rw [inner] at was
  cases was
  have enabled : e.observed.check = true := by
    simpa [FileOperandControl.Python.assess, inner, Except.map] using child
  refine ⟨e,outer,control,?_⟩
  cases crossed with
  | true =>
    obtain ⟨v,was,yes⟩ := (rule.positive_iff _ _ _ _ _).mp parent
    change inspect r source sr rr a = .ok v at was
    rw [outer] at was
    cases was
    exact (e.same_crossing enabled control).mp yes
  | false =>
    obtain ⟨v,was,no⟩ := (rule.negative_iff _ _ _ _ _).mp parent
    change inspect r source sr rr a = .ok v at was
    rw [outer] at was
    cases was
    exact fun c bad => no ((e.same_crossing enabled control).mpr ⟨c,bad⟩)

end CWE.ControlledReference.Archive
