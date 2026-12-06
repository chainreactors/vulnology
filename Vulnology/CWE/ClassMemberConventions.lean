import Vulnology.CWE.CurrentInstance
import Vulnology.CWE.PointerMethods
import Vulnology.Mod.SourceConventions

namespace CWE.ClassMemberConventions

variable {S O F M : Type}

private theorem approved {A S : Type} {p : A → Prop} (name : String) (sites : A → List S)
    (detected : ∀ a, sites a ≠ [] ↔ p a) (a : Conventions.Assessment A S Empty)
    (selected : Conventions.reportedRule name .general sites ∈ a.approved) (h : p a.artifact) :
    InsufficientAdherenceToConventions a :=
  ⟨_, selected, rfl, (Conventions.reportedRule_violated_iff ..).mpr ((detected _).mpr h)⟩

def selfCalls [DecidableEq O] (calls : List (DestructionCall S O)) :=
  calls.filter (fun c => c.current == c.destroyed)

def selfRule (S O : Type) [DecidableEq O] :=
  Conventions.reportedRule "no-instance-self-destruction" .general (selfCalls (S := S) (O := O))

theorem selfApproved {S O : Type} [DecidableEq O]
    (a : Conventions.Assessment (List (DestructionCall S O)) (DestructionCall S O) Empty)
    (selected : selfRule S O ∈ a.approved) (h : ClassInstanceSelfDestruction a.artifact) :
    InsufficientAdherenceToConventions a := by
  apply approved "no-instance-self-destruction" selfCalls _ a selected h
  intro calls
  simp [selfCalls, ClassInstanceSelfDestruction]

def unmanagedFields (fields : List (DataMember F M)) := fields.filter DataMember.unmanaged

def pointerRule (F M : Type) :=
  Conventions.reportedRule "pointer-copy-or-constructor" .general (@unmanagedFields F M)

theorem pointerApproved {F M : Type}
    (a : Conventions.Assessment (List (DataMember F M)) (DataMember F M) Empty)
    (selected : pointerRule F M ∈ a.approved) (h : PointerWithoutCopyOrConstructor a.artifact) :
    InsufficientAdherenceToConventions a := by
  apply approved "pointer-copy-or-constructor" unmanagedFields _ a selected h
  intro fields
  constructor
  · intro found
    obtain ⟨field, hit⟩ := List.exists_mem_of_ne_nil _ found
    obtain ⟨mem, bad⟩ := List.mem_filter.mp hit
    exact ⟨field, mem, field.unmanaged_iff.mp bad⟩
  · rintro ⟨field, mem, bad⟩ empty
    have hit : field ∈ unmanagedFields fields := List.mem_filter.mpr ⟨mem, field.unmanaged_iff.mpr bad⟩
    simp [empty] at hit

theorem withoutApproval {A S : Type} (a : A) :
    ¬ InsufficientAdherenceToConventions (⟨a, .sourceCode, []⟩ : Conventions.Assessment A S Empty) := by
  rintro ⟨_, selected, _⟩; cases selected

end CWE.ClassMemberConventions
