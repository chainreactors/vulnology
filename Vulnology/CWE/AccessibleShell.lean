import Vulnology.CWE.FileAccessModel

namespace CWE.AccessibleShell

/-- `executes` holds when this actor's access to the resource runs a command
that the actor supplied in the same request. -/
structure Model (Run Resource Actor Command : Type) where
  files : FileAccess Run Resource Actor
  executes : Run → Resource → Actor → Command → Prop

variable {Run Resource Actor Command : Type}

abbrev _root_.CWE.CommandShellInAccessibleDirectory (m : Model Run Resource Actor Command) (run : Run) : Prop :=
  ∃ resource actor command, m.files.fileOrDirectory resource ∧ m.files.accessible run resource actor ∧
    m.files.authorization actor resource = some false ∧ m.executes run resource actor command

theorem to_552 {m : Model Run Resource Actor Command} {run : Run} (h : CommandShellInAccessibleDirectory m run) :
    FilesOrDirectoriesAccessibleToUnauthorizedActors m.files run := by
  obtain ⟨resource,actor,_,kind,access,denied,_⟩ := h
  exact ⟨resource,actor,kind,access,denied⟩

structure Sample where
  file : Bool
  accessible : Bool
  unauthorized : Bool
  executes : Bool

def Sample.model (s : Sample) : Model Unit Unit Unit Unit where
  files := ⟨fun _ => s.file = true,fun _ _ _ => s.accessible = true,
    fun _ _ => if s.unauthorized then some false else some true⟩
  executes _ _ _ _ := s.executes = true

abbrev Sample.finding (s : Sample) := CommandShellInAccessibleDirectory s.model ()

theorem Sample.finding_iff (s : Sample) : s.finding ↔
    s.file = true ∧ s.accessible = true ∧ s.unauthorized = true ∧ s.executes = true := by
  obtain ⟨file,accessible,unauthorized,executes⟩ := s
  cases file <;> cases accessible <;> cases unauthorized <;> cases executes <;> simp [Sample.finding,CommandShellInAccessibleDirectory,Sample.model]

instance (s : Sample) : Decidable s.finding := decidable_of_iff _ s.finding_iff.symm

def fixedScript : Sample := ⟨true,true,true,false⟩

theorem fixed_script : FilesOrDirectoriesAccessibleToUnauthorizedActors fixedScript.model.files () ∧
    ¬ fixedScript.finding :=
  ⟨⟨(),(),rfl,rfl,rfl⟩,by decide⟩

end CWE.AccessibleShell
