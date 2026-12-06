import Vulnology.CWE.FileOperandControl

namespace CWE.ProcessLaunch

/-- The operand is the path of the command or library that the process runs or
loads for one choice of source or environment. -/
structure Model (A C R : Type) where
  control : FileOperandControl A C R
  runs : C → R → Prop
  trusted : R → Prop

variable {A C R : Type}

abbrev _root_.CWE.ProcessControl (m : Model A C R) : Prop :=
  ∃ u a b, m.control.ControlAt u a b ∧
    ∃ p r, m.control.operand b = some p ∧ m.control.reference.uses b p r ∧ m.runs b r ∧ ¬ m.trusted r

theorem to_73 {m : Model A C R} (h : ProcessControl m) : ExternalControlOfFileNameOrPath m.control :=
  let ⟨u,a,b,control,_⟩ := h
  ⟨u,a,b,control⟩

structure Sample where
  controlled : Bool
  moves : Bool
  runs : Bool
  untrusted : Bool

def Sample.path (s : Sample) (hostile : Bool) : String := if hostile && s.moves then "decoy" else "fixed"

def Sample.model (s : Sample) : Model Unit Bool String where
  control := {
    reference := ⟨fun _ => True,fun c p => p = s.path c,fun c p r => p = s.path c ∧ r = p,fun _ r => r = "fixed",
      fun c p r => p = s.path c ∧ r = p⟩
    user _ := True
    canSupply _ _ := s.controlled = true
    operand c := some (s.path c)
    used _ p h := ⟨trivial,p,(Option.some.inj h).symm,rfl⟩ }
  runs _ _ := s.runs = true
  trusted r := r = "fixed" ∨ s.untrusted = false

abbrev Sample.finding (s : Sample) := ProcessControl s.model

theorem Sample.finding_iff (s : Sample) : s.finding ↔
    s.controlled = true ∧ s.moves = true ∧ s.runs = true ∧ s.untrusted = true := by
  obtain ⟨controlled,moves,runs,untrusted⟩ := s
  cases controlled <;> cases moves <;> cases runs <;> cases untrusted <;>
    simp [Sample.finding,ProcessControl,FileOperandControl.ControlAt,EffectiveChoice.Changes,Sample.model,
      Sample.path,Bool.exists_bool]

instance (s : Sample) : Decidable s.finding := decidable_of_iff _ s.finding_iff.symm

def pinned : Sample := ⟨true,false,true,true⟩

def ignoredChoice : FileOperandControl Unit Bool String where
  reference := ⟨fun _ => True,fun _ _ => True,fun _ p r => r = p,fun _ r => r = "fixed",fun _ p r => r = p⟩
  user _ := True
  canSupply _ _ := True
  operand c := some (if c then "decoy" else "fixed")
  used _ p _ := ⟨trivial,p,rfl⟩

theorem pinned_path : ¬ pinned.finding := by decide

theorem path_choice_without_execution :
    ExternalControlOfFileNameOrPath ignoredChoice ∧
      ¬ ProcessControl (⟨ignoredChoice,fun _ _ => False,fun _ => False⟩ : Model Unit Bool String) := by
  refine ⟨⟨(),false,true,trivial,trivial,trivial,"fixed","decoy",rfl,rfl,by decide⟩,?_⟩
  rintro ⟨_,_,_,_,_,_,_,_,ran,_⟩
  exact ran

end CWE.ProcessLaunch
