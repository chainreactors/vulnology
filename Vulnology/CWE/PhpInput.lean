import Vulnology.CWE.AssumedImmutableData
import Vulnology.CWE.DataAuthenticity

namespace CWE.PHP

/-- Each input identifies one intervention and channel for the variable being
reviewed. Compare committing it with processing the same context without it. -/
structure Variable (Input Value : Type) where
  original : Value
  feasible : Input → Prop
  external : Input → Prop
  supplied : Input → Option Value
  without : Input → Option Value
  committed : Input → Option Value
  permitted : Input → Value → Prop

variable {I V R : Type}

def Variable.Change (m : Variable I V) (i : I) (v : V) : Prop :=
  m.feasible i ∧ m.external i ∧ m.supplied i = some v ∧
    m.without i = some m.original ∧ m.committed i = some v ∧ v ≠ m.original

def _root_.CWE.PHPExternalVariableModification (m : Variable I V) : Prop :=
  ∃ i v, m.Change i v ∧ ¬ m.permitted i v

theorem protected_variable {m : Variable I V}
    (guard : ∀ i v, m.Change i v → m.permitted i v) : ¬ PHPExternalVariableModification m :=
  fun ⟨i,v,change,denied⟩ => denied (guard i v change)

theorem unchanged_variable {m : Variable I V} (same : ∀ i, m.committed i = m.without i) :
    ¬ PHPExternalVariableModification m := by
  rintro ⟨i,v,⟨_,_,_,base,after,ne⟩,_⟩
  exact ne (Option.some.inj (after.symm.trans ((same i).trans base)))

def Variable.assumption (m : Variable I V) (fixed : Prop) : AssumedConstant I V :=
  ⟨fixed,m.original,m.feasible⟩

theorem variable_to_471 {m : Variable I V} {fixed adversarial : Prop} (bad : PHPExternalVariableModification m)
    (assumption : fixed) (actor : adversarial) :
    ModificationOfAssumedImmutableData (m.assumption fixed) adversarial m.committed := by
  obtain ⟨i,v,⟨possible,_,_,_,after,ne⟩,_⟩ := bad
  exact ⟨actor,assumption,i,v,possible,after,ne⟩

theorem variable_without_471 {m : Variable I V} {fixed adversarial : Prop}
    (bad : PHPExternalVariableModification m) (mutable : ¬ fixed) :
    PHPExternalVariableModification m ∧
    ¬ ModificationOfAssumedImmutableData (m.assumption fixed) adversarial m.committed :=
  ⟨bad,fun h => mutable h.2.1⟩

/-- The same changed value must reach, and influence, a separately reviewed
downstream use. PHP external binding alone establishes no subsequent use. -/
def Variable.Influences (m : Variable I V) (use : I → V → Prop) : Prop :=
  ∃ i v, m.Change i v ∧ ¬ m.permitted i v ∧ use i v

theorem influence_requires_change {m : Variable I V} {use} (effect : m.Influences use) :
    PHPExternalVariableModification m := by
  obtain ⟨i,v,change,denied,_⟩ := effect
  exact ⟨i,v,change,denied⟩

inductive Slot where | temporary | size | name | mediaType deriving DecidableEq, Repr

def Slot.legacyName (field : String) : Slot → String
  | .temporary => field
  | .size => field ++ "_size"
  | .name => field ++ "_name"
  | .mediaType => field ++ "_type"

inductive Binding where
  | legacyGlobal (symbol : String)
  | filesEntry (field : String) (slot : Slot)
  | localValue
  deriving DecidableEq, Repr

/-- The read must participate in processing this upload field and the given
metadata role. An unrelated symbol with a matching spelling is insufficient. -/
structure Upload (Receipt : Type) where
  processing : Receipt → String → Prop
  read : Receipt → String → Slot → Option Binding

def _root_.CWE.IncompleteIdentificationOfUploadedFileVariables (m : Upload R) (r : R) (field : String) : Prop :=
  m.processing r field ∧ ∃ slot, m.read r field slot = some (.legacyGlobal (slot.legacyName field))

theorem legacy_metadata {m : Upload R} {r field slot} (processing : m.processing r field)
    (read : m.read r field slot = some (.legacyGlobal (slot.legacyName field))) :
    IncompleteIdentificationOfUploadedFileVariables m r field := ⟨processing,slot,read⟩

theorem named_files_only {m : Upload R} {r field}
    (reads : ∀ s, m.read r field s = none ∨ m.read r field s = some (.filesEntry field s)) :
    ¬ IncompleteIdentificationOfUploadedFileVariables m r field := by
  rintro ⟨_,s,legacy⟩
  rcases reads s with absent | files <;> simp_all

/-- Project the actual selected legacy read to the same parent receipt.
The independent authenticity review supplies the effect of corrected checks. -/
theorem upload_to_345 {m : Upload R} {r field} (bad : IncompleteIdentificationOfUploadedFileVariables m r field)
    (e : DataAuthenticity (R × String × Slot))
    (applies : ∀ s, m.read r field s = some (.legacyGlobal (s.legacyName field)) → e.verification.Applies (r,field,s))
    (missing : ∀ s, m.read r field s = some (.legacyGlobal (s.legacyName field)) → e.verification.site.check (r,field,s) = none)
    (accepted : ∀ s, m.read r field s = some (.legacyGlobal (s.legacyName field)) → e.accepts (r,field,s))
    (invalid : ∀ s, m.read r field s = some (.legacyGlobal (s.legacyName field)) → ¬ e.valid (r,field,s))
    (stopped : ∀ s, m.read r field s = some (.legacyGlobal (s.legacyName field)) → e.rejectedWithAdequateVerification (r,field,s)) :
    ∃ s, m.read r field s = some (.legacyGlobal (s.legacyName field)) ∧
      InsufficientVerificationOfDataAuthenticity e (r,field,s) := by
  obtain ⟨_,s,read⟩ := bad
  refine ⟨s,read,applies _ read,?_,accepted _ read,invalid _ read,stopped _ read⟩
  change ¬ Decision.Correct _ _
  rw [missing _ read]
  exact Decision.absent_not_correct _

theorem upload_without_345 {m : Upload R} {r field} (bad : IncompleteIdentificationOfUploadedFileVariables m r field)
    (e : DataAuthenticity (R × String × Slot)) (valid : ∀ s, e.valid (r,field,s)) :
    IncompleteIdentificationOfUploadedFileVariables m r field ∧
      ∀ s, ¬ InsufficientVerificationOfDataAuthenticity e (r,field,s) :=
  ⟨bad,fun s => DataAuthenticity.valid_receipt (valid s)⟩

theorem no_downstream_use {m : Variable I V} {use : I → V → Prop} (absent : ∀ i v, ¬ use i v) :
    ¬ m.Influences use := fun ⟨i,v,_,_,used⟩ => absent i v used

namespace Examples

def change (allowed : Bool) : Variable Unit Bool :=
  ⟨false,fun _ => True,fun _ => True,fun _ => some true,fun _ => some false,fun _ => some true,
   fun _ _ => allowed = true⟩

def processing (historical : Bool) : Upload Unit where
  processing _ f := f = "sample"
  read _ f s := if historical then some (.legacyGlobal (s.legacyName f)) else some (.filesEntry f s)

theorem denied_change : PHPExternalVariableModification (change false) :=
  ⟨(),true,⟨trivial,trivial,rfl,rfl,rfl,by decide⟩,Bool.noConfusion⟩

theorem allowed_change : ¬ PHPExternalVariableModification (change true) :=
  protected_variable (fun _ _ _ => rfl)

theorem legacy (s : Slot) : IncompleteIdentificationOfUploadedFileVariables (processing true) () "sample" :=
  legacy_metadata (slot := s) rfl rfl

theorem named : ¬ IncompleteIdentificationOfUploadedFileVariables (processing false) () "sample" :=
  named_files_only (fun _ => Or.inr rfl)

theorem distinct_peers :
    (IncompleteIdentificationOfUploadedFileVariables (processing true) () "sample" ∧
      ¬ PHPExternalVariableModification (change true)) ∧
    (PHPExternalVariableModification (change false) ∧
      ¬ IncompleteIdentificationOfUploadedFileVariables (processing false) () "sample") :=
  ⟨⟨legacy .name,allowed_change⟩,denied_change,named⟩

end Examples
end CWE.PHP
