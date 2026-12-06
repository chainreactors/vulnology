import Vulnology.CWE.PhpInput

namespace VulnologyTests.Proofs.PhpInput

theorem case_473_occurrence : (
open CWE CWE.PHP in ∀ {I V : Type} {m : Variable I V}, PHPExternalVariableModification m ↔ ∃ i v, m.Change i v ∧ ¬ m.permitted i v
) :=
Iff.rfl

theorem case_473_intervention : (
open CWE CWE.PHP in ∀ {I V : Type} {m : Variable I V}, ∀ i v, m.Change i v ↔ m.feasible i ∧ m.external i ∧ m.supplied i = some v ∧ m.without i = some m.original ∧ m.committed i = some v ∧ v ≠ m.original
) :=
fun _ _ => Iff.rfl

theorem case_473_denied : (
open CWE CWE.PHP in PHPExternalVariableModification (Examples.change false)
) :=
CWE.PHP.Examples.denied_change

theorem case_473_permitted : (
open CWE CWE.PHP in ¬ PHPExternalVariableModification (Examples.change true)
) :=
CWE.PHP.Examples.allowed_change

theorem case_473_protected : (
open CWE CWE.PHP in ∀ {I V : Type} {m : Variable I V}, (∀ i v, m.Change i v → m.permitted i v) → ¬ PHPExternalVariableModification m
) :=
CWE.PHP.protected_variable

theorem case_473_unchanged : (
open CWE CWE.PHP in ∀ {I V : Type} {m : Variable I V}, (∀ i, m.committed i = m.without i) → ¬ PHPExternalVariableModification m
) :=
CWE.PHP.unchanged_variable

theorem case_473_consumed : (
open CWE CWE.PHP in ∀ {I V : Type} {m : Variable I V}, ∀ {use}, m.Influences use → PHPExternalVariableModification m
) :=
CWE.PHP.influence_requires_change

theorem case_473_unused : (
open CWE CWE.PHP in ∀ {I V : Type} {m : Variable I V}, ∀ {use : I → V → Prop}, (∀ i v, ¬ use i v) → ¬ m.Influences use
) :=
CWE.PHP.no_downstream_use

theorem case_473_to_471 : (
open CWE CWE.PHP in ∀ {I V : Type} {m : Variable I V}, ∀ {fixed adversarial : Prop}, PHPExternalVariableModification m → fixed → adversarial → ModificationOfAssumedImmutableData (m.assumption fixed) adversarial m.committed
) :=
CWE.PHP.variable_to_471

theorem case_473_without_471 : (
open CWE CWE.PHP in ∀ {I V : Type} {m : Variable I V}, ∀ {fixed adversarial : Prop}, PHPExternalVariableModification m → ¬ fixed → PHPExternalVariableModification m ∧ ¬ ModificationOfAssumedImmutableData (m.assumption fixed) adversarial m.committed
) :=
CWE.PHP.variable_without_471

theorem case_616_occurrence : (
open CWE CWE.PHP in ∀ {R : Type} {m : Upload R} {r field}, IncompleteIdentificationOfUploadedFileVariables m r field ↔ m.processing r field ∧ ∃ s, m.read r field s = some (.legacyGlobal (s.legacyName field))
) :=
Iff.rfl

theorem case_616_tied_read : (
open CWE CWE.PHP in ∀ {R : Type} {m : Upload R} {r field}, ∀ {s}, m.processing r field → m.read r field s = some (.legacyGlobal (s.legacyName field)) → IncompleteIdentificationOfUploadedFileVariables m r field
) :=
CWE.PHP.legacy_metadata

theorem case_616_slot_temporary : (
open CWE CWE.PHP in ∀ f : String, Slot.legacyName f .temporary = f
) :=
fun _ => rfl

theorem case_616_slot_size : (
open CWE CWE.PHP in ∀ f : String, Slot.legacyName f .size = f ++ "_size"
) :=
fun _ => rfl

theorem case_616_slot_name : (
open CWE CWE.PHP in ∀ f : String, Slot.legacyName f .name = f ++ "_name"
) :=
fun _ => rfl

theorem case_616_slot_mediatype : (
open CWE CWE.PHP in ∀ f : String, Slot.legacyName f .mediaType = f ++ "_type"
) :=
fun _ => rfl

theorem case_616_four_slot_roles : (
open CWE CWE.PHP in ∀ s : Slot, IncompleteIdentificationOfUploadedFileVariables (Examples.processing true) () "sample" ∧ (Examples.processing true).read () "sample" s = some (.legacyGlobal (s.legacyName "sample"))
) :=
fun s => ⟨CWE.PHP.Examples.legacy s,rfl⟩

theorem case_616_named : (
open CWE CWE.PHP in ∀ {R : Type} {m : Upload R} {r field}, (∀ s, m.read r field s = none ∨ m.read r field s = some (.filesEntry field s)) → ¬ IncompleteIdentificationOfUploadedFileVariables m r field
) :=
CWE.PHP.named_files_only

theorem case_616_peers : (
open CWE CWE.PHP in (IncompleteIdentificationOfUploadedFileVariables (Examples.processing true) () "sample" ∧ ¬ PHPExternalVariableModification (Examples.change true)) ∧ (PHPExternalVariableModification (Examples.change false) ∧ ¬ IncompleteIdentificationOfUploadedFileVariables (Examples.processing false) () "sample")
) :=
CWE.PHP.Examples.distinct_peers

theorem case_616_to_345 : (
open CWE CWE.PHP in ∀ {R : Type} {m : Upload R} {r field}, IncompleteIdentificationOfUploadedFileVariables m r field → ∀ e : DataAuthenticity (R × String × Slot), (∀ s, m.read r field s = some (.legacyGlobal (s.legacyName field)) → e.verification.Applies (r,field,s)) → (∀ s, m.read r field s = some (.legacyGlobal (s.legacyName field)) → e.verification.site.check (r,field,s) = none) → (∀ s, m.read r field s = some (.legacyGlobal (s.legacyName field)) → e.accepts (r,field,s)) → (∀ s, m.read r field s = some (.legacyGlobal (s.legacyName field)) → ¬ e.valid (r,field,s)) → (∀ s, m.read r field s = some (.legacyGlobal (s.legacyName field)) → e.rejectedWithAdequateVerification (r,field,s)) → ∃ s, m.read r field s = some (.legacyGlobal (s.legacyName field)) ∧ InsufficientVerificationOfDataAuthenticity e (r,field,s)
) :=
CWE.PHP.upload_to_345

theorem case_616_without_345 : (
open CWE CWE.PHP in ∀ {R : Type} {m : Upload R} {r field}, IncompleteIdentificationOfUploadedFileVariables m r field → ∀ e : DataAuthenticity (R × String × Slot), (∀ s, e.valid (r,field,s)) → IncompleteIdentificationOfUploadedFileVariables m r field ∧ ∀ s, ¬ InsufficientVerificationOfDataAuthenticity e (r,field,s)
) :=
CWE.PHP.upload_without_345

end VulnologyTests.Proofs.PhpInput
