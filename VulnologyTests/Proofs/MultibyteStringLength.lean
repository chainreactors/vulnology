import Vulnology.CWE.MultibyteStringLength

namespace VulnologyTests.Proofs.MultibyteStringLength

theorem string_length_utf8_as_scalars : (
open CWE CWE.UnicodeStringLength in ∀ used : Nat → SensitiveUse → Prop, IncorrectMultibyteStringLength ((⟨"A界😀", 8, .scalars⟩ : Observation).model used) ()
) :=
by intro used; exact (CWE.UnicodeStringLength.Observation.violated_iff _ used).mp (by decide)

theorem string_length_utf16_as_bytes : (
open CWE CWE.UnicodeStringLength in ∀ used : Nat → SensitiveUse → Prop, IncorrectMultibyteStringLength ((⟨"A界😀", 4, .utf8Bytes⟩ : Observation).model used) ()
) :=
by intro used; exact (CWE.UnicodeStringLength.Observation.violated_iff _ used).mp (by decide)

theorem string_length_scalars_as_utf16 : (
open CWE CWE.UnicodeStringLength in ∀ used : Nat → SensitiveUse → Prop, IncorrectMultibyteStringLength ((⟨"😀", 1, .utf16Units⟩ : Observation).model used) ()
) :=
by intro used; exact (CWE.UnicodeStringLength.Observation.violated_iff _ used).mp (by decide)

theorem string_length_ascii : (
open CWE CWE.UnicodeStringLength in ∀ used : Nat → SensitiveUse → Prop, ¬ IncorrectMultibyteStringLength ((⟨"ABC", 3, .utf16Units⟩ : Observation).model used) ()
) :=
by intro used h; exact (by decide : CWE.UnicodeStringLength.Observation.violated (⟨"ABC", 3, .utf16Units⟩ : CWE.UnicodeStringLength.Observation) ≠ true) ((CWE.UnicodeStringLength.Observation.violated_iff _ used).mpr h)

theorem string_length_unicode_scalar : (
open CWE CWE.UnicodeStringLength in ∀ used : Nat → SensitiveUse → Prop, ¬ IncorrectMultibyteStringLength ((⟨"é", 2, .scalars⟩ : Observation).model used) ()
) :=
by intro used h; exact (by decide : CWE.UnicodeStringLength.Observation.violated (⟨"é", 2, .scalars⟩ : CWE.UnicodeStringLength.Observation) ≠ true) ((CWE.UnicodeStringLength.Observation.violated_iff _ used).mpr h)

theorem string_length_utf16_pair : (
open CWE CWE.UnicodeStringLength in ∀ used : Nat → SensitiveUse → Prop, ¬ IncorrectMultibyteStringLength ((⟨"😀", 2, .utf16Units⟩ : Observation).model used) ()
) :=
by intro used h; exact (by decide : CWE.UnicodeStringLength.Observation.violated (⟨"😀", 2, .utf16Units⟩ : CWE.UnicodeStringLength.Observation) ≠ true) ((CWE.UnicodeStringLength.Observation.violated_iff _ used).mpr h)

theorem string_length_no_normalization : (
open CWE CWE.UnicodeStringLength in ∀ used : Nat → SensitiveUse → Prop, IncorrectMultibyteStringLength ((⟨"é", 2, .utf8Bytes⟩ : Observation).model used) ()
) :=
by intro used; exact (CWE.UnicodeStringLength.Observation.violated_iff _ used).mp (by decide)

theorem string_length_unicode_utf8 : (
open CWE CWE.UnicodeStringLength in ∀ used : Nat → SensitiveUse → Prop, ¬ IncorrectMultibyteStringLength ((⟨"界", 3, .utf8Bytes⟩ : Observation).model used) ()
) :=
by intro used h; exact (by decide : CWE.UnicodeStringLength.Observation.violated (⟨"界", 3, .utf8Bytes⟩ : CWE.UnicodeStringLength.Observation) ≠ true) ((CWE.UnicodeStringLength.Observation.violated_iff _ used).mpr h)

theorem string_length_unused_parent : (
open CWE CWE.UnicodeStringLength in ∀ o : Observation, ¬ IncorrectCalculation (o.model (fun _ _ => False)).calculation ()
) :=
CWE.UnicodeStringLength.Observation.unused_excludes_parent

theorem string_length_used_parent : (
open CWE in ∀ (m : StringLengthCalculation Nat String Int) (s : Nat), IncorrectMultibyteStringLength m s → (∀ r, m.calculation.produced s r → ¬ m.calculation.correct s r → ∃ u, m.calculation.consumed s r u) → IncorrectCalculation m.calculation s
) :=
by intro m s wrong used; exact CWE.incorrectStringLength_implies_incorrectCalculation wrong used

theorem case_135_to_682_refinement : (
open CWE in ∀ {Occurrence Text Result : Type}
  {m : StringLengthCalculation Occurrence Text Result} {site : Occurrence},
  IncorrectMultibyteStringLength m site →
    (∀ (result : Result),
        m.calculation.produced site result →
          ¬m.calculation.correct site result → ∃ use, m.calculation.consumed site result use) →
      IncorrectCalculation m.calculation site
) :=
@CWE.incorrectStringLength_implies_incorrectCalculation

end VulnologyTests.Proofs.MultibyteStringLength
