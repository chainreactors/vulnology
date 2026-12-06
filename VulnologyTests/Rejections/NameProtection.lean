import VulnologyTests.Assert
import Vulnology.CWE.NameProtection

namespace VulnologyTests.Rejections.NameProtection

-- name-parent-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.NameProtectionExamples in ParentCancellationBypass guarded "fake/../protected/secret"
) :=
CWE.NameProtectionExamples.parent_cancellation_bypasses

-- name-parent-internal-overclaim
expect_proof_error
example : (
open CWE CWE.NameProtectionExamples in ParentCancellationBypass (cancellationInput CWE.PathEquivalenceExamples.spellingGate false) "fake/../protected/secret"
) :=
CWE.NameProtectionExamples.parent_cancellation_bypasses

-- name-parent-public-overclaim
expect_proof_error
example : (
open CWE CWE.NameProtectionExamples in ParentCancellationBypass vulnerable "fake/../public/file"
) :=
CWE.NameProtectionExamples.parent_cancellation_bypasses

-- name-parent-disclosed-overclaim
expect_proof_error
example : (
open CWE CWE.PathEquivalenceExamples in PathEquivalenceDisclosure nonreading "fake/../protected/secret"
) :=
CWE.PathEquivalenceExamples.parent_cancellation_alias

-- name-short-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.ShortNameExamples in WindowsShortNameBypass guarded shortName
) :=
CWE.ShortNameExamples.assigned_short_name_bypasses

-- name-short-unassigned-overclaim
expect_proof_error
example : (
open CWE CWE.ShortNameExamples in WindowsShortNameBypass (input spellingGate true false) shortName
) :=
CWE.ShortNameExamples.assigned_short_name_bypasses

-- name-short-nonwindows-overclaim
expect_proof_error
example : (
open CWE CWE.ShortNameExamples in WindowsShortNameBypass (input spellingGate false true) shortName
) :=
CWE.ShortNameExamples.assigned_short_name_bypasses

-- name-short-guess-assignment-overclaim
expect_proof_error
example : (
open CWE CWE.ShortNameExamples in vulnerable.assigned shortName longName "SECRET~2.TXT" 0
) :=
by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- name-short-wrong-object-overclaim
expect_proof_error
example : (
open CWE CWE.ShortNameExamples in vulnerable.assigned shortName longName shortName 1
) :=
by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- name-short-disclosed-overclaim
expect_proof_error
example : (
open CWE CWE.ShortNameExamples in PathEquivalenceDisclosure (vulnerable.protection.withDisclosure (fun _ _ _ => False) (fun _ _ _ h => False.elim h)) shortName
) :=
CWE.ShortNameExamples.reading_short_name_lifts_to_41

end VulnologyTests.Rejections.NameProtection
