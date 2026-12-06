import Vulnology.Mod.PackagedArtifacts

namespace VulnologyTests.Proofs.PackagedArtifacts

theorem case_527_to_552 : (
open CWE CWE.PackagedArtifacts in ∀ {O I C A : Type} {m : Model O I C A} {o} {files : FileAccess O C A}, ExposureOfVersionControlRepository m o → (∀ i c a, m.qualifies .repository o i → m.placement.ExposedAt o i c a → files.fileOrDirectory c ∧ (m.placement.accessible o c a → files.accessible o c a) ∧ (m.placement.authorization o a c = some false → files.authorization a c = some false)) → FilesOrDirectoriesAccessibleToUnauthorizedActors files o
) :=
by intros O I C A m o files bad aligned; exact CWE.PackagedArtifacts.to_552 bad aligned

theorem case_527_without_552 : (
open CWE CWE.PackagedArtifacts in ExposureOfVersionControlRepository (denied .repository).model () ∧ ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors allowedFile ()
) :=
CWE.PackagedArtifacts.different_authority .repository

theorem case_527_decision : (
open CWE CWE.PackagedArtifacts in ∀ v : Observation, ExposureOfVersionControlRepository v.model () ↔ v.kind = some Kind.repository ∧ (Kind.repository = .coreDump → v.productGenerated) ∧ v.stored ∧ v.available ∧ v.authorization = some false
) :=
fun v => CWE.PackagedArtifacts.Observation.decision v .repository

theorem case_528_to_552 : (
open CWE CWE.PackagedArtifacts in ∀ {O I C A : Type} {m : Model O I C A} {o} {files : FileAccess O C A}, ExposureOfCoreDumpFile m o → (∀ i c a, m.qualifies .coreDump o i → m.placement.ExposedAt o i c a → files.fileOrDirectory c ∧ (m.placement.accessible o c a → files.accessible o c a) ∧ (m.placement.authorization o a c = some false → files.authorization a c = some false)) → FilesOrDirectoriesAccessibleToUnauthorizedActors files o
) :=
by intros O I C A m o files bad aligned; exact CWE.PackagedArtifacts.to_552 bad aligned

theorem case_528_without_552 : (
open CWE CWE.PackagedArtifacts in ExposureOfCoreDumpFile (denied .coreDump).model () ∧ ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors allowedFile ()
) :=
CWE.PackagedArtifacts.different_authority .coreDump

theorem case_528_decision : (
open CWE CWE.PackagedArtifacts in ∀ v : Observation, ExposureOfCoreDumpFile v.model () ↔ v.kind = some Kind.coreDump ∧ (Kind.coreDump = .coreDump → v.productGenerated) ∧ v.stored ∧ v.available ∧ v.authorization = some false
) :=
fun v => CWE.PackagedArtifacts.Observation.decision v .coreDump

theorem case_528_imported_dump : (
open CWE CWE.PackagedArtifacts in ¬ ExposureOfCoreDumpFile ({ denied .coreDump with productGenerated := false }).model ()
) :=
CWE.PackagedArtifacts.imported_dump

theorem case_529_to_552 : (
open CWE CWE.PackagedArtifacts in ∀ {O I C A : Type} {m : Model O I C A} {o} {files : FileAccess O C A}, ExposureOfAccessControlListFile m o → (∀ i c a, m.qualifies .accessList o i → m.placement.ExposedAt o i c a → files.fileOrDirectory c ∧ (m.placement.accessible o c a → files.accessible o c a) ∧ (m.placement.authorization o a c = some false → files.authorization a c = some false)) → FilesOrDirectoriesAccessibleToUnauthorizedActors files o
) :=
by intros O I C A m o files bad aligned; exact CWE.PackagedArtifacts.to_552 bad aligned

theorem case_529_without_552 : (
open CWE CWE.PackagedArtifacts in ExposureOfAccessControlListFile (denied .accessList).model () ∧ ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors allowedFile ()
) :=
CWE.PackagedArtifacts.different_authority .accessList

theorem case_529_decision : (
open CWE CWE.PackagedArtifacts in ∀ v : Observation, ExposureOfAccessControlListFile v.model () ↔ v.kind = some Kind.accessList ∧ (Kind.accessList = .coreDump → v.productGenerated) ∧ v.stored ∧ v.available ∧ v.authorization = some false
) :=
fun v => CWE.PackagedArtifacts.Observation.decision v .accessList

end VulnologyTests.Proofs.PackagedArtifacts
