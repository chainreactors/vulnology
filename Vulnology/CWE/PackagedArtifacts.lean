import Vulnology.Theories.Material
import Vulnology.CWE.FileAccessModel

namespace CWE.PackagedArtifacts

inductive Kind where | repository | coreDump | accessList
  deriving DecidableEq, BEq, Lean.FromJson

structure Model (O Item Container Actor : Type) where
  placement : ContainerPlacement O Item Container Actor
  repository : O → Item → Prop
  coreDump : O → Item → Prop
  productGenerated : O → Item → Prop
  accessListFile : O → Item → Prop

def Model.qualifies (m : Model O I C A) (k : Kind) (o : O) (i : I) : Prop :=
  match k with
  | .repository => m.repository o i
  | .coreDump => m.coreDump o i ∧ m.productGenerated o i
  | .accessList => m.accessListFile o i

def exposed (k : Kind) (m : Model O I C A) (o : O) : Prop :=
  ∃ i c a, m.qualifies k o i ∧ m.placement.ExposedAt o i c a

theorem to_552 {k} {m : Model O I C A} {o} {files : FileAccess O C A} (bad : exposed k m o)
    (aligned : ∀ i c a, m.qualifies k o i → m.placement.ExposedAt o i c a →
      files.fileOrDirectory c ∧ (m.placement.accessible o c a → files.accessible o c a) ∧
      (m.placement.authorization o a c = some false → files.authorization a c = some false)) :
    FilesOrDirectoriesAccessibleToUnauthorizedActors files o := by
  obtain ⟨i,c,a,qualified,actual⟩ := bad
  obtain ⟨kind,access,intent⟩ := aligned i c a qualified actual
  exact ContainerPlacement.to_552 actual kind access intent

end CWE.PackagedArtifacts

namespace CWE
abbrev ExposureOfVersionControlRepository (m : PackagedArtifacts.Model O I C A) (o : O) := PackagedArtifacts.exposed .repository m o
abbrev ExposureOfCoreDumpFile (m : PackagedArtifacts.Model O I C A) (o : O) := PackagedArtifacts.exposed .coreDump m o
abbrev ExposureOfAccessControlListFile (m : PackagedArtifacts.Model O I C A) (o : O) := PackagedArtifacts.exposed .accessList m o
end CWE
