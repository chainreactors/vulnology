import Vulnology.CWE.InformationExposure

/-! Root containment is shared; FTP storage and unhandled web content retain
different contracts. The roots are independent host bindings. Sensitivity
and completed delivery are not premises of the official CWE-433 description. -/
namespace CWE

structure RootedFileStorage (Run Artifact Root : Type) where
  file : Artifact → Prop
  stored : Run → Artifact → Prop
  underRoot : Run → Root → Artifact → Prop

structure FtpRootInformation (Run Artifact Information Root : Type) where
  storage : RootedFileStorage Run Artifact Root
  content : InformationContent Run Artifact Information
  ftpRoot : Root
  insufficientAccessControl : Run → Artifact → Information → Prop

/-- CWE-220: potentially accessible sensitive storage, not a completed read. -/
abbrev SensitiveFileUnderFtpRoot
    (m : FtpRootInformation Run Artifact Information Root) (run : Run) : Prop :=
  ∃ artifact information, m.storage.file artifact ∧
    m.content.SensitiveAt run artifact information ∧ m.storage.stored run artifact ∧
    m.storage.underRoot run m.ftpRoot artifact ∧
    m.insufficientAccessControl run artifact information

structure UnparsedWebStorage (Run Artifact Root Extension : Type) where
  storage : RootedFileStorage Run Artifact Root
  webRoot : Root
  rawOrSupportingCode : Artifact → Prop
  extension : Artifact → Extension
  knownUnhandled : Run → Artifact → Extension → Prop

/-- CWE-433 requires positive known-unhandled evidence for the actual artifact
and parsed extension. An explicit deny default is not a specific handler. -/
abbrev UnparsedRawWebContentDelivery
    (m : UnparsedWebStorage Run Artifact Root Extension) (run : Run) : Prop :=
  ∃ artifact, m.storage.file artifact ∧ m.storage.stored run artifact ∧
    m.storage.underRoot run m.webRoot artifact ∧ m.rawOrSupportingCode artifact ∧
    m.knownUnhandled run artifact (m.extension artifact)

end CWE
