import Vulnology.CWE.WsdlMetadata

namespace VulnologyTests.Proofs.WsdlMetadata

theorem case_651_occurrence : (
open CWE CWE.WSDL in ∀ {R D F A O : Type} {m : Contract R D F A O} {r d f a k}, ExposureOfWSDLFileContainingSensitiveInformation m r d f a k ↔ m.wsdl d ∧ m.describes d f k ∧ m.files.content.SensitiveAt r d f ∧ m.readable r d a f ∧ m.files.informationAuthorization a f = some false
) :=
Iff.rfl

theorem case_651_decision : (
open CWE CWE.WSDL in ∀ (k : MetadataKind) (read sensitive : Bool) (approval : Option Bool), ExposureOfWSDLFileContainingSensitiveInformation (observed k read sensitive approval) () () () () k ↔ sensitive = true ∧ read = true ∧ approval = some false
) :=
CWE.WSDL.observed_decision

theorem case_651_restricted_parameter : (
open CWE CWE.WSDL in ExposureOfWSDLFileContainingSensitiveInformation (observed .inputPart true true (some false)) () () () () .inputPart
) :=
(CWE.WSDL.observed_decision .inputPart true true (some false)).mpr (by decide)

theorem case_651_restricted_return : (
open CWE CWE.WSDL in ExposureOfWSDLFileContainingSensitiveInformation (observed .outputType true true (some false)) () () () () .outputType
) :=
(CWE.WSDL.observed_decision .outputType true true (some false)).mpr (by decide)

theorem case_651_public_name : (
open CWE CWE.WSDL in ¬ ExposureOfWSDLFileContainingSensitiveInformation (observed .operation true false (some false)) () () () () .operation
) :=
(not_congr (CWE.WSDL.observed_decision .operation true false (some false))).mpr (by decide)

theorem case_651_permitted_address : (
open CWE CWE.WSDL in ¬ ExposureOfWSDLFileContainingSensitiveInformation (observed .address true true (some true)) () () () () .address
) :=
(not_congr (CWE.WSDL.observed_decision .address true true (some true))).mpr (by decide)

theorem case_651_unreadable : (
open CWE CWE.WSDL in ¬ ExposureOfWSDLFileContainingSensitiveInformation (observed .service false true (some false)) () () () () .service
) :=
(not_congr (CWE.WSDL.observed_decision .service false true (some false))).mpr (by decide)

theorem case_651_unknown_reader_policy : (
open CWE CWE.WSDL in ¬ ExposureOfWSDLFileContainingSensitiveInformation (observed .documentation true true none) () () () () .documentation
) :=
(not_congr (CWE.WSDL.observed_decision .documentation true true none)).mpr (by decide)

theorem case_651_permitted : (
open CWE CWE.WSDL in ∀ {R D F A O : Type} {m : Contract R D F A O} {r d f a k}, m.files.informationAuthorization a f = some true → ¬ ExposureOfWSDLFileContainingSensitiveInformation m r d f a k
) :=
CWE.WSDL.permitted_field

theorem case_651_unknown : (
open CWE CWE.WSDL in ∀ {R D F A O : Type} {m : Contract R D F A O} {r d f a k}, m.files.informationAuthorization a f = none → ¬ ExposureOfWSDLFileContainingSensitiveInformation m r d f a k
) :=
CWE.WSDL.missing_decision

theorem case_651_blocked : (
open CWE CWE.WSDL in ∀ {R D F A O : Type} {m : Contract R D F A O} {r d f a k}, ¬ m.readable r d a f → ¬ ExposureOfWSDLFileContainingSensitiveInformation m r d f a k
) :=
CWE.WSDL.inaccessible_field

theorem case_651_public : (
open CWE CWE.WSDL in ∀ {R D F A O : Type} {m : Contract R D F A O} {r d f a k}, ¬ m.files.content.sensitive f → ¬ ExposureOfWSDLFileContainingSensitiveInformation m r d f a k
) :=
CWE.WSDL.public_field

theorem case_651_not_callable : (
open CWE CWE.WSDL in ∀ {R D F A O : Type} {m : Contract R D F A O} {r d f a k}, ∀ {o}, ExposureOfWSDLFileContainingSensitiveInformation m r d f a k → ¬ m.callable r a o → ExposureOfWSDLFileContainingSensitiveInformation m r d f a k ∧ ¬ m.OperationAvailable r d a o
) :=
CWE.WSDL.documentation_only

theorem case_651_to_538 : (
open CWE CWE.WSDL in ∀ {R D F A O : Type} {m : Contract R D F A O} {r d f a k}, ExposureOfWSDLFileContainingSensitiveInformation m r d f a k → m.files.placed r d → (m.readable r d a f → m.files.accessible r d a) → m.files.containerAuthorization a d = some true → SensitiveInformationInAccessibleFile m.files r
) :=
CWE.WSDL.descriptor_to_538

theorem case_651_without_538 : (
open CWE CWE.WSDL in ∀ {R D F A O : Type} {m : Contract R D F A O} {r d f a k}, ExposureOfWSDLFileContainingSensitiveInformation m r d f a k → (∀ file, ¬ m.files.placed r file) → ExposureOfWSDLFileContainingSensitiveInformation m r d f a k ∧ ¬ SensitiveInformationInAccessibleFile m.files r
) :=
CWE.WSDL.descriptor_without_538

end VulnologyTests.Proofs.WsdlMetadata
