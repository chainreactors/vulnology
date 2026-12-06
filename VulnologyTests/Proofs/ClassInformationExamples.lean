import VulnologyExamples.ClassInformationExamples

namespace VulnologyTests.Proofs.ClassInformationExamples

theorem case_498_declaration : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in CloneableClassContainingSensitiveInformation (sample true true).model () ()
) :=
CWE.ClassInformation.Examples.present .cloning

theorem case_498_static_label : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in ¬ CloneableClassContainingSensitiveInformation (sample false false).model () ()
) :=
CWE.ClassInformation.Examples.static_label .cloning

theorem case_498_denied_provision : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in ExposureOfResourceToWrongSphere (declaration.exposure .cloning () provision (observed false)) false
) :=
CWE.ClassInformation.Examples.denied_provision .cloning

theorem case_498_without_668 : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in CloneableClassContainingSensitiveInformation declaration false () ∧ ¬ ExposureOfResourceToWrongSphere (declaration.exposure .cloning () provision (observed true)) false
) :=
CWE.ClassInformation.Examples.allowed_provision .cloning

theorem case_498_can_precede_200 : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in ExposureOfSensitiveInformation (declaration.laterExposure .cloning false () before transferPath (publication true)) true
) :=
CWE.ClassInformation.Examples.later_obtainable .cloning

theorem case_498_without_200 : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in CloneableClassContainingSensitiveInformation declaration false () ∧ ¬ ExposureOfSensitiveInformation (declaration.laterExposure .cloning false () before transferPath (publication false)) true
) :=
CWE.ClassInformation.Examples.later_unobtainable .cloning

theorem case_499_declaration : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in SerializableClassContainingSensitiveData (sample true true).model () ()
) :=
CWE.ClassInformation.Examples.present .serialization

theorem case_499_static_label : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in ¬ SerializableClassContainingSensitiveData (sample false false).model () ()
) :=
CWE.ClassInformation.Examples.static_label .serialization

theorem case_499_denied_provision : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in ExposureOfResourceToWrongSphere (declaration.exposure .serialization () provision (observed false)) false
) :=
CWE.ClassInformation.Examples.denied_provision .serialization

theorem case_499_without_668 : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in SerializableClassContainingSensitiveData declaration false () ∧ ¬ ExposureOfResourceToWrongSphere (declaration.exposure .serialization () provision (observed true)) false
) :=
CWE.ClassInformation.Examples.allowed_provision .serialization

theorem case_499_can_precede_200 : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in ExposureOfSensitiveInformation (declaration.laterExposure .serialization false () before transferPath (publication true)) true
) :=
CWE.ClassInformation.Examples.later_obtainable .serialization

theorem case_499_without_200 : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in SerializableClassContainingSensitiveData declaration false () ∧ ¬ ExposureOfSensitiveInformation (declaration.laterExposure .serialization false () before transferPath (publication false)) true
) :=
CWE.ClassInformation.Examples.later_unobtainable .serialization

theorem case_499_transient_label : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in (sample true false).finding .serialization ∧ (sample true false).sensitiveStreamField = false
) :=
CWE.ClassInformation.Examples.transient_label

theorem case_499_explicit_refusal : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in ¬ ({sample true true with denial := some true} : Observation).finding .serialization
) :=
CWE.ClassInformation.Examples.refused

theorem case_499_unknown_refusal : (
open CWE CWE.ClassInformation CWE.ClassInformation.Examples in ¬ ({sample true true with denial := none} : Observation).finding .serialization
) :=
CWE.ClassInformation.Examples.unknown_refusal

end VulnologyTests.Proofs.ClassInformationExamples
