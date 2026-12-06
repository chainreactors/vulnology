import Vulnology.Mod.RuntimeErrorPublication

namespace VulnologyTests.Proofs.RuntimeErrorPublication

theorem case_536_to_211 : (
open CWE CWE.RuntimeErrorPublication in ∀ {O A I Op C P : Type} {m : Model O A I Op C P} {o p}, ServletRuntimeSensitiveError m o p → ExternalAt m o → ExternallyGeneratedSensitiveError m.provenance o
) :=
fun bad external => CWE.RuntimeErrorPublication.to_211 bad external

theorem case_536_without_211 : (
open CWE CWE.RuntimeErrorPublication in ServletRuntimeSensitiveError (ownPage .servlet).model () () ∧ ¬ ExternallyGeneratedSensitiveError (ownPage .servlet).model.provenance ()
) :=
CWE.RuntimeErrorPublication.application_can_report .servlet

theorem case_536_audience_policy : (
open CWE CWE.RuntimeErrorPublication in ∀ {O A I Op C P : Type} {m : Model O A I Op C P} {o p}, ServletRuntimeSensitiveError m o p → (∀ a i, m.provenance.insertion.content.SensitiveAt o a i → m.obtainable o a p i → m.authorization p i = some false) → ExposureOfSensitiveInformation m.exposure o
) :=
fun bad denied => CWE.RuntimeErrorPublication.to_200 bad denied

theorem case_536_authorized_recipient : (
open CWE CWE.RuntimeErrorPublication in let e := { ownPage .servlet with authorized := some true }; ServletRuntimeSensitiveError e.model () () ∧ ¬ ExposureOfSensitiveInformation e.model.exposure ()
) :=
CWE.RuntimeErrorPublication.operator_can_receive .servlet

theorem case_537_to_211 : (
open CWE CWE.RuntimeErrorPublication in ∀ {O A I Op C P : Type} {m : Model O A I Op C P} {o p}, JavaRuntimeSensitiveError m o p → ExternalAt m o → ExternallyGeneratedSensitiveError m.provenance o
) :=
fun bad external => CWE.RuntimeErrorPublication.to_211 bad external

theorem case_537_without_211 : (
open CWE CWE.RuntimeErrorPublication in JavaRuntimeSensitiveError (ownPage .javaRuntime).model () () ∧ ¬ ExternallyGeneratedSensitiveError (ownPage .javaRuntime).model.provenance ()
) :=
CWE.RuntimeErrorPublication.application_can_report .javaRuntime

theorem case_537_audience_policy : (
open CWE CWE.RuntimeErrorPublication in ∀ {O A I Op C P : Type} {m : Model O A I Op C P} {o p}, JavaRuntimeSensitiveError m o p → (∀ a i, m.provenance.insertion.content.SensitiveAt o a i → m.obtainable o a p i → m.authorization p i = some false) → ExposureOfSensitiveInformation m.exposure o
) :=
fun bad denied => CWE.RuntimeErrorPublication.to_200 bad denied

theorem case_537_authorized_recipient : (
open CWE CWE.RuntimeErrorPublication in let e := { ownPage .javaRuntime with authorized := some true }; JavaRuntimeSensitiveError e.model () () ∧ ¬ ExposureOfSensitiveInformation e.model.exposure ()
) :=
CWE.RuntimeErrorPublication.operator_can_receive .javaRuntime

end VulnologyTests.Proofs.RuntimeErrorPublication
