import Vulnology.CWE.BeanDeviceOperations

namespace VulnologyTests.Proofs.BeanDeviceOperations

theorem case_575_to_695 : (
open CWE CWE.BeanDevice in ∀ {C S T : Type} [DecidableEq C] [DecidableEq T] {m : BeanDevice.Model C S T} {spec : CodeUseSpecification.Model C S T} {use : ProhibitedCode.Use C S T}, EJBUseOfAWTSwing m spec use → use ∈ spec.uses → UseOfLowLevelFunctionality spec (m.attempted .graphics)
) :=
fun bad entry => CWE.BeanDevice.Model.to_695 bad entry

theorem case_576_to_695 : (
open CWE CWE.BeanDevice in ∀ {C S T : Type} [DecidableEq C] [DecidableEq T] {m : BeanDevice.Model C S T} {spec : CodeUseSpecification.Model C S T} {use : ProhibitedCode.Use C S T}, EJBUseOfJavaIO m spec use → use ∈ spec.uses → UseOfLowLevelFunctionality spec (m.attempted .fileSystem)
) :=
fun bad entry => CWE.BeanDevice.Model.to_695 bad entry

end VulnologyTests.Proofs.BeanDeviceOperations
