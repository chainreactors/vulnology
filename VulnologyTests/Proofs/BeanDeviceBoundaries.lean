import Vulnology.CWE.BeanDeviceBoundaries

namespace VulnologyTests.Proofs.BeanDeviceBoundaries

theorem case_575_without_695 : (
open CWE CWE.BeanDevice in EJBUseOfAWTSwing display.model (display.spec false) display.use ∧ ¬ UseOfLowLevelFunctionality (display.spec false) (display.model.attempted .graphics)
) :=
CWE.BeanDevice.no_display_entry

theorem case_576_without_695 : (
open CWE CWE.BeanDevice in EJBUseOfJavaIO file.model (file.spec false) file.use ∧ ¬ UseOfLowLevelFunctionality (file.spec false) (file.model.attempted .fileSystem)
) :=
CWE.BeanDevice.no_file_entry

theorem case_575_no_display : (
open CWE CWE.BeanDevice in EJBUseOfAWTSwing display.model (display.spec false) display.use ∧ render false = .noAttachedDisplay
) :=
CWE.BeanDevice.attempt_with_no_display

theorem case_575_keyboard : (
open CWE CWE.BeanDevice in EJBUseOfAWTSwing keyboard.model (keyboard.spec false) keyboard.use
) :=
(CWE.BeanDevice.Observation.violation_iff ..).mpr (by decide)

theorem case_576_different_obligations : (
open CWE CWE.BeanDevice in let modern := { file with guideline := .core40 }; EJBUseOfJavaIO file.model (file.spec false) file.use ∧ modern.guideline.force modern.operation = .caution ∧ ¬ EJBUseOfJavaIO modern.model (modern.spec false) modern.use
) :=
CWE.BeanDevice.changed_obligation

theorem case_576_different_instances : (
open CWE CWE.BeanDevice in ∃ hosts : StorageObservation, EJBUseOfJavaIO file.model (file.spec false) file.use ∧ hosts.firstInstance.isSome ∧ hosts.secondInstance.isSome ∧ hosts.firstInstance ≠ hosts.secondInstance
) :=
CWE.BeanDevice.local_file_divergence

end VulnologyTests.Proofs.BeanDeviceBoundaries
