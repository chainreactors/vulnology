import Vulnology.CWE.WindowsDeviceName

namespace VulnologyTests.Proofs.WindowsDeviceName

theorem case_67_to_66 : (
open CWE in ∀ {O N D R H : Type} {m : WindowsDeviceName O N D R H} {o : O}, ImproperHandlingOfWindowsDeviceNames m o → ImproperHandlingOfFileNamesThatIdentifyVirtualResources m.toVirtualFileName o
) :=
@CWE.WindowsDeviceName.to_virtual

theorem case_67_configured_virtual : (
open CWE in ∃ m : WindowsDeviceName Unit Unit Unit Unit Unit, ImproperHandlingOfFileNamesThatIdentifyVirtualResources m.toVirtualFileName () ∧ ¬ ImproperHandlingOfWindowsDeviceNames m ()
) :=
CWE.WindowsDeviceName.configured_virtual

theorem case_67_no_handling_evidence : (
open CWE in ∀ {O N D R H : Type} {m : WindowsDeviceName O N D R H} {o : O}, (∀ n h, ¬ m.observed o n h) → ¬ ImproperHandlingOfWindowsDeviceNames m o
) :=
@CWE.WindowsDeviceName.no_handling_evidence

theorem case_67_downstream_effect : (
open CWE in ∀ {O N D R H : Type} {m : WindowsDeviceName O N D R H} {o : O} {asRegular : Option H → Prop} {impact : N → R → Prop}, ImproperHandlingOfWindowsDeviceNames m o → (∀ n r h, m.toVirtualFileName.failure o n r h → asRegular h) → (∀ n r h, m.designatesDevice o n r → m.reference.resolves o n r → m.observed o n h → asRegular h → impact n r) → ∃ n r, m.constructedFromUser o n ∧ impact n r
) :=
@CWE.WindowsDeviceName.consequence

end VulnologyTests.Proofs.WindowsDeviceName
