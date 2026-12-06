import Vulnology.CWE.VirtualFileName

namespace CWE

/-- The supplied value contributes to this constructed pathname. A component
designates this device in the namespace used for this occurrence. -/
structure WindowsDeviceName (O N D R H : Type) extends VirtualFileName O N D R H where
  constructedFromUser : O → N → Prop
  designatesDevice : O → N → R → Prop

def ImproperHandlingOfWindowsDeviceNames (m : WindowsDeviceName O N D R H) (o : O) : Prop :=
  ∃ n r h, m.constructedFromUser o n ∧ m.designatesDevice o n r ∧ m.toVirtualFileName.failure o n r h

theorem WindowsDeviceName.to_virtual {m : WindowsDeviceName O N D R H} {o : O}
    (bad : ImproperHandlingOfWindowsDeviceNames m o) :
    ImproperHandlingOfFileNamesThatIdentifyVirtualResources m.toVirtualFileName o := by
  obtain ⟨n,r,h,_,_,wrong⟩ := bad
  exact ⟨n,r,h,wrong⟩

theorem WindowsDeviceName.no_handling_evidence {m : WindowsDeviceName O N D R H} {o : O}
    (unknown : ∀ n h, ¬ m.observed o n h) : ¬ ImproperHandlingOfWindowsDeviceNames m o := by
  rintro ⟨n,r,h,_,_,_,_,_,_,observed,_⟩
  exact unknown n h observed

theorem WindowsDeviceName.configured_virtual :
    ∃ m : WindowsDeviceName Unit Unit Unit Unit Unit,
      ImproperHandlingOfFileNamesThatIdentifyVirtualResources m.toVirtualFileName () ∧
      ¬ ImproperHandlingOfWindowsDeviceNames m () := by
  let ref : ReferenceResolution Unit Unit Unit :=
    ⟨fun _ => True,fun _ _ => True,fun _ _ _ => True,fun _ _ => False,fun _ _ _ => False⟩
  let m : WindowsDeviceName Unit Unit Unit Unit Unit :=
    ⟨⟨ref,fun _ _ => (),fun _ _ _ _ => False,fun _ _ h => h = none,fun _ _ _ _ => False⟩,
      fun _ _ => False,fun _ _ _ => True⟩
  exact ⟨m,⟨(),(),none,trivial,trivial,trivial,id,rfl,id⟩,fun ⟨_,_,_,external,_,_⟩ => external⟩

/-- The catalogue's typical consequences require ordinary-file processing
and a downstream effect of that processing on this particular device. -/
theorem WindowsDeviceName.consequence {m : WindowsDeviceName O N D R H} {o : O}
    {asRegular : Option H → Prop} {impact : N → R → Prop}
    (bad : ImproperHandlingOfWindowsDeviceNames m o)
    (operation : ∀ n r h, m.toVirtualFileName.failure o n r h → asRegular h)
    (effect : ∀ n r h, m.designatesDevice o n r → m.reference.resolves o n r →
      m.observed o n h → asRegular h → impact n r) :
    ∃ n r, m.constructedFromUser o n ∧ impact n r := by
  obtain ⟨n,r,h,user,device,wrong⟩ := bad
  exact ⟨n,r,user,effect n r h device wrong.2.2.1 wrong.2.2.2.2.1 (operation n r h wrong)⟩

end CWE
