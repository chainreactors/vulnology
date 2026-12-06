import Vulnology.CWE.ReferenceChoice
import Vulnology.CWE.ExternallyControlledSetting

namespace CWE.SettingControl

abbrev reference (m : SettingControl S A C N) (s : S) (r : ReferenceResolution C N R) :=
  EffectiveChoice.asReference r (fun u => m.user u ∧ ¬ m.withinBoundary u s) (fun u => m.canSupply u s) (m.applied s)

/-- The changed setting must actually supply a name to this resolver. -/
theorem another_sphere {m : SettingControl S A C N} {s : S} (r : ReferenceResolution C N R)
    {u a b n x} (control : m.ControlAt s u a b) (scope : r.inScope b)
    (selected : m.applied s b = some n) (supplied : r.supplied b n)
    (resolved : r.resolves b n x) (used : r.uses b n x) (outside : ¬ r.intended b x) :
    ExternalControlOfSystemOrConfigurationSetting m s ∧
    ExternallyControlledReferenceToAnotherSphere (m.reference s r) b :=
  ⟨⟨u,a,b,control⟩, EffectiveChoice.used_outside ⟨control.2.1,control.2.2.1⟩ control.2.2.2
    scope selected supplied resolved used outside⟩

/-- One ordinary setting chooses a resource name. The second name selects an
out-of-sphere resource, while the first remains in the reviewed sphere. -/
theorem selected_name_crosses :
    ∃ (m : SettingControl Unit Unit Bool Bool) (r : ReferenceResolution Bool Bool Bool),
      ExternalControlOfSystemOrConfigurationSetting m () ∧
      ExternallyControlledReferenceToAnotherSphere (m.reference () r) true ∧
      ¬ ExternallyControlledReferenceToAnotherSphere (m.reference () r) false := by
  let m : SettingControl Unit Unit Bool Bool := ⟨fun _ => True, fun _ => True, fun _ _ => False,
    fun _ _ _ => True, fun _ c => some c⟩
  let actual (c n x : Bool) := c = n ∧ x = c
  let r : ReferenceResolution Bool Bool Bool :=
    ⟨fun _ => True, (· = ·), actual, fun _ x => x = false, actual⟩
  have change : m.ControlAt () () false true :=
    ⟨trivial,trivial,id,trivial,trivial,false,true,rfl,rfl,Bool.false_ne_true⟩
  obtain ⟨child,parent⟩ := another_sphere r change trivial rfl rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (Ne.symm Bool.false_ne_true)
  exact ⟨m,r,child,parent,ControlledReference.contained _ false (fun _ _ used => used.2)⟩

theorem local_value_boundary : ∃ (m : SettingControl Unit Unit Bool Bool) (r : ReferenceResolution Bool Bool Unit),
    ExternalControlOfSystemOrConfigurationSetting m () ∧
    ∀ c, ¬ ExternallyControlledReferenceToAnotherSphere (m.reference () r) c := by
  let m : SettingControl Unit Unit Bool Bool := ⟨fun _ => True,fun _ => True,fun _ _ => False,
    fun _ _ _ => True,fun _ c => some c⟩
  let r : ReferenceResolution Bool Bool Unit := ⟨fun _ => True,fun c n => c = n,fun _ _ _ => False,
    fun _ _ => True,fun _ _ _ => False⟩
  exact ⟨m,r,⟨(),false,true,trivial,trivial,id,trivial,trivial,false,true,rfl,rfl,Bool.false_ne_true⟩,
    fun c => ControlledReference.contained _ c (fun _ _ _ => trivial)⟩

end CWE.SettingControl
