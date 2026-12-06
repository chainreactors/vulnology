import Vulnology.CWE.AccessGranularityKey
import Vulnology.CWE.AccessGranularityParent

namespace CWE.GranularityExamples

abbrev split := AccessDistinction.pair false true
def singleSwitch (on : Bool) :=
  keyedAccessPair (fun _ : Bool => ()) false true (some (fun _ => on = true)) True True

theorem single_switch_lacks_resolution (on : Bool) :
    InsufficientAccessControlGranularity (singleSwitch on) split :=
  (keyed_access_pair_iff (fun _ : Bool => ()) false true (some (fun _ => on = true)) True True).mpr ⟨rfl, trivial, trivial, by decide, rfl⟩

theorem closed_switch_without_284 :
    InsufficientAccessControlGranularity (singleSwitch false) split ∧
    ∀ r, ¬ ImproperAccessControl ((singleSwitch false).access ⟨(), fun _ => false = true⟩
      (· = false) (fun _ => False)) r := by
  refine ⟨single_switch_lacks_resolution false, ?_⟩
  apply conformingControl_has_no_improperAccess
  · rintro r _ ⟨_, impossible, _⟩
    contradiction
  · intro r _ impossible
    contradiction

theorem open_switch_specifies_forbidden_access :
    InsufficientAccessControlGranularity (singleSwitch true) split ∧
    SpecificationFailure ((singleSwitch true).access ⟨(), fun _ => true = true⟩
      (· = false) (fun _ => False)) true :=
  ⟨single_switch_lacks_resolution true, Or.inr rfl, (by decide : true ≠ false), ⟨(), rfl, rfl⟩⟩

/-- Each layout singles out a different allowed request. In both layouts the
other one shares a switch with request 2. -/
def joint : AccessDistinction Nat := ⟨fun r => r = 0 ∨ r = 1, (· = 2)⟩
def layouts : AccessGranularity Nat Bool Bool where
  inScope r := r ≤ 2
  restrictsUntrustedAccess r := r = 2
  required d := d = joint
  installed := some ⟨false, fun _ => False⟩
  covers layout control r := control = decide (r = if layout then 1 else 0)

theorem separate_layouts_do_not_realize_joint_policy :
    (∀ r, joint.grant r → ∃ s, (AccessDistinction.pair r 2).RealizedBy (layouts.permits s)) ∧
    InsufficientAccessControlGranularity layouts joint := by
  constructor
  · rintro r (rfl | rfl)
    · refine ⟨⟨false, (· = true)⟩, AccessDistinction.pair_realized.mpr ⟨⟨true, rfl, rfl⟩, ?_⟩⟩
      rintro ⟨_, rfl, impossible⟩
      contradiction
    · refine ⟨⟨true, (· = true)⟩, AccessDistinction.pair_realized.mpr ⟨⟨true, rfl, rfl⟩, ?_⟩⟩
      rintro ⟨_, rfl, impossible⟩
      contradiction
  · refine ⟨rfl, rfl, ⟨⟨0, Or.inl rfl⟩, ⟨2, rfl⟩, fun _ h => h, ?_, ?_⟩,
      ⟨⟨false, fun _ => True⟩, fun r _ => ⟨decide (r = 0), trivial, rfl⟩⟩, ?_⟩
    · rintro r ((rfl | rfl) | rfl) <;> simp [layouts]
    · rintro r (rfl | rfl) <;> simp [joint]
    · rintro ⟨⟨layout, enabled⟩, grant, restrict⟩
      apply restrict 2 rfl
      cases layout with
      | false => exact grant 1 (Or.inr rfl)
      | true => exact grant 0 (Or.inl rfl)

end CWE.GranularityExamples
