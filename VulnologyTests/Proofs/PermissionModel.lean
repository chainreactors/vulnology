import Vulnology.CWE.PermissionModel

namespace VulnologyTests.Proofs.PermissionModel

theorem case_276_assignment_on_noncritical_target : (
open CWE in ∀ {E A R X : Type} (m : InstallationPermissions E A R X) (rw : X → Prop) (e : E), IncorrectDefaultPermissions m e → IncorrectDefaultPermissions m e ∧ ¬ IncorrectCriticalResourcePermissions ⟨m.assignment, fun _ => False, rw⟩ e
) :=
fun _ _ _ bad => ⟨bad, fun parent => parent.2.2.1⟩

theorem case_276_to_732_same_event : (
open CWE in ∀ {E A R X : Type} (m : InstallationPermissions E A R X) (critical : R → Prop) (rw : X → Prop) (e : E), critical (m.assignment.target e) → (∀ x, m.modifies x → rw x) → IncorrectDefaultPermissions m e → IncorrectCriticalResourcePermissions ⟨m.assignment, critical, rw⟩ e
) :=
open CWE in fun _ _ _ _ critical rw bad => by
  obtain ⟨scope, occurred, _, _, x, modifies, all, a, denied⟩ := bad
  exact ⟨scope, occurred, critical, a, x, rw x modifies, all a, denied⟩

theorem case_277_assignment_on_noncritical_target : (
open CWE in ∀ {E A R X : Type} (m : InheritedPermissions E A R X) (rw : X → Prop) (e : E), InsecureInheritedPermissions m e → InsecureInheritedPermissions m e ∧ ¬ IncorrectCriticalResourcePermissions ⟨m.assignment, fun _ => False, rw⟩ e
) :=
fun _ _ _ bad => ⟨bad, fun parent => parent.2.2.1⟩

theorem case_277_to_732_same_event : (
open CWE in ∀ {E A R X : Type} (m : InheritedPermissions E A R X) (critical : R → Prop) (rw : X → Prop) (e : E), critical (m.assignment.target e) → (∀ a x, m.propagated e a x → rw x) → InsecureInheritedPermissions m e → IncorrectCriticalResourcePermissions ⟨m.assignment, critical, rw⟩ e
) :=
open CWE in fun _ _ _ _ critical rw bad => by
  obtain ⟨scope, occurred, _, _, a, x, _, propagated, grant⟩ := bad
  exact ⟨scope, occurred, critical, a, x, rw a x propagated, grant⟩

theorem case_278_assignment_on_noncritical_target : (
open CWE in ∀ {E A R X : Type} (m : InheritedPermissions E A R X) (rw : X → Prop) (e : E), InsecurePreservedInheritedPermissions m e → InsecurePreservedInheritedPermissions m e ∧ ¬ IncorrectCriticalResourcePermissions ⟨m.assignment, fun _ => False, rw⟩ e
) :=
fun _ _ _ bad => ⟨bad, fun parent => parent.2.2.1⟩

theorem case_278_to_732_same_event : (
open CWE in ∀ {E A R X : Type} (m : InheritedPermissions E A R X) (critical : R → Prop) (rw : X → Prop) (e : E), critical (m.assignment.target e) → (∀ a x, m.propagated e a x → rw x) → InsecurePreservedInheritedPermissions m e → IncorrectCriticalResourcePermissions ⟨m.assignment, critical, rw⟩ e
) :=
open CWE in fun _ _ _ _ critical rw bad => by
  obtain ⟨scope, occurred, _, _, a, x, _, propagated, grant⟩ := bad
  exact ⟨scope, occurred, critical, a, x, rw a x propagated, grant⟩

theorem case_279_to_732_same_event : (
open CWE in ∀ {E A R X : Type} (m : RuntimePermissions E A R X) (critical : R → Prop) (rw : X → Prop) (e : E),
 critical (m.assignment.target e) →
 (∀ a x, m.userPolicy e a x → m.assignment.actual e a (m.assignment.target e) x) →
 (∀ a x, m.assignment.intended e a (m.assignment.target e) x → m.userPolicy e a x) →
 (∀ a x, m.assignment.actual e a (m.assignment.target e) x → ¬ m.userPolicy e a x → rw x) →
 IncorrectExecutionAssignedPermissions m e → IncorrectCriticalResourcePermissions ⟨m.assignment, critical, rw⟩ e
) :=
open CWE in fun m _ _ e critical kept alignment access bad => by
  obtain ⟨scope, happened, _, _, a, x, mismatch⟩ := bad
  have actual : m.assignment.actual e a (m.assignment.target e) x := Classical.byContradiction fun h =>
    mismatch ⟨fun granted => False.elim (h granted), kept a x⟩
  have extra : ¬ m.userPolicy e a x := fun intended => mismatch ⟨fun _ => intended, kept a x⟩
  exact ⟨scope, happened, critical, a, x, access a x actual extra, actual, fun intended => extra (alignment a x intended)⟩

theorem case_281_to_732_same_event : (
open CWE in ∀ {E A R X : Type} (m : PermissionPreservation E A R X) (critical : R → Prop) (rw : X → Prop) (e : E),
 critical (m.assignment.target e) →
 (∀ a x, m.Expected e a x → m.assignment.actual e a (m.assignment.target e) x) →
 (∀ a x, m.assignment.intended e a (m.assignment.target e) x → m.Expected e a x) →
 (∀ a x, m.assignment.actual e a (m.assignment.target e) x → ¬ m.Expected e a x → rw x) →
 ImproperPermissionPreservation m e → IncorrectCriticalResourcePermissions ⟨m.assignment, critical, rw⟩ e
) :=
open CWE in fun m _ _ e critical kept alignment access bad => by
  obtain ⟨scope, happened, _, a, x, mismatch⟩ := bad
  have actual : m.assignment.actual e a (m.assignment.target e) x := Classical.byContradiction fun h =>
    mismatch ⟨fun granted => False.elim (h granted), kept a x⟩
  have extra : ¬ m.Expected e a x := fun intended => mismatch ⟨fun _ => intended, kept a x⟩
  exact ⟨scope, happened, critical, a, x, access a x actual extra, actual, fun intended => extra (alignment a x intended)⟩

end VulnologyTests.Proofs.PermissionModel
