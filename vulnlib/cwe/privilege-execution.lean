/-! Authority actually used for one operation, its independent sufficiency
requirements, and risk under the same operation context. Privileges form sets,
not scalar levels. Several incomparable minimal sufficient sets are allowed.
Risk is per approved threat; zero/nonzero and severity increases express new
weaknesses and amplified consequences. -/
namespace CWE

structure PrivilegeExecution (Event : Type u) (Privilege : Type v) (Threat : Type w) where
  inScope : Event → Prop
  executed : Event → Prop
  actual : Event → Privilege → Prop
  sufficient : Event → (Privilege → Prop) → Prop
  risk : Event → (Privilege → Prop) → Threat → Nat

abbrev PrivilegeExecution.MinimalSufficient
    (m : PrivilegeExecution Event Privilege Threat) (event : Event) (rights : Privilege → Prop) : Prop :=
  m.sufficient event rights ∧ ∀ candidate,
    (∀ privilege, candidate privilege → rights privilege) → m.sufficient event candidate →
      ∀ privilege, rights privilege → candidate privilege

abbrev PrivilegeExecution.StrictExcess
    (m : PrivilegeExecution Event Privilege Threat) (event : Event) (minimum : Privilege → Prop) : Prop :=
  (∀ privilege, minimum privilege → m.actual event privilege) ∧
    ∃ privilege, m.actual event privilege ∧ ¬ minimum privilege

end CWE
