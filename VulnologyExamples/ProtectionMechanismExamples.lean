import Vulnology.CWE.ProtectionMechanism

namespace CWE.Protection

private def inventory (declared : Bool) : Protection Bool Bool Unit where
  required _ _ := True
  definedFor _ _ := declared = true
  applied _ path := path = true
  sufficient _ _ threat := threat = false

theorem no_design_for_class : ProtectionMechanismFailure (inventory false) true false :=
  missing trivial (by simp [inventory])

theorem partial_defense : ProtectionMechanismFailure (inventory true) true true ∧
    ¬ ProtectionMechanismFailure (inventory true) true false := by
  exact ⟨(insufficient trivial ⟨(), rfl, rfl⟩ (by simp [inventory])).2,
    effective (c := ()) rfl rfl rfl⟩

theorem skipped_path : ProtectionMechanismFailure (inventory true) false false ∧
    ¬ ProtectionMechanismFailure (inventory true) true false := by
  have gap := @ignored Bool Bool Unit (inventory true) false false () true trivial rfl rfl
    (by simp [inventory]) (by intro d h; exact (h (Subsingleton.elim d ())).elim)
  exact ⟨gap.2.2, effective (c := ()) rfl rfl rfl⟩

end CWE.Protection
