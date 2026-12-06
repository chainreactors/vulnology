import Vulnology.CWE.AmplificationParents

namespace CWE.AmplificationExamples

/-- A single abstract feasible performance and no clearance events. -/
def admission : OperationAdmission Unit Unit where
  performed _ _ := True
  legitimate _ := True
  expensive _ _ := True
  clearance _ _ _ := False
  order _ := ⟨fun _ _ => False, fun _ => id, fun h _ => h⟩

theorem early : EarlyAmplification admission :=
  ⟨(), (), trivial, trivial, trivial, fun ⟨_, h, _⟩ => h⟩

def output : ResourceImpact Unit := ⟨(), .produced, 3⟩

theorem early_with_equivalent_investment :
    EarlyAmplification admission ∧ ¬ AsymmetricResourceConsumption
      (ResourceExchange.metered ((), ()) output 2 3 True False) := by
  refine ⟨early, ?_⟩
  rw [ResourceExchange.metered_iff]
  simp [output]

/-- There is no second actual behavior to put in the wrong order. -/
def oneBehavior : ProductBehaviorOrder Unit Unit Unit where
  inScope _ := True
  feasible _ := True
  performed _ _ _ := True
  related _ _ _ := False
  order := admission.order
  correctOrder _ _ := True

theorem early_without_two_behaviors : EarlyAmplification admission ∧ ¬ IncorrectBehaviorOrder oneBehavior := by
  refine ⟨early, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, distinct, _⟩
  exact distinct rfl

/-- Both events occur in a complete sequential execution. The independently
approved order for this pair requires a completed clearance first. -/
def late : OperationAdmission Unit Nat where
  performed _ t := t = 0
  legitimate _ := True
  expensive _ _ := True
  clearance _ _ c := c = 1
  order _ := ⟨Nat.lt, Nat.lt_irrefl, Nat.lt_trans⟩

def lateOrder : ProductBehaviorOrder Unit Nat Bool where
  inScope _ := True
  feasible _ := True
  performed _ t verifier := t = (if verifier then 1 else 0)
  related _ work check := work = 0 ∧ check = 1
  order := late.order
  correctOrder _ before := before 1 0

theorem completed_late_clearance : EarlyAmplification late ∧ IncorrectBehaviorOrder lateOrder := by
  have early : EarlyAmplification late := by
    refine ⟨(), 0, rfl, trivial, trivial, ?_⟩
    exact fun ⟨c, _, prior⟩ => Nat.not_lt_zero c prior
  refine ⟨early, OperationAdmission.to_behavior_order (m := late) (fun _ _ _ => ⟨trivial,trivial⟩) ?_ early⟩
  intro i t h
  obtain rfl : t = 0 := h.1
  exact ⟨{ check := 1, effectBehavior := false, clearanceBehavior := true,
           distinct := by decide, effect := rfl, verified := rfl, related := ⟨rfl,rfl⟩,
           applies := rfl, aligned := id, required := fun _ ordered => ordered }⟩

/-- The produced quantity exceeds its allowance. The separate pool still
controls allocation and maintenance at every reachable state. -/
theorem output_with_controlled_pool (c : LimitedResourceControl S E Unit)
    (controlled : ∀ s, c.protocol.controlled s ()) :
    AsymmetricResourceConsumption (ResourceExchange.metered () output 2 1 True False) ∧
      ¬ ImproperLimitedResourceControl c := by
  constructor
  · rw [ResourceExchange.metered_iff]
    decide
  · rintro ⟨_,_,_,after,_,_,_,_,_,_,lost⟩
    exact lost (controlled after)

theorem authorization_covers_unpaid_output :
    ¬ AsymmetricResourceConsumption (ResourceExchange.metered () output 2 0 True True) := by
  rw [ResourceExchange.metered_iff]
  simp

theorem window_exceeds_individually_permitted_output :
    (¬ AsymmetricResourceConsumption (ResourceExchange.metered () output 5 1 True False)) ∧
    (∀ joint : Prop, AsymmetricResourceConsumption
      (ResourceExchange.window () () .produced [output,output] ResourceImpact.amount (fun _ => 1) 5 joint False) ↔ joint) := by
  constructor
  · rw [ResourceExchange.metered_iff]
    simp [output]
  · intro joint
    rw [ResourceExchange.window_iff]
    simp [output]

end CWE.AmplificationExamples
