import Vulnology.Theories.ExceptStateProperties

/-! All-outcome invariant rules for the standard error transformer over retained
state. The existing bind equation remains the execution boundary: these proof
rules preserve the final state of success and failure without changing either
result, adding a runner, or imposing approval on diagnostic records. -/
namespace ExceptState

/-- Every result retains an invariant state, including the state carried by a
failure. No condition is imposed on the returned value or original error. -/
def Preserves {Error State Value : Type} (invariant : State → Prop)
    (operation : ExceptT Error (StateM State) Value) : Prop :=
  ∀ before, invariant before →
    invariant (StateT.run (ExceptT.run operation) before).2

theorem preserves_pure {Error State Value : Type} (invariant : State → Prop)
    (value : Value) :
    Preserves invariant (pure value : ExceptT Error (StateM State) Value) := by
  intro before valid
  exact valid

theorem preserves_get {Error State : Type} (invariant : State → Prop) :
    Preserves invariant (get : ExceptT Error (StateM State) State) := by
  intro before valid
  exact valid

theorem preserves_lift {Error State Value : Type} (invariant : State → Prop)
    (value : Except Error Value) :
    Preserves invariant (liftExcept value : ExceptT Error (StateM State) Value) := by
  intro before valid
  cases value <;> exact valid

theorem preserves_throw {Error State Value : Type} (invariant : State → Prop)
    (reason : Error) :
    Preserves invariant (throw reason : ExceptT Error (StateM State) Value) := by
  intro before valid
  exact valid

theorem preserves_modify {Error State : Type} (invariant : State → Prop)
    (update : State → State)
    (preserves : ∀ before, invariant before → invariant (update before)) :
    Preserves invariant (modify update : ExceptT Error (StateM State) Unit) := by
  intro before valid
  exact preserves before valid

theorem preserves_bind {Error State Value Another : Type} (invariant : State → Prop)
    (operation : ExceptT Error (StateM State) Value)
    (continuation : Value → ExceptT Error (StateM State) Another)
    (first : Preserves invariant operation)
    (second : ∀ value, Preserves invariant (continuation value)) :
    Preserves invariant (operation >>= continuation) := by
  intro before valid
  rw [run_bind]
  cases actual : StateT.run (ExceptT.run operation) before with
  | mk result middle =>
      have retained := first before valid
      rw [actual] at retained
      cases result with
      | error reason => exact retained
      | ok value => exact second value middle retained

theorem preserves_forM {Error State Item : Type} (invariant : State → Prop)
    (entries : List Item) (operation : Item → ExceptT Error (StateM State) PUnit)
    (each : ∀ item, Preserves invariant (operation item)) :
    Preserves invariant (entries.forM operation) := by
  induction entries with
  | nil => exact preserves_pure invariant PUnit.unit
  | cons head tail ih =>
      exact preserves_bind invariant (operation head) (fun _ => tail.forM operation)
        (each head) (fun _ => ih)

theorem preserves_if {Error State : Type} (invariant : State → Prop)
    (condition : Bool) (operation : ExceptT Error (StateM State) Unit)
    (checked : Preserves invariant operation) :
    Preserves invariant (if condition then operation else pure ()) := by
  cases condition with
  | false => exact preserves_pure invariant PUnit.unit
  | true => exact checked

/-- An invariant of every retained state also holds after an actual successful
run. The existing success-only assertion is reused without a reverse claim. -/
theorem preserves_implies_success_preserves {Error State Value : Type}
    (invariant : State → Prop) (operation : ExceptT Error (StateM State) Value)
    (preserved : Preserves invariant operation) :
    SuccessPreserves invariant operation := by
  intro before valid value after actual
  have retained := preserved before valid
  rw [actual] at retained
  exact retained

/-- The original ordered map retains the invariant for every result, including
the state carried by the first failure. Returned values remain unconstrained. -/
theorem preserves_mapM {Error State Item Value : Type} (invariant : State → Prop)
    (entries : List Item) (operation : Item → ExceptT Error (StateM State) Value)
    (each : ∀ item, Preserves invariant (operation item)) :
    Preserves invariant (entries.mapM operation) := by
  induction entries with
  | nil => exact preserves_pure invariant []
  | cons head tail ih =>
      rw [List.mapM_cons]
      refine preserves_bind invariant (operation head) _ (each head) (fun value => ?_)
      exact preserves_bind invariant (tail.mapM operation) _ ih
        (fun values => preserves_pure invariant (value :: values))

end ExceptState
