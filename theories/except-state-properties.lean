/-! Proof rules for the standard error transformer over retained state. These
rules inspect the existing action; they introduce no command language, runner,
replacement evaluator, error conversion or rollback operation. -/
namespace ExceptState

/-- Factor a compiler-distributed continuation without choosing or copying it.
This is ordinary function/if congruence over the original action. -/
theorem if_bind {Error State Value Another : Type}
    (condition : Prop) [Decidable condition]
    (positive negative : ExceptT Error (StateM State) Value)
    (continuation : Value → ExceptT Error (StateM State) Another) :
    (if condition then positive >>= continuation else negative >>= continuation) =
      ((if condition then positive else negative) >>= continuation) := by
  exact (apply_ite
    (fun operation : ExceptT Error (StateM State) Value => operation >>= continuation)
    condition positive negative).symm

theorem run_bind {Error State Value Another : Type}
    (operation : ExceptT Error (StateM State) Value)
    (continuation : Value → ExceptT Error (StateM State) Another) (before : State) :
    StateT.run (ExceptT.run (operation >>= continuation)) before =
      (let (result, middle) := StateT.run (ExceptT.run operation) before
       match result with
       | .error reason => ((Except.error reason : Except Error Another), middle)
       | .ok value => StateT.run (ExceptT.run (continuation value)) middle) := by
  change StateT.bind operation (ExceptT.bindCont continuation) before = _
  simp only [StateT.run, ExceptT.run]
  unfold StateT.bind
  cases actual : operation before with
  | mk result middle => cases result <;> rfl

/-- A success-only postcondition. A failed action may retain diagnostics that
do not satisfy the successful invariant; its result and state are untouched. -/
def SuccessPreserves {Error State Value : Type} (invariant : State → Prop)
    (operation : ExceptT Error (StateM State) Value) : Prop :=
  ∀ before, invariant before → ∀ value after,
    StateT.run (ExceptT.run operation) before = (.ok value, after) → invariant after

theorem success_pure {Error State Value : Type} (invariant : State → Prop) (value : Value) :
    SuccessPreserves invariant (pure value : ExceptT Error (StateM State) Value) := by
  intro before valid result after actual
  cases actual
  exact valid

theorem success_get {Error State : Type} (invariant : State → Prop) :
    SuccessPreserves invariant (get : ExceptT Error (StateM State) State) := by
  intro before valid result after actual
  cases actual
  exact valid

theorem success_lift {Error State Value : Type} (invariant : State → Prop)
    (value : Except Error Value) :
    SuccessPreserves invariant (liftExcept value : ExceptT Error (StateM State) Value) := by
  intro before valid result after actual
  cases value with
  | error reason => cases actual
  | ok value =>
      cases actual
      exact valid

theorem success_throw {Error State Value : Type} (invariant : State → Prop) (reason : Error) :
    SuccessPreserves invariant (throw reason : ExceptT Error (StateM State) Value) := by
  intro before valid result after actual
  cases actual

theorem success_modify {Error State : Type} (invariant : State → Prop) (update : State → State)
    (preserves : ∀ before, invariant before → invariant (update before)) :
    SuccessPreserves invariant (modify update : ExceptT Error (StateM State) Unit) := by
  intro before valid result after actual
  cases actual
  exact preserves before valid

theorem success_bind {Error State Value Another : Type} (invariant : State → Prop)
    (operation : ExceptT Error (StateM State) Value)
    (continuation : Value → ExceptT Error (StateM State) Another)
    (first : SuccessPreserves invariant operation)
    (second : ∀ value, SuccessPreserves invariant (continuation value)) :
    SuccessPreserves invariant (operation >>= continuation) := by
  intro before valid output after actual
  rw [run_bind] at actual
  cases firstRun : StateT.run (ExceptT.run operation) before with
  | mk result middle =>
      rw [firstRun] at actual
      cases result with
      | error reason => cases actual
      | ok value => exact second value middle (first before valid value middle firstRun) output after actual

theorem success_forM {Error State Item : Type} (invariant : State → Prop)
    (entries : List Item) (operation : Item → ExceptT Error (StateM State) PUnit)
    (each : ∀ item, SuccessPreserves invariant (operation item)) :
    SuccessPreserves invariant (entries.forM operation) := by
  induction entries with
  | nil => exact success_pure invariant PUnit.unit
  | cons head tail ih =>
      exact success_bind invariant (operation head) (fun _ => tail.forM operation)
        (each head) (fun _ => ih)

theorem success_if {Error State : Type} (invariant : State → Prop) (condition : Bool)
    (operation : ExceptT Error (StateM State) Unit)
    (checked : SuccessPreserves invariant operation) :
    SuccessPreserves invariant (if condition then operation else pure ()) := by
  cases condition with
  | false => exact success_pure invariant PUnit.unit
  | true => exact checked

/-- The actual bind carries the first typed failure and the complete latest
state. A success-only assertion never changes this failure behavior. -/
theorem failure_stops_bind {Error State Value Another : Type}
    (operation : ExceptT Error (StateM State) Value)
    (continuation : Value → ExceptT Error (StateM State) Another)
    (before after : State) (reason : Error)
    (actual : StateT.run (ExceptT.run operation) before = (.error reason, after)) :
    StateT.run (ExceptT.run (operation >>= continuation)) before = (.error reason, after) := by
  rw [run_bind, actual]

/-- Exact primitive equations leave all original values, errors and state
unchanged. They are used explicitly, without global simplifier defaults. -/
theorem run_pure {Error State Value : Type} (value : Value) (before : State) :
    StateT.run (ExceptT.run (pure value : ExceptT Error (StateM State) Value)) before =
      (.ok value, before) := by
  rfl

theorem run_get {Error State : Type} (before : State) :
    StateT.run (ExceptT.run (get : ExceptT Error (StateM State) State)) before =
      (.ok before, before) := by
  rfl

theorem run_lift {Error State Value : Type} (value : Except Error Value) (before : State) :
    StateT.run (ExceptT.run (liftExcept value : ExceptT Error (StateM State) Value)) before =
      (value, before) := by
  cases value <;> rfl

theorem run_throw {Error State Value : Type} (reason : Error) (before : State) :
    StateT.run (ExceptT.run (throw reason : ExceptT Error (StateM State) Value)) before =
      (.error reason, before) := by
  rfl

/-- A successful first action exposes its exact original continuation state.
The continuation's final result may still be an error. -/
theorem continue_after_success {Error State Value Another : Type}
    (operation : ExceptT Error (StateM State) Value)
    (continuation : Value → ExceptT Error (StateM State) Another)
    (before middle : State) (value : Value)
    (actual : StateT.run (ExceptT.run operation) before = (.ok value, middle)) :
    StateT.run (ExceptT.run (operation >>= continuation)) before =
      StateT.run (ExceptT.run (continuation value)) middle := by
  rw [run_bind, actual]

end ExceptState
