import Vulnology.Theories.ExceptStateProperties

/-! Ordered prefix rules for the original List.forM over retained state. The
standard bind equation and first-failure rule remain the execution boundary;
no replay, replacement traversal, rollback or error conversion is introduced. -/
namespace ExceptState

/-- A unit-accumulator loop that yields after every original action has the
same complete action as List.forM. Standard monad laws retain all state effects
and the first error; the loop is not treated as definitionally equal to forM. -/
theorem forIn_yield_eq_forM {Error State Item : Type}
    (entries : List Item) (operation : Item → ExceptT Error (StateM State) PUnit) :
    forIn entries PUnit.unit
      (fun item _ => operation item >>= fun _ => pure (ForInStep.yield PUnit.unit)) =
      entries.forM operation := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
      change forIn (head :: tail) PUnit.unit
        (fun item _ => operation item >>= fun _ => pure (ForInStep.yield PUnit.unit)) =
        (operation head >>= fun _ => tail.forM operation)
      simp only [List.forIn_cons, bind_assoc, pure_bind, ih]

theorem forM_cons_success_iff {Error State Item : Type}
    (operation : Item → ExceptT Error (StateM State) PUnit)
    (head : Item) (tail : List Item) (before after : State) :
    StateT.run (ExceptT.run ((head :: tail).forM operation)) before = (.ok (), after) ↔
      ∃ middle,
        StateT.run (ExceptT.run (operation head)) before = (.ok (), middle) ∧
        StateT.run (ExceptT.run (tail.forM operation)) middle = (.ok (), after) := by
  change StateT.run (ExceptT.run
    (operation head >>= fun _ => tail.forM operation)) before = (.ok (), after) ↔ _
  constructor
  · intro actual
    rw [run_bind] at actual
    cases firstRun : StateT.run (ExceptT.run (operation head)) before with
    | mk result middle =>
        rw [firstRun] at actual
        cases result with
        | error reason => cases actual
        | ok value =>
            cases value
            exact ⟨middle, rfl, actual⟩
  · rintro ⟨middle, firstRun, rest⟩
    rw [run_bind, firstRun]
    exact rest

theorem forM_cons_failure_iff {Error State Item : Type}
    (operation : Item → ExceptT Error (StateM State) PUnit)
    (head : Item) (tail : List Item) (before after : State) (reason : Error) :
    StateT.run (ExceptT.run ((head :: tail).forM operation)) before = (.error reason, after) ↔
      StateT.run (ExceptT.run (operation head)) before = (.error reason, after) ∨
      ∃ middle,
        StateT.run (ExceptT.run (operation head)) before = (.ok (), middle) ∧
        StateT.run (ExceptT.run (tail.forM operation)) middle = (.error reason, after) := by
  constructor
  · intro actual
    change StateT.run (ExceptT.run
      (operation head >>= fun _ => tail.forM operation)) before = (.error reason, after) at actual
    rw [run_bind] at actual
    cases firstRun : StateT.run (ExceptT.run (operation head)) before with
    | mk result middle =>
        rw [firstRun] at actual
        cases result with
        | error firstReason =>
            cases actual
            exact Or.inl rfl
        | ok value =>
            cases value
            exact Or.inr ⟨middle, rfl, actual⟩
  · rintro (firstFailed | ⟨middle, firstRun, rest⟩)
    · exact failure_stops_bind (operation head) (fun _ => tail.forM operation)
        before after reason firstFailed
    · change StateT.run (ExceptT.run
        (operation head >>= fun _ => tail.forM operation)) before = (.error reason, after)
      rw [run_bind, firstRun]
      exact rest

/-- The split is by an occurrence in the original ordered list. Repeated item
values need no uniqueness assumption. The failed item retains its full final
state and exact error; no action from the remaining suffix is required. -/
theorem forM_failure_iff_prefix {Error State Item : Type}
    (operation : Item → ExceptT Error (StateM State) PUnit)
    (entries : List Item) (before after : State) (reason : Error) :
    StateT.run (ExceptT.run (entries.forM operation)) before = (.error reason, after) ↔
      ∃ (checked : List Item) (failedItem : Item) (suffix : List Item) (middle : State),
        entries = checked ++ failedItem :: suffix ∧
        StateT.run (ExceptT.run (checked.forM operation)) before = (.ok (), middle) ∧
        StateT.run (ExceptT.run (operation failedItem)) middle = (.error reason, after) := by
  induction entries generalizing before with
  | nil =>
      constructor
      · intro actual
        cases actual
      · rintro ⟨checked, failedItem, suffix, middle, split, _, _⟩
        cases checked <;> cases split
  | cons head tail ih =>
      constructor
      · intro actual
        rcases (forM_cons_failure_iff operation head tail before after reason).mp actual with
          failed | ⟨next, firstRun, rest⟩
        · exact ⟨[], head, tail, before, rfl, rfl, failed⟩
        · obtain ⟨checked, failedItem, suffix, middle, split, prefixRun, failed⟩ :=
            (ih next).mp rest
          refine ⟨head :: checked, failedItem, suffix, middle, ?_, ?_, failed⟩
          · exact congrArg (List.cons head) split
          · exact (forM_cons_success_iff operation head checked before middle).mpr
              ⟨next, firstRun, prefixRun⟩
      · rintro ⟨checked, failedItem, suffix, middle, split, prefixRun, failed⟩
        cases checked with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at split
            rcases split with ⟨rfl, rfl⟩
            have same : before = middle := congrArg Prod.snd prefixRun
            subst middle
            exact (forM_cons_failure_iff operation head tail before after reason).mpr
              (Or.inl failed)
        | cons first checked =>
            simp only [List.cons_append, List.cons.injEq] at split
            rcases split with ⟨rfl, rfl⟩
            obtain ⟨next, firstRun, rest⟩ :=
              (forM_cons_success_iff operation head checked before middle).mp prefixRun
            apply (forM_cons_failure_iff operation head
              (checked ++ failedItem :: suffix) before after reason).mpr
            refine Or.inr ⟨next, firstRun, ?_⟩
            exact (ih next).mpr ⟨checked, failedItem, suffix, middle, rfl, rest, failed⟩

end ExceptState
