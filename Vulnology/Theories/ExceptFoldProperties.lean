/-! Reusable proof rules for the existing standard Except fold. Projection
commutation preserves the exact first error and successful output order;
success invariants add no replacement traversal or failure recovery. -/
namespace ExceptResult

theorem foldlM_preserves_projection {Error Left Right Item Observation : Type}
    (leftStep : Left → Item → Except Error Left)
    (rightStep : Right → Item → Except Error Right)
    (leftProjection : Left → Observation) (rightProjection : Right → Observation)
    (each : ∀ left right item, rightProjection right = leftProjection left →
      (rightStep right item).map rightProjection = (leftStep left item).map leftProjection)
    (items : List Item) (left : Left) (right : Right)
    (same : rightProjection right = leftProjection left) :
    (items.foldlM rightStep right).map rightProjection =
      (items.foldlM leftStep left).map leftProjection := by
  induction items generalizing left right with
  | nil =>
      simpa only [List.foldlM_nil, pure, Except.pure, Except.map] using
        congrArg (fun value => (Except.ok value : Except Error Observation)) same
  | cons item rest ih =>
      have next := each left right item same
      cases leftResult : leftStep left item with
      | error leftError =>
          cases rightResult : rightStep right item with
          | error rightError =>
              have errors : rightError = leftError := by
                simpa only [leftResult, rightResult, Except.map, Except.error.injEq] using next
              cases errors
              simp only [List.foldlM_cons, leftResult, rightResult, bind, Except.bind, Except.map]
          | ok nextRight =>
              simp only [leftResult, rightResult, Except.map] at next
              cases next
      | ok nextLeft =>
          cases rightResult : rightStep right item with
          | error rightError =>
              simp only [leftResult, rightResult, Except.map] at next
              cases next
          | ok nextRight =>
              have equal : rightProjection nextRight = leftProjection nextLeft := by
                simpa only [leftResult, rightResult, Except.map, Except.ok.injEq] using next
              simpa only [List.foldlM_cons, leftResult, rightResult, bind, Except.bind] using
                ih nextLeft nextRight equal

theorem foldlM_success_preserves {Error State Item : Type}
    (invariant : State → Prop) (step : State → Item → Except Error State)
    (each : ∀ before item, invariant before → ∀ after,
      step before item = .ok after → invariant after)
    (items : List Item) (before : State) (initial : invariant before) (after : State)
    (actual : items.foldlM step before = .ok after) : invariant after := by
  induction items generalizing before with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at actual
      subst after
      exact initial
  | cons item rest ih =>
      cases first : step before item with
      | error reason =>
          simp only [List.foldlM_cons, first, bind, Except.bind] at actual
          cases actual
      | ok middle =>
          apply ih middle (each before item initial middle first)
          simpa only [List.foldlM_cons, first, bind, Except.bind] using actual

end ExceptResult
