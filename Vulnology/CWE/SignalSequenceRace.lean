import Vulnology.CWE.SignalRaceCodeView

namespace CWE.SignalRaceRuntime

private theorem delivered_in_scope {config : Config} {before event after handler signal invocation interrupted}
    (delivery : (execution config).delivers before event after handler signal invocation interrupted) :
    invocationScope config before after handler invocation config.scope := by
  obtain ⟨_, _, _, parent, entries⟩ := delivery
  cases frames : before.frames with
  | nil => simp [frames] at parent
  | cons frame rest =>
    simpa [invocationScope, entries, frames] using parent.symm

/-- Each source of an at-most-once requirement selects one counted subject for
both invocations. The delivery and action retain their positions in the history. -/
private theorem counted_subject_of_limit {config : Config} {handler operation}
    (limit : (codeView config).requiresAtMostOnce handler operation) :
    ∃ subject, (cardinality config).requiresAtMostOnce handler config.scope subject ∧
      ∀ {moves invocation}, SequenceOccurrence config moves handler invocation operation →
        ∃ signal interrupted, SignalCountedOccurrence (execution config) (cardinality config)
          handler signal invocation interrupted config.scope moves subject := by
  rcases limit with ⟨entryLimit, _⟩ | effectLimit
  · refine ⟨.handlerEntry, ⟨rfl, entryLimit⟩, ?_⟩
    rintro moves invocation ⟨earlier, between, later, before, event, entered, active, action, after,
      signal, interrupted, located, arrived, _, _⟩
    refine ⟨signal, interrupted, .entry (earlier := earlier)
      (later := between ++ [⟨active, action, after⟩] ++ later) ?_ arrived (delivered_in_scope arrived)⟩
    simpa only [List.append_assoc] using located
  · cases operation <;> try contradiction
    case onceEffect resource =>
      refine ⟨.effect resource, ⟨rfl, effectLimit⟩, ?_⟩
      rintro moves invocation ⟨earlier, between, later, before, event, entered, active, action, after,
        signal, interrupted, located, arrived, running, performed⟩
      exact ⟨signal, interrupted, .effect located arrived running ⟨rfl, performed⟩⟩

theorem limited_repetition_implies_cardinality {config : Config} {handler operation}
    (limit : (codeView config).requiresAtMostOnce handler operation)
    (repeated : canRepeatSequence config handler operation) :
    SignalCardinalityRace (execution config) (cardinality config) (initial config) := by
  obtain ⟨subject, limited, count⟩ := counted_subject_of_limit limit
  obtain ⟨moves, final, first, second, valid, distinct, occurrence₁, occurrence₂⟩ := repeated
  obtain ⟨signal₁, interrupted₁, firstCounted⟩ := count occurrence₁
  obtain ⟨signal₂, interrupted₂, secondCounted⟩ := count occurrence₂
  exact ⟨moves, final, handler, signal₁, signal₂, first, second, interrupted₁, interrupted₂,
    config.scope, subject, valid, trivial, trivial, limited, distinct, firstCounted, secondCounted⟩

/-- In this code view the repetition branch carries a feasible joint history.
Intrinsic unsafety alone supplies no such history. -/
theorem repetition_only_async_unsafe_implies_race {config : Config} {handler}
    (intrinsicallySafe : ∀ operation ∈ config.code handler, ¬ (codeView config).AsyncUnsafe operation)
    (unsafeBody : SignalHandlerAsyncUnsafe (codeView config) handler) :
    SignalHandlerRace (execution config) (timing config) (control config) (cardinality config) (initial config) := by
  obtain ⟨_, _, operation, member, intrinsic | ⟨limit, repeated⟩⟩ := unsafeBody
  · exact (intrinsicallySafe operation member intrinsic).elim
  · exact Or.inr (Or.inr (limited_repetition_implies_cardinality limit repeated))

end CWE.SignalRaceRuntime
