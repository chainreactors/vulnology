import Vulnology.CWE.ObservableDiscrepancyCore

/-! An unintended information path is evidenced by an attributed choice and
distinguishable observations at the same receiver. A disclosure decision about
the fact and a design decision about use of this path are independent. -/
namespace CWE.Channel

variable {Run Fact Actor View Path Cell : Type}

structure Use (Run Fact Actor View Path : Type) where
  difference : Path → ObservableDifference Run Fact Actor View
  /-- Independent design review of this use of the path by these endpoints.
  The pair fixes the public context and identifies the two facts at issue. -/
  intended : Path → Actor → Actor → Run → Run → Option Bool
  /-- The sender can cause either run through this path in the same external
  context. Merely observing a correlation does not establish this premise. -/
  controls : Path → Actor → Run → Run → Prop

abbrev Use.Transfer (m : Use Run Fact Actor View Path) (p : Path) (sender receiver : Actor) (a b : Run) : Prop :=
  m.intended p sender receiver a b = some false ∧ m.controls p sender a b ∧
    (m.difference p).Pair receiver a b

abbrev _root_.CWE.CovertChannel (m : Use Run Fact Actor View Path) : Prop :=
  ∃ p sender receiver a b, m.Transfer p sender receiver a b

theorem uniform_excludes_transfer {m : Use Run Fact Actor View Path} {p sender receiver a b}
    (uniform : (m.difference p).intendedSame receiver a b →
      (m.difference p).observation receiver a = (m.difference p).observation receiver b) :
    ¬ m.Transfer p sender receiver a b :=
  fun h => ObservableDifference.uniform_excludes_pair uniform h.2.2

theorem design_required {m : Use Run Fact Actor View Path} {p sender receiver a b}
    (h : m.intended p sender receiver a b ≠ some false) : ¬ m.Transfer p sender receiver a b :=
  fun t => h t.1

theorem sender_required {m : Use Run Fact Actor View Path} {p sender receiver a b}
    (h : ¬ m.controls p sender a b) : ¬ m.Transfer p sender receiver a b :=
  fun t => h t.2.1

/-- The receiver's ability to distinguish a pair, even with a known denied
permission, cannot establish the sender's influence or a design decision. -/
theorem from_pair {m : Use Run Fact Actor View Path} {p sender receiver a b}
    (pair : (m.difference p).Pair receiver a b)
    (design : m.intended p sender receiver a b = some false) (canChoose : m.controls p sender a b) :
    CovertChannel m := ⟨p, sender, receiver, a, b, design, canChoose, pair⟩

/-- CWE-385 includes observations of behavior over time, including rates and
intervals. Each reviewed observation must be tied to the same measured behavior
and the same information. Instrumentation units belong to the measurement. -/
structure Timing (Run Fact Actor View Path : Type) where
  use : Use Run Fact Actor View Path
  temporalView : Path → Run → Option View
  protectedFact : Fact → Prop

abbrev Timing.Temporal (m : Timing Run Fact Actor View Path) (p : Path) (receiver : Actor) (r : Run) : Prop :=
  m.protectedFact ((m.use.difference p).fact r) ∧
    ∃ v, m.temporalView p r = some v ∧ (m.use.difference p).observation receiver r = some v

abbrev _root_.CWE.CovertTimingChannel (m : Timing Run Fact Actor View Path) : Prop :=
  ∃ p sender receiver a b, m.use.Transfer p sender receiver a b ∧
    m.Temporal p receiver a ∧ m.Temporal p receiver b

theorem timing_to_channel {m : Timing Run Fact Actor View Path} (h : CovertTimingChannel m) :
    CovertChannel m.use := by
  obtain ⟨p, s, r, a, b, t, _⟩ := h
  exact ⟨p, s, r, a, b, t⟩

theorem no_temporal_view (m : Use Run Fact Actor View Path) (protectedFact : Fact → Prop) :
    ¬ CovertTimingChannel (⟨m, fun _ _ => none, protectedFact⟩ : Timing Run Fact Actor View Path) := by
  rintro ⟨_, _, _, _, _, _, ⟨_, _, h, _⟩, _⟩
  cases h

/-- When the measured observation is elapsed duration, reuse the completed-run
timing model. Its elapsed records still need the path's independent design
decision and the sender's ability to influence this very pair. -/
theorem from_elapsed {m : Timing Run Fact Actor View Path} {p sender receiver a b}
    (e : TimingDifference Run Fact Actor View)
    (same : e.difference = m.use.difference p)
    (pair : e.difference.Pair receiver a b)
    (design : m.use.intended p sender receiver a b = some false) (control : m.use.controls p sender a b)
    (records : ∀ r, e.completed r → e.difference.observation receiver r = some (e.elapsed r) ∧
      m.temporalView p r = some (e.elapsed r))
    (completed : e.completed a ∧ e.completed b)
    (security : ∀ r, e.securityRelevant (e.difference.fact r) → m.protectedFact ((m.use.difference p).fact r))
    (relevant : e.securityRelevant (e.difference.fact a) ∧ e.securityRelevant (e.difference.fact b)) :
    CovertTimingChannel m := by
  refine ⟨p, sender, receiver, a, b, ⟨design, control, same ▸ pair⟩, ?_, ?_⟩
  · exact ⟨security a relevant.1, _, (records a completed.1).2, same ▸ (records a completed.1).1⟩
  · exact ⟨security b relevant.2, _, (records b completed.2).2, same ▸ (records b completed.2).1⟩

/-- A read-from event identifies the write responsible for the value seen by
the receiver. The design review of the path is distinct from evidence that
this stored value was deliberately used to represent the corresponding fact. -/
structure Storage (Run Fact Actor View Path Cell : Type) where
  use : Use Run Fact Actor View Path
  readFrom : Path → Run → Actor → Actor → Cell → View → Prop
  representedOnPurpose : Path → Run → Actor → Cell → View → Fact → Prop

abbrev Storage.Stored (m : Storage Run Fact Actor View Path Cell) (p : Path) (sender receiver : Actor)
    (r : Run) (cell : Cell) : Prop :=
  ∃ v, (m.use.difference p).observation receiver r = some v ∧
    m.readFrom p r sender receiver cell v ∧ m.representedOnPurpose p r sender cell v ((m.use.difference p).fact r)

abbrev _root_.CWE.CovertStorageChannel (m : Storage Run Fact Actor View Path Cell) : Prop :=
  ∃ p sender receiver a b cell, sender ≠ receiver ∧ m.use.Transfer p sender receiver a b ∧
    m.Stored p sender receiver a cell ∧ m.Stored p sender receiver b cell

theorem storage_to_channel {m : Storage Run Fact Actor View Path Cell} (h : CovertStorageChannel m) :
    CovertChannel m.use := by
  obtain ⟨p, s, r, a, b, _, _, t, _⟩ := h
  exact ⟨p, s, r, a, b, t⟩

theorem no_deliberate_storage {m : Storage Run Fact Actor View Path Cell}
    (ordinary : ∀ p r s cell v f, ¬ m.representedOnPurpose p r s cell v f) :
    ¬ CovertStorageChannel m := by
  rintro ⟨p, s, _, a, _, cell, _, _, ⟨v, _, _, used⟩, _⟩
  exact ordinary p a s cell v _ used

theorem no_store_reads {m : Storage Run Fact Actor View Path Cell}
    (absent : ∀ p r s t cell v, ¬ m.readFrom p r s t cell v) : ¬ CovertStorageChannel m := by
  rintro ⟨p, s, t, a, _, cell, _, _, ⟨v, _, reads, _⟩, _⟩
  exact absent p a s t cell v reads

theorem without_storage (m : Use Run Fact Actor View Path) (h : CovertChannel m) :
    CovertChannel m ∧ ¬ CovertStorageChannel
      (⟨m, fun _ _ _ _ (_ : Cell) _ => False, fun _ _ _ _ _ _ => True⟩ : Storage Run Fact Actor View Path Cell) :=
  ⟨h, no_store_reads (fun _ _ _ _ _ _ absent => absent)⟩

theorem without_timing (m : Use Run Fact Actor View Path) (h : CovertChannel m) :
    CovertChannel m ∧ ¬ CovertTimingChannel (⟨m, fun _ _ => none, fun _ => True⟩ : Timing Run Fact Actor View Path) :=
  ⟨h, no_temporal_view m _⟩

end CWE.Channel
