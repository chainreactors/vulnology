namespace CWE

/-- The two sides of one independently required policy must be realizable
simultaneously. Requests may include an agent, an asset, an action and context. -/
structure AccessDistinction (Request : Type) where
  grant : Request → Prop
  restrict : Request → Prop

structure AccessSetting (Layout Control : Type) where
  layout : Layout
  enabled : Control → Prop

/-- Each control governs a set of accesses. Sets may overlap, and the product
may support more than one layout. Independently enabling any subset isolates
the resolution of these controls from table capacity and current grants. -/
structure AccessGranularity (Request Layout Control : Type) where
  inScope : Request → Prop
  restrictsUntrustedAccess : Request → Prop
  required : AccessDistinction Request → Prop
  installed : Option (AccessSetting Layout Control)
  covers : Layout → Control → Request → Prop

def AccessGranularity.permits (m : AccessGranularity R L C) (s : AccessSetting L C) (r : R) : Prop :=
  ∃ unit, s.enabled unit ∧ m.covers s.layout unit r

def AccessDistinction.Valid (d : AccessDistinction R) (m : AccessGranularity R L C) : Prop :=
  (∃ r, d.grant r) ∧ (∃ r, d.restrict r) ∧ (∀ r, d.restrict r → m.restrictsUntrustedAccess r) ∧
    (∀ r, d.grant r ∨ d.restrict r → m.inScope r) ∧ (∀ r, d.grant r → ¬ d.restrict r)

def AccessDistinction.RealizedBy (d : AccessDistinction R) (permits : R → Prop) : Prop :=
  (∀ r, d.grant r → permits r) ∧ (∀ r, d.restrict r → ¬ permits r)

def InsufficientAccessControlGranularity (m : AccessGranularity R L C) (d : AccessDistinction R) : Prop :=
  m.installed.isSome = true ∧ m.required d ∧ d.Valid m ∧
    (∃ s, ∀ r, d.grant r → m.permits s r) ∧ ¬ ∃ s, d.RealizedBy (m.permits s)

/-- For a fixed layout, selecting every control that avoids all restricted
accesses gives a separating policy exactly when each grant has such a control. -/
theorem layout_separates_iff (m : AccessGranularity R L C) (d : AccessDistinction R) (layout : L) :
    (∃ enabled, d.RealizedBy (m.permits ⟨layout, enabled⟩)) ↔
      ∀ r, d.grant r → ∃ unit, m.covers layout unit r ∧ ∀ t, d.restrict t → ¬ m.covers layout unit t := by
  constructor
  · rintro ⟨enabled, grant, restrict⟩ r allowed
    obtain ⟨unit, on, covers⟩ := grant r allowed
    exact ⟨unit, covers, fun t denied hit => restrict t denied ⟨unit, on, hit⟩⟩
  · intro separate
    refine ⟨fun unit => ∀ t, d.restrict t → ¬ m.covers layout unit t, ?_, ?_⟩
    · intro r allowed
      obtain ⟨unit, covers, safe⟩ := separate r allowed
      exact ⟨unit, safe, covers⟩
    · rintro t denied ⟨unit, safe, hit⟩
      exact safe t denied hit

def AccessDistinction.pair (grant restrict : R) : AccessDistinction R :=
  ⟨(· = grant), (· = restrict)⟩

theorem AccessDistinction.pair_realized {grant restrict : R} {permits : R → Prop} :
    (AccessDistinction.pair grant restrict).RealizedBy permits ↔ permits grant ∧ ¬ permits restrict := by
  constructor
  · exact fun ⟨left, right⟩ => ⟨left _ rfl, right _ rfl⟩
  · rintro ⟨left, right⟩
    exact ⟨fun _ eq => eq ▸ left, fun _ eq => eq ▸ right⟩

end CWE
