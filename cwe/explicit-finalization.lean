namespace CWE

/-- Explicit invocations resolved to the finalizer, owned by this callable.
Runtime finalization and invocations owned by another callable are separate. -/
structure FinalizerCalls (Site : Type) where
  insideFinalizer : Bool
  explicitSites : List Site

def FinalizerCalls.externalSites (m : FinalizerCalls S) : List S :=
  if m.insideFinalizer then [] else m.explicitSites

def ExplicitCallToFinalize (m : FinalizerCalls S) : Prop :=
  m.insideFinalizer = false ∧ ∃ site, site ∈ m.explicitSites

theorem FinalizerCalls.external_iff (m : FinalizerCalls S) :
    m.externalSites ≠ [] ↔ ExplicitCallToFinalize m := by
  obtain ⟨inside, sites⟩ := m
  cases inside <;> cases sites <;> simp [externalSites, ExplicitCallToFinalize]

theorem FinalizerCalls.internal_call (site : S) :
    ¬ ExplicitCallToFinalize ⟨true, [site]⟩ := by simp [ExplicitCallToFinalize]

end CWE
