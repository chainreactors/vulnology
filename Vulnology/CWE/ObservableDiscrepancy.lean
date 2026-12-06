import Vulnology.CWE.InformationExposure

/-! Relational observations of independently approved indistinguishable
conditions. Different inputs, a denied response, noise, or different labels
alone do not constitute a discrepancy. The same pair of actual observations
must distinguish the corresponding protected facts. Unknown authorization
never means unauthorized. Information may be a predicate/bit of internal state,
not necessarily an entire secret. -/
namespace CWE

structure ObservableDifference (Run Information Actor Observation : Type) where
  content : InformationContent Run Observation Information
  observation : Actor → Run → Option Observation
  intendedSame : Actor → Run → Run → Prop
  fact : Run → Information
  authorization : Actor → Information → Option Bool

abbrev ObservableDifference.Pair
    (m : ObservableDifference Run Information Actor Observation) (actor : Actor) (left right : Run) : Prop :=
  m.content.inScope left ∧ m.content.inScope right ∧ m.intendedSame actor left right ∧
  m.fact left ≠ m.fact right ∧
  ∃ first second, m.observation actor left = some first ∧ m.observation actor right = some second ∧
    m.content.produced left first ∧ m.content.produced right second ∧
    m.content.contains first (m.fact left) ∧ m.content.contains second (m.fact right) ∧ first ≠ second

abbrev ObservableDifference.Unauthorized
    (m : ObservableDifference Run Information Actor Observation) (actor : Actor) (left right : Run) : Prop :=
  m.authorization actor (m.fact left) = some false ∧ m.authorization actor (m.fact right) = some false

/-- CWE-203. Both conditions and their actual observations are witnessed. -/
abbrev ObservableDiscrepancy (m : ObservableDifference Run Information Actor Observation) : Prop :=
  ∃ actor left right, m.Pair actor left right ∧ m.Unauthorized actor left right

def ObservableDifference.exposure
    (m : ObservableDifference Run Information Actor Observation) : InformationExposure Run Observation Information Actor where
  content := m.content
  obtainable := fun run artifact actor information =>
    m.observation actor run = some artifact ∧ m.content.contains artifact information
  authorization := m.authorization

/-- Taxonomy does not manufacture confidentiality evidence. The same observed
fact additionally needs independently approved sensitivity to establish 200. -/
theorem discrepancy_exposes_sensitive_fact
    {m : ObservableDifference Run Information Actor Observation}
    (discrepancy : ObservableDiscrepancy m)
    (sensitive : ∀ run, m.content.sensitive (m.fact run)) :
    ∃ run, ExposureOfSensitiveInformation m.exposure run := by
  rcases discrepancy with ⟨actor, left, right, pair, unauthorized⟩
  rcases pair with ⟨leftScope, _, _, _, first, second, firstActual, _, firstProduced, _, firstContains, _, _⟩
  exact ⟨left, first, m.fact left, actor,
    ⟨leftScope, firstProduced, firstContains, sensitive left⟩, ⟨firstActual, firstContains⟩, unauthorized.1⟩

theorem ObservableDifference.uniform_excludes_pair {d : ObservableDifference Run Information Actor Observation} {receiver : Actor} {a b : Run}
    (uniform : d.intendedSame receiver a b → d.observation receiver a = d.observation receiver b) :
    ¬ d.Pair receiver a b := by
  rintro ⟨_, _, comparable, _, left, right, first, second, _, _, _, _, distinct⟩
  have h := uniform comparable
  rw [first, second] at h
  exact distinct (Option.some.inj h)

theorem equal_observations_exclude_discrepancy
    {m : ObservableDifference Run Information Actor Observation}
    (uniform : ∀ actor left right, m.intendedSame actor left right →
      m.observation actor left = m.observation actor right) :
    ¬ ObservableDiscrepancy m := by
  rintro ⟨actor, left, right, pair, _⟩
  exact ObservableDifference.uniform_excludes_pair (uniform actor left right) pair

end CWE
