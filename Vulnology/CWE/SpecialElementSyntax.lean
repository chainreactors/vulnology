import Vulnology.Mod.SyntaxHandling
import Vulnology.Mod.SpecialElementCardinality
import Vulnology.Mod.SpecialElementConsistency
import Vulnology.Mod.SpecialElementValidity

/-! Explicit relationships to the structural handling class. Taxonomy edges
are not treated as implications: each bridge retains the same specification,
input, produced wire, interpretation and handling intent. -/
namespace CWE

def ObservedSpecialElements.validity
    (m : ObservedSpecialElements Input Wire Meaning Observation) (defect : Input → Observation → Prop) :
    SpecialElementValidity Input Wire Meaning where
  elements := m.elements
  invalidUse := fun input wire outcome => ∃ observation, m.observes input wire outcome observation ∧ defect input observation

theorem ObservedSpecialElements.invalidUse_iff
    (m : ObservedSpecialElements Input Wire Meaning Observation) (defect : Input → Observation → Prop) (input : Input) :
    ImproperInvalidSpecialElementHandling (m.validity defect) input ↔
      m.elements.externallyInfluenced input ∧ m.Failure defect input := by
  constructor
  · rintro ⟨scope, received, external, wire, outcome, changed, observation, observed, failed⟩
    exact ⟨external, scope, received, wire, outcome, observation, changed, observed, failed⟩
  · rintro ⟨external, scope, received, wire, outcome, observation, changed, observed, failed⟩
    exact ⟨scope, received, external, wire, outcome, changed, observation, observed, failed⟩

def ObservedSpecialElements.syntaxHandling
    (m : ObservedSpecialElements Input Wire Meaning Observation) (defect : Input → Observation → Prop) :
    SyntaxHandling Input Wire Meaning where
  flow := m.elements.flow
  received := m.elements.received
  wellFormed := fun input wire => ∀ outcome observation,
    m.elements.flow.interpret wire outcome → m.observes input wire outcome observation → ¬ defect input observation
  intended := m.elements.intended

theorem observedSpecialElementsFailure_implies_improperSyntacticStructureHandling
    {m : ObservedSpecialElements Input Wire Meaning Observation} {defect input}
    (h : m.Failure defect input) : ImproperSyntacticStructureHandling (m.syntaxHandling defect) input := by
  rcases h with ⟨scope, received, wire, outcome, observation, ⟨produced, _, interpreted, changed⟩, observed, failed⟩
  exact ⟨scope, received, wire, outcome, produced, interpreted,
    fun valid => valid outcome observation interpreted observed failed, changed⟩

def SpecialElementCardinality.missingSyntax (m : SpecialElementCardinality Input Wire Meaning) :
    SyntaxHandling Input Wire Meaning :=
  m.observed.syntaxHandling (fun input uses => (m.rule input).Missing uses)

def SpecialElementCardinality.additionalSyntax (m : SpecialElementCardinality Input Wire Meaning) :
    SyntaxHandling Input Wire Meaning :=
  m.observed.syntaxHandling (fun input uses => (m.rule input).Additional uses)

def SpecialElementConsistency.syntaxHandling (m : SpecialElementConsistency Input Wire Meaning Token) :
    SyntaxHandling Input Wire Meaning := m.observed.syntaxHandling m.Defect

def SpecialElementValidity.syntaxHandling (m : SpecialElementValidity Input Wire Meaning) :
    SyntaxHandling Input Wire Meaning where
  flow := m.elements.flow
  received := m.elements.received
  wellFormed := fun input wire => ∀ outcome, m.elements.flow.interpret wire outcome → ¬ m.invalidUse input wire outcome
  intended := m.elements.intended

theorem missingSpecialElementHandling_implies_improperSyntacticStructureHandling
    {m : SpecialElementCardinality Input Wire Meaning} {input}
    (h : ImproperMissingSpecialElementHandling m input) :
    ImproperSyntacticStructureHandling m.missingSyntax input :=
  observedSpecialElementsFailure_implies_improperSyntacticStructureHandling h

theorem additionalSpecialElementHandling_implies_improperSyntacticStructureHandling
    {m : SpecialElementCardinality Input Wire Meaning} {input}
    (h : ImproperAdditionalSpecialElementHandling m input) :
    ImproperSyntacticStructureHandling m.additionalSyntax input :=
  observedSpecialElementsFailure_implies_improperSyntacticStructureHandling h

theorem inconsistentSpecialElementHandling_implies_improperSyntacticStructureHandling
    {m : SpecialElementConsistency Input Wire Meaning Token} {input}
    (h : ImproperInconsistentSpecialElementHandling m input) :
    ImproperSyntacticStructureHandling m.syntaxHandling input :=
  observedSpecialElementsFailure_implies_improperSyntacticStructureHandling h

theorem invalidSpecialElementHandling_implies_improperSyntacticStructureHandling
    {m : SpecialElementValidity Input Wire Meaning} {input}
    (h : ImproperInvalidSpecialElementHandling m input) :
    ImproperSyntacticStructureHandling m.syntaxHandling input := by
  rcases h with ⟨scope, received, _, wire, outcome, ⟨produced, _, interpreted, changed⟩, invalid⟩
  exact ⟨scope, received, wire, outcome, produced, interpreted,
    fun valid => valid outcome interpreted invalid, changed⟩

end CWE
