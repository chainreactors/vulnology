import Vulnology.CWE.SwitchControlProtocol
import Vulnology.CWE.ComparisonModel

namespace CWE.SwitchControlProtocol

structure DefaultFactorObservation (Entity Result Factor : Type) where
  outsideDefault : FactorComparison Request Entity Result Factor
  readInDefault : Request → Event → Factor → Prop

def DefaultFactorObservation.comparisonAt (observations : DefaultFactorObservation Entity Result Factor)
    (environment : Environment) (program : Program) : FactorComparison Request Entity Result Factor :=
  { observations.outsideDefault with
    comparison.reached := fun request => observations.outsideDefault.comparison.reached request ∧
      ∃ event, evaluate environment program request = .ran event
    examined := fun request factor => observations.outsideDefault.examined request factor ∨
      ∃ event, evaluate environment program request = .ran event ∧
        (staticModel program).hasDefault () ∧
        event.visited.any (fun branch => branch.label == .defaultCase) = true ∧
        observations.readInDefault request event factor }

theorem missingDefault_omits_a_required_factor_on_reached_dispatch :
    ∀ {Entity Result Factor : Type} {observations : DefaultFactorObservation Entity Result Factor}
      {environment : Environment} {program : Program} {request : Request}
      {event : Event} {factor : Factor} {result : Result},
    MissingDefaultCase (staticModel program) () →
    evaluate environment program request = .ran event →
    observations.outsideDefault.comparison.Performed request result →
    observations.outsideDefault.MultipleRequired request →
    observations.outsideDefault.required request factor →
    ¬ observations.outsideDefault.examined request factor →
    ComparisonWithMissingFactors (observations.comparisonAt environment program) request := by
  intro Entity Result Factor observations environment program request event factor result
    missing executed compared multiple required outside
  obtain ⟨_, _, _, _, noDefault⟩ := missing
  obtain ⟨scope, reached, returned⟩ := compared
  refine ⟨⟨result, scope, ⟨reached, event, executed⟩, returned⟩, multiple, factor, required, ?_⟩
  rintro (readElsewhere | ⟨_, _, defaultPresent, _⟩)
  · exact outside readElsewhere
  · exact noDefault defaultPresent

namespace DefaultFactorExamples

def observations (contextChecked : Bool) : DefaultFactorObservation (Nat × Nat) Bool Bool where
  outsideDefault := {
    comparison := {
      inScope := fun _ => True
      reached := fun request => request.selector.isSome = true
      left := fun request => (request.selector.getD 0, request.counter.getD 0)
      right := fun _ => (0, 0)
      result := fun request => request.selector.map (fun key =>
        if contextChecked then key == 0 && request.counter == some 0 else key == 0)
      securityRelevant := fun _ => True
      correct := fun _ left right result => result = decide (left = right) }
    required := fun _ _ => True
    permitted := fun _ _ => True
    examined := fun _ factor => factor = false ∨ contextChecked = true }
  readInDefault := fun _ _ factor => factor = true

end DefaultFactorExamples
end CWE.SwitchControlProtocol
