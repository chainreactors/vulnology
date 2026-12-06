import Vulnology.Theories.Material
import Vulnology.CWE.EnvironmentValueComparison
import Vulnology.CWE.DataInitializerReport
import Vulnology.Theories.CheckedAssessment

namespace CWE.EnvironmentValueSource

open DataInitializerSource (Report Value)
open EnvironmentValueUse (Comparison Variation)

structure Approval where
  reportSha256 : String
  site : Nat
  first : String
  second : String
  variation : Option Variation
  parameter : Option Nat
  deriving Lean.FromJson

/-- The two names select actual inputs from the supplied configuration.
The caller separately identifies which formal receives that configuration. -/
abbrev Settings := List (String × String)
abbrev Evidence := Comparison String Value

inductive Failure where
  | report (reason : DataInitializerSource.Error)
  | missingApproval | differentReport | wrongSite | invalidEnvironments | unknownVariation
  | unexpectedParameter | wrongParameter | unsupportedParameter | missingSettings | unexpectedSettings
  | missingEnvironment (name : String) | ambiguousEnvironment (name : String)
  | inconclusiveEqualInputs
  deriving DecidableEq

def inspect (r : Report) (scope : SourcePolicy.Scope) (source digest : String)
    (approval : Option Approval) (settings : Option Settings) : Except Failure Evidence := do
  let a ← CheckedInput.require .missingApproval approval
  if a.reportSha256 != digest then throw .differentReport
  if a.site != r.«local».site then throw .wrongSite
  if a.first.isEmpty || a.second.isEmpty || a.first == a.second then throw .invalidEnvironments
  let variation ← CheckedInput.require .unknownVariation a.variation
  let o ← (r.read scope source a.site).mapError Failure.report
  match o.value with
  | .argument id =>
    if a.parameter != some id then throw .wrongParameter
    if !(r.caller.parameters.any fun p => p.site == id && p.type == "string") then throw .unsupportedParameter
    let config ← CheckedInput.require .missingSettings settings
    let read name := CheckedInput.lookupUnique (.missingEnvironment name) (.ambiguousEnvironment name) name config
    let first ← read a.first
    let second ← read a.second
    if first == second && variation != .stable then throw .inconclusiveEqualInputs
    return ⟨a.first, a.second, .text first, .text second, variation⟩
  | fixed =>
    if a.parameter.isSome then throw .unexpectedParameter
    if settings.isSome then throw .unexpectedSettings
    return ⟨a.first, a.second, fixed, fixed, variation⟩

def check (e : Evidence) : Bool :=
  decide (e.first ≠ e.second ∧ e.firstValue = e.secondValue ∧ e.variation ≠ .stable)

private theorem correct (e : Evidence) : check e = true ↔ UseOfInvariantValueInDynamicallyChangingContext e.model :=
  decide_eq_true_iff.trans e.invariant_iff.symm

def assess (r scope source digest approval settings) := (inspect r scope source digest approval settings).map check

theorem positive_iff (r scope source digest a settings) :
    assess r scope source digest a settings = .ok true ↔
      ∃ e, inspect r scope source digest a settings = .ok e ∧ UseOfInvariantValueInDynamicallyChangingContext e.model :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r scope source digest a settings) :
    assess r scope source digest a settings = .ok false ↔
      ∃ e, inspect r scope source digest a settings = .ok e ∧ ¬ UseOfInvariantValueInDynamicallyChangingContext e.model :=
  CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r scope source digest a settings reason) :
    assess r scope source digest a settings = .error reason ↔ inspect r scope source digest a settings = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.EnvironmentValueSource
