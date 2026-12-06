import Vulnology.Theories.Material
import Vulnology.Mod.CallerSpecification
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.CheckedInput

namespace CWE.CallerSpecification.Requirement

/-- Independent applicability evidence binds both the precise standard and
the source/specification pair. The host establishes this requirement for the
selected use; file presence and a recognized origin do not establish it. -/
structure Receipt where
  format : String
  scope : SourcePolicy.Scope
  usage : String
  standard : Standard
  specification : String
  required : Option Bool
  deriving Lean.FromJson

inductive Failure where
  | wrongFormat
  | wrongScope
  | differentUsage
  | differentStandard
  | differentSpecification
  | emptyStandardName
  | emptyStandardVersion
  | emptyUsage
  | unknownRequirement
  deriving DecidableEq

def Receipt.read (receipt : Receipt) (scope : SourcePolicy.Scope) (usage : String) (standard : Standard)
    (specification : String) : Except Failure Bool := do
  if receipt.format != "witness-caller-specification/1" then throw .wrongFormat
  if receipt.scope != scope then throw .wrongScope
  if receipt.usage != usage then throw .differentUsage
  if receipt.standard != standard then throw .differentStandard
  if receipt.specification != specification then throw .differentSpecification
  if usage.isEmpty then throw .emptyUsage
  if standard.name.isEmpty then throw .emptyStandardName
  if standard.version.isEmpty then throw .emptyStandardVersion
  CheckedInput.require .unknownRequirement receipt.required

theorem receipt_read_preserves_exact_identity (receipt scope usage standard specification required)
    (read : Receipt.read receipt scope usage standard specification = .ok required) :
    receipt.scope = scope ∧ receipt.usage = usage ∧ receipt.standard = standard ∧ receipt.specification = specification ∧
      receipt.required = some required := by
  simp [Receipt.read, bind, Except.bind, pure, Except.pure] at read
  by_cases format : receipt.format = "witness-caller-specification/1" <;> simp_all
  by_cases sameScope : receipt.scope = scope <;> simp_all
  by_cases sameUsage : receipt.usage = usage <;> simp_all
  by_cases sameStandard : receipt.standard = standard <;> simp_all
  by_cases sameSpecification : receipt.specification = specification <;> simp_all
  cases useName : usage.isEmpty <;> simp_all
  cases name : standard.name.isEmpty <;> simp_all
  cases version : standard.version.isEmpty <;> simp_all
  cases observation : receipt.required <;> simp_all [CheckedInput.require]

end CWE.CallerSpecification.Requirement
