import Vulnology.Mod.FunctionUse
import Vulnology.CWE.FunctionEvolution

/-! CWE-474: approved OS/version implementations of an actually used
function differ. No current wrong outcome or reliance premise is required. -/
namespace CWE

def UseOfFunctionWithInconsistentImplementations
    (m : FunctionEvolution Request Function Usage Environment Outcome Platform Implementation)
    (request : Request) : Prop :=
  m.use.inScope request ∧ ∃ function usage environment outcome,
    m.Invoked request function usage environment outcome ∧ m.deployment function (m.platform environment) ∧
      ∃ first second, m.deployment function first ∧ m.deployment function second ∧
        m.implementation function first ≠ m.implementation function second

theorem consistentDeployment_excludes_474
    {m : FunctionEvolution Request Function Usage Environment Outcome Platform Implementation} {request}
    (consistent : ∀ function first second, m.deployment function first → m.deployment function second →
      m.implementation function first = m.implementation function second) :
    ¬ UseOfFunctionWithInconsistentImplementations m request := by
  rintro ⟨_, function, _, _, _, _, _, first, second, a, b, different⟩
  exact different (consistent function first second a b)

end CWE
