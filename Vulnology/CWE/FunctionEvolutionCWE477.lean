import Vulnology.Mod.FunctionUse
import Vulnology.CWE.FunctionEvolutionCWE474

/-! CWE-477: the actual function is deprecated or obsolete in its approved
current platform/version context. A name or danger label is insufficient. -/
namespace CWE

def UseOfObsoleteFunction
    (m : FunctionEvolution Request Function Usage Environment Outcome Platform Implementation)
    (request : Request) : Prop :=
  m.use.inScope request ∧ ∃ function usage environment outcome,
    m.Invoked request function usage environment outcome ∧ m.deployment function (m.platform environment) ∧
      m.obsolete function (m.platform environment)

theorem currentFunctions_exclude_477
    {m : FunctionEvolution Request Function Usage Environment Outcome Platform Implementation} {request}
    (current : ∀ function usage environment outcome,
      m.Invoked request function usage environment outcome → ¬ m.obsolete function (m.platform environment)) :
    ¬ UseOfObsoleteFunction m request := by
  rintro ⟨_, function, usage, environment, outcome, invoked, _, obsolete⟩
  exact current function usage environment outcome invoked obsolete

end CWE
