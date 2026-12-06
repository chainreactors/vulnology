import Vulnology.CWE.FunctionUse
import Vulnology.CWE.CWE242InherentlyDangerousFunction

/-! CWE-676, Base. An actual call uses a function with both a live safe use and
an unsafe possible use. Risk classification does not itself establish misuse of
this particular invocation, a concrete buffer violation or a prohibition. -/
namespace CWE

abbrev UseOfPotentiallyDangerousFunction
    (m : FunctionUse Request Function Usage Environment Outcome) (request : Request) : Prop :=
  m.inScope request ∧ ∃ function, m.ObservedCall request function ∧ m.contract.PotentiallyDangerous function

end CWE
