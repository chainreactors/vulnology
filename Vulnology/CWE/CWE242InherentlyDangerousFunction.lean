import Vulnology.CWE.FunctionUse

/-! CWE-242, Base. An actual contract-bound call targets a function for which
every admissible use has an unsafe possible run. A concrete bad outcome is not
required by this API-use definition; an available function alone is not a call. -/
namespace CWE

abbrev UseOfInherentlyDangerousFunction
    (m : FunctionUse Request Function Usage Environment Outcome) (request : Request) : Prop :=
  m.inScope request ∧ ∃ function, m.ObservedCall request function ∧ m.contract.InherentlyDangerous function

end CWE
