import Vulnology.CWE.CryptographicStepPad
import Vulnology.CWE.CryptographicStepImplementation
import Vulnology.CWE.CryptographicStepCaller

namespace CWE.CryptographicSteps.Examples

open TwoBitPad

def partialMask : Configuration := ⟨[0],[0,1,2,3],true⟩
def fullMask : Configuration := ⟨[0,1],[0,1,2,3],true⟩
def restrictedDomain : Configuration := ⟨[0],[0,1],true⟩

theorem lost : MissingCryptographicStep partialMask.model := by decide

theorem repaired : ¬ MissingCryptographicStep fullMask.model :=
  complete (by simp [fullMask,Configuration.model])

theorem equal_distributions : ¬ MissingCryptographicStep restrictedDomain.model :=
  by decide

theorem no_caller : MissingCryptographicStep partialMask.model ∧
    ¬ ImproperFollowingOfSpecificationByCaller (partialMask.model.contract (fun _ => False)) () :=
  ⟨lost,no_caller_contract _⟩

def subject : PrimitiveImplementation Unit Unit Unit := ⟨(),(),()⟩

theorem no_build_standard : MissingCryptographicStep partialMask.model ∧
    ¬ UseOfCryptographicPrimitiveWithRiskyImplementation ⟨some (),some subject,[()]⟩
        (partialMask.model.findings subject () []) :=
  ⟨lost,no_applicable_duty _ _ _ _⟩

end CWE.CryptographicSteps.Examples
