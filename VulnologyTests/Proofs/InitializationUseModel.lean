import Vulnology.CWE.InitializationUseModel

namespace VulnologyTests.Proofs.InitializationUseModel

theorem case_457_to_908_refinement : (
open CWE in ∀ {Resource : Type} {Moment : Type}
  {Use : Type} {m : InitializationUse Resource Moment Use} {use : Use},
  UseOfUninitializedVariable m use → UseOfUninitializedResource m use
) :=
@CWE.uninitializedVariableUse_is_same_uninitializedResourceUse

end VulnologyTests.Proofs.InitializationUseModel
