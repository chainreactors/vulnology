import Vulnology.CWE.PointerMethods

namespace VulnologyTests.Proofs.PointerMethods

theorem case_1098_unrelated_operation : (
open CWE in PointerWithoutCopyOrConstructor ([⟨3, true, [(10, .other)]⟩] : List (DataMember Nat Nat))
) :=
by decide

theorem case_1098_complete_association : (
open CWE in ¬ PointerWithoutCopyOrConstructor ([⟨3, true, [(10, .constructor)]⟩, ⟨4, true, [(11, .copy)]⟩, ⟨5, false, []⟩] : List (DataMember Nat Nat))
) :=
by decide

end VulnologyTests.Proofs.PointerMethods
