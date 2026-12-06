import Vulnology.CWE.CurrentInstance

namespace VulnologyTests.Proofs.CurrentInstance

theorem case_1082_same_object : (
open CWE in ClassInstanceSelfDestruction ([⟨7, 3, 3⟩] : List (DestructionCall Nat Nat))
) :=
by decide

theorem case_1082_other_object : (
open CWE in ¬ ClassInstanceSelfDestruction ([⟨7, 3, 4⟩] : List (DestructionCall Nat Nat))
) :=
by decide

end VulnologyTests.Proofs.CurrentInstance
