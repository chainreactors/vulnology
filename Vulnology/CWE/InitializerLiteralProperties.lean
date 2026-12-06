import Vulnology.CWE.CWE1051HardCodedNetworkInitializer
import Vulnology.CWE.CWE1052HardCodedInitializerLiteral

namespace CWE.InitializerInput

private def sample (form : LiteralConstants.Notation Nat) (fixed integer constant : Bool) :
    InitializerInput Nat String Nat := ⟨⟨4, "relay.example", form⟩, fixed, integer, constant⟩

private def networkUse (site : Nat) (v : String) := site = 4 ∧ v = "relay.example"

theorem fixed_named_network :
    let input := sample (.symbolic 1) true false false
    InitializationWithHardCodedNetworkResourceConfigurationData input networkUse ∧
      ¬ ExcessiveUseOfHardCodedLiteralsInInitialization input :=
  ⟨⟨rfl, rfl, rfl⟩, fun h => by cases h.2.1⟩

theorem nonnetwork_literal :
    let input := sample .literal true false false
    ExcessiveUseOfHardCodedLiteralsInInitialization input ∧
      ¬ InitializationWithHardCodedNetworkResourceConfigurationData input (fun _ _ => False) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => h.2⟩

theorem exceptions (i : InitializerInput Site Value Symbol)
    (exempt : i.simpleInteger = true ∨ i.staticConstantElement = true) :
    ¬ ExcessiveUseOfHardCodedLiteralsInInitialization i := by
  rintro ⟨_, _, integer, constant⟩
  rcases exempt with h | h <;> simp_all

end CWE.InitializerInput
