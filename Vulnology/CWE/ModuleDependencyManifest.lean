import Vulnology.Mod.ModuleDependencies

/-! A finite, complete source manifest. Module identity and directed reference
membership are fixed by the original lists, not by a report of a found cycle. -/
namespace CWE.ModuleDependencyManifest

structure Manifest (Module : Type) where
  modules : List Module
  references : List (Module × Module)

def graph (manifest : Manifest Module) : ModuleDependencies.Graph Module where
  contains := fun m => m ∈ manifest.modules
  references := fun a b => (a, b) ∈ manifest.references

/-- A source that lists references outside the declared graph cannot establish
completeness by having `graph` discard the invalid endpoints. -/
def Complete (manifest : Manifest Module) : Prop :=
  ∀ a b, (a, b) ∈ manifest.references → a ∈ manifest.modules ∧ b ∈ manifest.modules

end CWE.ModuleDependencyManifest
