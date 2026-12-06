import VulnologyExamples.AuthenticationPathExamples
import Vulnology.CWE.RestrictedPaths
import Vulnology.CWE.AuthenticationPathModel
import Vulnology.CWE.AuthenticationModel
import Vulnology.CWE.AuthenticationProtocol

namespace CWE.RestrictedPaths.Entry

open AuthenticationProtocol
open AuthenticationPathExamples (paths)

/-- For a fixed request the two registered entry points address the same
function. The entry routine is the complete gate in this scope. The host
supplies the entitlement that the admission decision is required to enforce. -/
def model (run : Entry) (req : Request) (entitled : Prop) : RestrictedPaths Nat Unit Unit where
  possible path target := (paths run).available req path ∧ (paths run).routes req path target
  required _ target := (paths run).required req target
  definedFor _ _ := True
  applied _ _ := True
  sufficient _ path _ := (run req path).2 = true → entitled

/-- The credential gate enforces exactly the capability recorded by its return
value. Entitlement to a resource may require more than a valid identity. -/
theorem checked_iff (req : Request) (entitled : Prop) :
    ImproperProtectionOfAlternatePath (model AuthenticationPathExamples.repaired req entitled) ↔
      (req.identityRequired = true ∨ req.costly = true) ∧ valid req ∧ ¬ entitled := by
  classical
  have admits (p : Nat) : (AuthenticationPathExamples.repaired req p).2 = true ↔ valid req := by
    simp [AuthenticationPathExamples.repaired, checkedEntry, AuthenticationProtocol.repaired]
  constructor
  · rintro ⟨p, target, _, required, uncovered⟩
    have shortfall : ¬ ((AuthenticationPathExamples.repaired req p).2 = true → entitled) :=
      fun enough => uncovered ⟨(), trivial, trivial, enough⟩
    exact ⟨required, (admits p).mp (Classical.byContradiction fun closed =>
      shortfall fun admitted => False.elim (closed admitted)), fun allowed => shortfall fun _ => allowed⟩
  · rintro ⟨required, verified, denied⟩
    exact ⟨0, (), ⟨Or.inl rfl, Or.inl rfl⟩, required,
      fun ⟨_, _, _, adequate⟩ => denied (adequate ((admits 0).mpr verified))⟩

end CWE.RestrictedPaths.Entry
