import Vulnology.CWE.RestrictedPaths
import Vulnology.CWE.CWE638CompleteMediation

namespace CWE.RestrictedPaths

/-- A path becomes a mediation occurrence when the resource was accessed,
that access required a check, and an applicable timely check would have been
sufficient protection against this particular path failure. -/
theorem to_638 {paths : RestrictedPaths P R C} {p r} (gap : paths.GapAt p r)
    {m : Mediation A K U R} {a : A} (resource : m.resource a = r)
    (required : m.requiresCheck a) (accessed : m.accessed a)
    (sufficient : m.covered a → paths.Covered p (m.resource a)) :
    NotUsingCompleteMediation m := by
  exact ⟨a, required, accessed, fun covered => gap.2.2 (resource ▸ sufficient covered)⟩

/-- A timely but insufficient check can leave a reachable route inadequately
protected while every actual use still has its own timely check. -/
theorem checked_but_insufficient :
    let paths : RestrictedPaths Unit Unit Unit :=
      { Protection.single (fun _ => True) (fun _ => True) (fun _ => False) with possible := fun _ _ => True }
    let m : Mediation Unit Unit Unit Unit :=
      ⟨id, id, fun _ => True, fun _ => True, id, fun _ => True, fun _ _ _ => True⟩
    ImproperProtectionOfAlternatePath paths ∧ ¬ NotUsingCompleteMediation m := by
  exact ⟨⟨(), (), trivial, trivial, fun ⟨_, _, _, impossible⟩ => impossible⟩,
    fun ⟨a, _, _, absent⟩ => absent ⟨a, rfl, trivial, trivial⟩⟩

end CWE.RestrictedPaths
