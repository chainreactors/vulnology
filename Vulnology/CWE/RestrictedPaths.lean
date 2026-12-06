import Vulnology.CWE.ProtectionMechanism

namespace CWE

/-- The context fixes a user, product and version. Each target denotes a
restricted use of a resource or function. A route can exist even when a
control on that route denies this user. Controls may represent combinations. -/
structure RestrictedPaths (Path Target Control : Type) extends Protection Path Target Control where
  possible : Path → Target → Prop

def RestrictedPaths.GapAt (m : RestrictedPaths P R C) (p : P) (r : R) : Prop :=
  m.possible p r ∧ ProtectionMechanismFailure m.toProtection p r

def ImproperProtectionOfAlternatePath (m : RestrictedPaths P R C) : Prop :=
  ∃ p r, m.GapAt p r

namespace RestrictedPaths

theorem all_paths_iff (m : RestrictedPaths P R C) :
    ¬ ImproperProtectionOfAlternatePath m ↔
      ∀ p r, m.possible p r → m.required p r → m.Covered p r := by
  classical
  simp [ImproperProtectionOfAlternatePath, GapAt, ProtectionMechanismFailure]

theorem to_693 {m : RestrictedPaths P R C} {p r} (gap : m.GapAt p r) :
    ProtectionMechanismFailure m.toProtection p r := gap.2

theorem unavailable {m : RestrictedPaths P R C} {p r} (absent : ¬ m.possible p r) :
    ¬ m.GapAt p r := fun gap => absent gap.1

theorem public_target {m : RestrictedPaths P R C} {p r} (publicUse : ¬ m.required p r) :
    ¬ m.GapAt p r := fun gap => publicUse gap.2.1

theorem unavailable_failure :
    let m : RestrictedPaths Unit Unit Unit :=
      { Protection.single (fun _ => True) (fun _ => False) (fun _ => True) with possible := fun _ _ => False }
    ProtectionMechanismFailure m.toProtection () () ∧ ¬ ImproperProtectionOfAlternatePath m := by
  exact ⟨⟨trivial, fun ⟨_, _, impossible, _⟩ => impossible⟩, fun ⟨_, _, gap⟩ => gap.1⟩

end RestrictedPaths
end CWE
