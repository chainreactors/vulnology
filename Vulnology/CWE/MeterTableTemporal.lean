import Vulnology.CWE.MeterTableSource
import Vulnology.CWE.TemporalSymbolicReference

namespace CWE.MeterTable

structure Resolutions where
  earlier : Nat
  later : Nat
  deriving DecidableEq

private def Lookup.target (r : Lookup) : Except Error Nat :=
  match r.used.eraseDups with
  | [a] => .ok a
  | [] => .error .unresolvedReference
  | _ => .error .ambiguousResolution

/-- Only the temporal question needs a single selected object at each time.
A valid multi-entry lookup remains available to the identifier assessment. -/
def resolvePair (r : Report) (source revision : String) (p : Policy) : Except Error Resolutions := do
  inspect r source revision p
  let some history := r.continuity | throw .missingHistory
  if !history.sameTable || !history.sameBank then throw .differentHistory
  return ⟨← r.first.target, ← r.second.target⟩

def Resolutions.reference (r : Resolutions) (p : Policy) : ReferenceResolution Bool String Nat where
  inScope := fun _ => True
  supplied := fun _ name => name = p.name
  resolves := fun later name obj => name = p.name ∧ obj = (if later then r.later else r.earlier)
  intended := fun _ obj => obj ∈ p.intended
  uses := fun later name obj => name = p.name ∧ obj = (if later then r.later else r.earlier)

abbrev Resolutions.model (r : Resolutions) (p : Policy) : TemporalSymbolicReference Bool String Nat where
  reference := r.reference p
  fixedForObject := fun _ name => p.fixedForObject = true ∧ name = p.name
  continues := fun start name a finish b =>
    start = false ∧ name = p.name ∧ a = r.earlier ∧ finish = true ∧ b = r.later

theorem rebind_iff (r : Resolutions) (p : Policy) :
    SymbolicNameNotMappingToCorrectObject (r.model p) false ↔
      p.fixedForObject = true ∧ r.earlier ≠ r.later := by
  constructor
  · rintro ⟨_, _, _, _, _, ⟨fixed, _⟩, _, _, _, _, ⟨_, _, rfl, rfl, rfl⟩, _, different⟩
    exact ⟨fixed, different⟩
  · rintro ⟨fixed, different⟩
    exact ⟨trivial, p.name, r.earlier, true, r.later, ⟨fixed, rfl⟩, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      by decide, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, different⟩

theorem later_outside_iff (r : Resolutions) (p : Policy) :
    IncorrectlyResolvedReference (r.reference p) true ↔ r.later ∉ p.intended := by
  constructor
  · rintro ⟨_, _, _, _, ⟨_, rfl⟩, _, outside⟩
    exact outside
  · intro outside
    exact ⟨trivial, p.name, r.later, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, outside⟩

end CWE.MeterTable
