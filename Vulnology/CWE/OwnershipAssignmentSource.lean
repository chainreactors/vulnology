import VulnologyExamples.OwnershipExamples
import Vulnology.CWE.CWE708IncorrectOwnershipAssignment
import Vulnology.CWE.OwnershipModel

namespace CWE.OwnershipSource

open OwnershipExamples

/-- The existing function replaces the single owner on assign and observes it
on verify. Deployment policy independently determines which owners are allowed. -/
abbrev management (run : Request → Result) (allowed : Request → Nat → Prop) :
    OwnershipManagement Request Nat Unit :=
  { ownership run with allowed := fun r _ => allowed r }

def designated (run : Request → Result) (r : Request) (owner : Nat) : Prop :=
  r.operation = .assign ∧ (run r).owner = some owner

theorem assigned_iff (run : Request → Result) (allowed : Request → Nat → Prop)
    (r : Request) (owner : Nat) (assign : r.operation = .assign) (wrote : (run r).owner = some owner) :
    IncorrectOwnershipAssignment (management run allowed) (designated run) r ↔ ¬ allowed r owner := by
  constructor
  · rintro ⟨_, _, _, chosen, _, actual, forbidden⟩
    have same : chosen = owner := Option.some.inj (actual.symm.trans wrote)
    exact same ▸ forbidden
  · exact fun forbidden => ⟨trivial, trivial, assign, owner, ⟨assign, wrote⟩, wrote, forbidden⟩

theorem verify_excludes (run : Request → Result) (allowed : Request → Nat → Prop)
    (r : Request) (verify : r.operation = .verify) :
    ¬ IncorrectOwnershipAssignment (management run allowed) (designated run) r := by
  rintro ⟨_, _, assign, _⟩
  exact Operation.noConfusion (verify.symm.trans assign)

/-- At this joint-owner update the product designates only the permitted owner.
The retained second owner still violates the parent management constraint. -/
theorem retained_outsider_boundary :
    let m := { jointOwners with allowed := fun _ _ entity => entity = 0 }
    ImproperOwnershipManagement m () ∧ ¬ IncorrectOwnershipAssignment m (fun _ entity => entity = 0) () := by
  dsimp only
  constructor
  · refine ⟨trivial, trivial, Or.inl ⟨trivial, fun proper => ?_⟩⟩
    exact Nat.noConfusion (proper.1 1 (Or.inr rfl))
  · exact designatedOwnersWithinSphere_exclude_incorrectAssignment fun _ h => h

end CWE.OwnershipSource
