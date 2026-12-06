import Vulnology.CWE.ResourceLifetime

/-! Executable projection of a finite log indexed by lifetime and occurrence. -/
namespace CWE.ResourceTrace

scoped instance {n : Nat} (p : Fin n → Prop) [DecidablePred p] : Decidable (∃ t, p t) :=
  decidable_of_iff _ Fin.exists_iff.symm

inductive Record where
  | allocate (lifetime address : Nat)
  | free (lifetime address : Nat) (completed correct : Bool)
  | deallocate (lifetime : Nat)
  | reference (lifetime address : Nat)
  | dereference (lifetime address : Nat)
  | useHandle (lifetime : Nat)
  | openHandle (lifetime : Nat)
  | closeHandle (lifetime : Nat) (completed correct : Bool)
  | endLifetime (lifetime : Nat)
  | expire (lifetime : Nat)
  | revoke (lifetime : Nat)
  | observe
  deriving DecidableEq

def Record.acquires (resource : Nat) : Record → Bool
  | .allocate lifetime _ | .openHandle lifetime => lifetime == resource
  | _ => false

def Record.ends (resource : Nat) : Record → Bool
  | .endLifetime lifetime => lifetime == resource
  | _ => false

def Record.releases (resource : Nat) : Record → Bool
  | .free lifetime _ completed _ | .closeHandle lifetime completed _ =>
    lifetime == resource && completed
  | .deallocate lifetime => lifetime == resource
  | _ => false

def Record.correctRelease (resource : Nat) : Record → Bool
  | .free lifetime _ _ correct | .closeHandle lifetime _ correct => lifetime == resource && correct
  | .deallocate lifetime => lifetime == resource
  | _ => false

def Record.operates (resource : Nat) : Record → Bool
  | .free lifetime _ _ _ | .reference lifetime _ | .dereference lifetime _ |
      .closeHandle lifetime _ _ | .useHandle lifetime | .deallocate lifetime => lifetime == resource
  | _ => false

def recordAt (records : List Record) (moment : Fin records.length) : Record := records[moment]

abbrev history (records : List Record) : ResourceHistory Nat (Fin records.length) where
  inScope := fun _ _ => True
  before := fun earlier current => earlier.val < current.val
  irreflexive := fun moment => Nat.lt_irrefl moment.val
  transitive := Nat.lt_trans
  acquired := fun resource moment => (recordAt records moment).acquires resource = true
  lifetimeEnded := fun resource moment => (recordAt records moment).ends resource = true
  released := fun resource moment => (recordAt records moment).releases resource = true
  expired := fun resource moment => recordAt records moment = .expire resource
  revoked := fun resource moment => recordAt records moment = .revoke resource
  operates := fun resource moment => (recordAt records moment).operates resource = true

/-- The lifetime history identifies allocations by generation. The caller
supplies release duties and evidence of availability for the measured allocator. -/
abbrev memoryManagement (records : List Record) (release : ResourceRelease Nat (Fin records.length))
    (reusable : Nat → Fin records.length → Prop) : MemoryManagement Nat (Fin records.length) Nat where
  release := release
  allocates := fun lifetime moment address => recordAt records moment = .allocate lifetime address
  freeCall := fun lifetime moment address => ∃ completed correct,
    recordAt records moment = .free lifetime address completed correct
  references := fun lifetime moment address =>
    recordAt records moment = .reference lifetime address ∨ recordAt records moment = .dereference lifetime address
  availableForReuse := reusable

end CWE.ResourceTrace
