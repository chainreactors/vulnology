import Vulnology.Mod.ReferenceResolution
import Vulnology.Theories.DataTransform
import Vulnology.CWE.CWE1386JunctionMountPoint

/-! A small immutable directory snapshot, not an operating-system frontend.
Hard links name resource identities directly. Following a symbolic link,
shortcut, junction or mount point is a separate API behavior. -/
namespace CWE.LinkSnapshot

universe u v w

inductive Destination (Name : Type u) (Resource : Type v) where
  | hard (target : Resource)
  | symbolic (name : Name)
  | shortcut (name : Name)
  | junction (name : Name)
  | mountPoint (name : Name)
  deriving DecidableEq, BEq

def Destination.kind : Destination Name Resource → LinkAccess.Kind
  | .hard _ => .hard
  | .symbolic _ => .symbolic
  | .shortcut _ => .shortcut
  | .junction _ => .junction
  | .mountPoint _ => .mountPoint

inductive Entry (Resource : Type u) (Link : Type v) where
  | file (target : Resource)
  | link (identity : Link)
  deriving DecidableEq, BEq

structure Snapshot (Name : Type u) (Resource : Type v) (Link : Type w) where
  entries : Name → Option (Entry Resource Link)
  destination : Link → Destination Name Resource

structure Resolution (Name : Type u) (Resource : Type v) (Link : Type w) where
  target : Resource
  trace : List (Name × Link)
  deriving DecidableEq, BEq

def Destination.followName : Destination Name Resource → Option Name
  | .hard _ => none
  | .symbolic name | .shortcut name | .junction name | .mountPoint name => some name

def resolve (snapshot : Snapshot Name Resource Link) (follows : LinkAccess.Kind → Bool) :
    Nat → Name → Option (Resolution Name Resource Link)
  | 0, _ => none
  | fuel + 1, name =>
    match snapshot.entries name with
    | none => none
    | some (.file target) => some ⟨target, []⟩
    | some (.link link) =>
      match snapshot.destination link with
      | .hard target => some ⟨target, [(name, link)]⟩
      | destination =>
        if follows destination.kind then
          match destination.followName with
          | none => none
          | some next => (resolve snapshot follows fuel next).map fun result =>
              ⟨result.target, (name, link) :: result.trace⟩
        else none

theorem resolve_hard_identity {snapshot : Snapshot Name Resource Link} {follows : LinkAccess.Kind → Bool}
    {fuel : Nat} {name : Name} {link : Link} {target : Resource}
    (entry : snapshot.entries name = some (.link link)) (identity : snapshot.destination link = .hard target) :
    resolve snapshot follows (fuel + 1) name = some ⟨target, [(name, link)]⟩ := by
  simp [resolve, entry, identity]

theorem resolve_trace_entries {snapshot : Snapshot Name Resource Link} {follows : LinkAccess.Kind → Bool}
    {fuel : Nat} {name : Name} {result : Resolution Name Resource Link}
    (resolved : resolve snapshot follows fuel name = some result) :
    ∀ step ∈ result.trace, snapshot.entries step.1 = some (.link step.2) := by
  induction fuel generalizing name result with
  | zero => simp [resolve] at resolved
  | succ fuel ih =>
    simp only [resolve] at resolved
    split at resolved
    · contradiction
    · cases resolved
      simp
    · rename_i link entry
      cases destination : snapshot.destination link with
      | hard target =>
        simp only [destination] at resolved
        cases resolved
        simpa using entry
      | symbolic next | shortcut next | junction next | mountPoint next =>
        simp only [destination, Destination.kind, Destination.followName] at resolved
        split at resolved
        · cases tailResolved : resolve snapshot follows fuel next with
          | none => simp [tailResolved] at resolved
          | some tail =>
            simp only [tailResolved, Option.map_some, Option.some.injEq] at resolved
            cases resolved
            intro step member
            rcases List.mem_cons.mp member with same | member
            · cases same
              exact entry
            · exact ih tailResolved step member
        · contradiction

end CWE.LinkSnapshot
