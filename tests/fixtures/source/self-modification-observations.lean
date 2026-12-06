namespace SourceRevisionObservations

open CWE.SelfModifyingCode

inductive Owner where
  | application
  | operator
  deriving DecidableEq

abbrev Event := Observation Nat Owner Nat

-- Immutable, typed observations from an approved source scope. These
-- declarations do not implement or invoke executable code changes.
def changes : List Event :=
  [⟨0, .application, .application, 11, 12, .publishedExecutableCode⟩,
   ⟨1, .operator, .application, 12, 13, .publishedExecutableCode⟩,
   ⟨2, .application, .application, 13, 14, .publishedExecutableCode⟩]

def stagedAndExternal : List Event :=
  [⟨0, .application, .application, 11, 12, .staged⟩,
   ⟨1, .operator, .application, 11, 12, .publishedExecutableCode⟩,
   ⟨2, .application, .application, 12, 15, .publishedData⟩]

def repeated : List Event := changes ++ changes.take 1

end SourceRevisionObservations

namespace SourceRevisionApproval

open CWE CWE.Material CWE.SelfModifyingCode SourceRevisionObservations

structure Policy where
  format : String
  owner : String
  maximum : Nat
  deriving Lean.FromJson

def document : Policy := material% GroundedSource.snippet1

def approval : Except String (Approval Owner) := do
  let owner ← match document.owner with
    | "application" => pure Owner.application
    | "operator" => pure Owner.operator
    | observed => throw observed
  return ⟨owner, document.maximum⟩

def measured (trace : List Event) : Except (String ⊕ Error Nat) Nat := do
  let policy ← approval.mapError Sum.inl
  (count policy.owner trace).mapError Sum.inr

end SourceRevisionApproval
