namespace SourceQueryWorkload

open CWE.ServerDataAccess

inductive Scope where
  | render
  | export
  deriving DecidableEq

inductive Method where
  | individualLookup
  | aggregateProcedure
  | externalQuery
  deriving DecidableEq

abbrev Query := Dispatch Scope Nat Method

/-- One dispatch per selected record, preserving the original record identity. -/
def lookups (first : Nat) (records : List Nat) : List Query :=
  records.zipIdx first |>.map fun (_, event) => ⟨.render, event, .individualLookup⟩

def many : List Query :=
  ⟨.export, 0, .individualLookup⟩ :: lookups 0 [12, 19, 19]

def batch : List Query :=
  [⟨.render, 0, .aggregateProcedure⟩, ⟨.render, 1, .aggregateProcedure⟩,
   ⟨.render, 2, .individualLookup⟩, ⟨.render, 3, .aggregateProcedure⟩]

def unknown : List Query := [⟨.render, 0, .externalQuery⟩]
def repeated : List Query := lookups 0 [1, 2] ++ lookups 1 [3]

end SourceQueryWorkload
namespace SourceQueryApproval

open CWE CWE.Material CWE.ServerDataAccess SourceQueryWorkload

structure Classification where
  name : String
  efficient : Bool
  deriving Lean.FromJson

structure Policy where
  format : String
  scope : String
  maximum : Nat
  methods : List Classification
  deriving Lean.FromJson

def document : Policy := material% GroundedSource.snippet1

def policy : Except String (Approval Scope Method) := do
  let scope ← match document.scope with
    | "render" => pure Scope.render
    | "export" => pure Scope.export
    | observed => throw observed
  let methods ← document.methods.mapM fun row => do
    let method ← match row.name with
      | "individualLookup" => pure Method.individualLookup
      | "aggregateProcedure" => pure Method.aggregateProcedure
      | "externalQuery" => pure Method.externalQuery
      | observed => throw observed
    return (method, if row.efficient then Efficiency.efficient else Efficiency.inefficient)
  return ⟨scope, methods, document.maximum⟩

def measured (dispatches : List Query) : Except (String ⊕ Error Nat Method) Nat := do
  let approval ← policy.mapError Sum.inl
  (inefficientCount approval dispatches).mapError Sum.inr

end SourceQueryApproval
