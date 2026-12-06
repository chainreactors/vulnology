import Vulnology.Theories.Material
import Vulnology.CWE.SqlReplaySource
import Vulnology.Theories.SourceByteSpan

namespace CWE.DatabaseConnection.Source

open SQLQuery.Source (Header Revisions Failure)

structure Lease where
  handle : Nat
  reads : List Nat
  deriving Lean.FromJson

structure Report extends Header where
  sqlalchemy_version : String
  python_sha256 : String
  pool_impl_sha256 : String
  pool_class : String
  pool_site : Nat
  query_site : Nat
  base_table : String
  lease_count : Nat
  reads_per_lease : Nat
  leases : List Lease
  deriving Lean.FromJson

structure Approval where
  revisions : Revisions
  resource : Option String
  leaseCount : Nat
  readsPerLease : Nat
  deriving Lean.FromJson

inductive Error where
  | replay (reason : Failure)
  | unknownPool | missingResource | wrongResource | wrongWorkload | incompleteLease
  deriving DecidableEq

/-- Identity of the package and module file actually used by the workload. -/
structure PackageBuild where
  name : String
  version : String
  moduleDigest : String
  deriving DecidableEq, Lean.FromJson

structure Workload where
  resource : String
  pooled : Bool
  leases : List Lease
  library : PackageBuild

def readWorkload (r : Report) (source : String) (revisions : Revisions) (approval : Option Approval) :
    Except Error Workload := do
  let a ← (r.approved "witness-sqlalchemy-access/1" revisions approval Approval.revisions).mapError Error.replay
  if !r.hasEngine || r.sqlalchemy_version.isEmpty || r.python_sha256.isEmpty || r.pool_impl_sha256.isEmpty then
    throw (.replay .missingEngine)
  let resource ← CheckedInput.require .missingResource a.resource
  if resource.isEmpty || resource != r.base_table then throw .wrongResource
  let pooled ← match r.pool_class with
    | "QueuePool" => pure true
    | "NullPool" => pure false
    | _ => throw .unknownPool
  if !SourceByteSpan.identifier source r.pool_site r.pool_class ||
     !SourceByteSpan.identifier source r.query_site "exec_driver_sql" then throw (.replay .wrongSite)
  if r.lease_count != a.leaseCount || r.reads_per_lease != a.readsPerLease then throw .wrongWorkload
  if r.lease_count == 0 || r.reads_per_lease == 0 || r.leases.length != r.lease_count ||
     !r.leases.all (fun l => l.handle > 0 && l.reads.length == r.reads_per_lease) then throw .incompleteLease
  return ⟨resource, pooled, r.leases, ⟨"SQLAlchemy", r.sqlalchemy_version, r.pool_impl_sha256⟩⟩

end CWE.DatabaseConnection.Source
