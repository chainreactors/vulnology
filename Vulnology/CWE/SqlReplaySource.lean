import Vulnology.Theories.Material
import Vulnology.Theories.CheckedInput

namespace CWE.SQLQuery.Source

structure Header where
  format : String
  source_sha256 : String
  schema_sha256 : String
  sqlite_sha256 : String
  engine : String
  deriving Lean.FromJson

structure Revisions where
  query : String
  schema : String
  report : String
  deriving DecidableEq, Lean.FromJson

inductive Failure where
  | wrongFormat | differentQuery | differentSchema | missingApproval | differentReplay
  | unknownRelation | wrongSite | missingEngine | unknownPath | inconsistentCounts | missingThresholds
  deriving DecidableEq

def Header.approved (r : Header) (format : String) (revisions : Revisions)
    (approval : Option Policy) (scope : Policy → Revisions) : Except Failure Policy := do
  if r.format != format then throw .wrongFormat
  if r.source_sha256 != revisions.query then throw .differentQuery
  if r.schema_sha256 != revisions.schema then throw .differentSchema
  let a ← CheckedInput.require .missingApproval approval
  if scope a != revisions then throw .differentReplay
  return a

def Header.hasEngine (r : Header) : Bool := !r.engine.isEmpty && !r.sqlite_sha256.isEmpty

def sameIdentifier (sourceSpelling normalized : String) : Bool :=
  sourceSpelling.toList.map Char.toLower == normalized.toList

end CWE.SQLQuery.Source
