import Lean

/- Source references describe why a model declaration was proposed.
   They are presentation metadata, never additional logical premises. -/
namespace CWE
open Lean

syntax (name := source_ref) "source_ref " str+ : attr

/-- Host-resolved references; no file is opened and no axiom is introduced. -/
initialize sourceRefAttr : ParametricAttribute (Array String) ←
  registerParametricAttribute {
    name := `source_ref
    descr := "references supporting a modeled declaration (presentation only)"
    getParam := fun _ stx => do
      let refs := stx[1].getArgs.map fun ref => ref.isStrLit?.getD ""
      unless 0 < refs.size && refs.size ≤ 32 do
        throwError "source_ref requires 1–32 references"
      for ref in refs do
        unless !ref.trim.isEmpty && ref.length ≤ 2048 do
          throwError "source_ref requires nonempty references of at most 2048 characters"
      return refs
  }

/-- Read only the approved environment. Candidate metadata is never authoritative. -/
def declarationSources (env : Environment) (names : Array Name) : IO Json := do
  let mut annotations := #[]
  for name in names do
    if let some refs := sourceRefAttr.getParam? env name then
      let description := (← findDocString? env name).getD ""
      annotations := annotations.push <| Json.mkObj [
        ("declaration", toJson name.toString),
        ("source_refs", toJson refs),
        ("description", toJson <| String.mk <| description.toList.take 8192)]
  return toJson annotations

end CWE
