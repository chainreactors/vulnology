import Vulnology.Mod.PathRestriction
import Vulnology.CWE.CWE24DotDotSlash

/-! CWE-25, Variant. The applied original ../ occurrence has an immediately
preceding slash, so an input-start-only check does not cover it. -/
namespace CWE

abbrev SlashDotDotSlashTraversal (m : ParentPathInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal .slash ParentPathSyntax.Occurrence.Preceded request

theorem slashDotDotSlash_implies_dotDotSlashTraversal
    {m : ParentPathInput Request Resource Directory} {request : Request}
    (h : SlashDotDotSlashTraversal m request) : DotDotSlashTraversal m request :=
  parentInputTraversal_weaken_context (fun _ _ => trivial) h

end CWE
