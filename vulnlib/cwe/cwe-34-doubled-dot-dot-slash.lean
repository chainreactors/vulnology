/-! CWE-34, Variant. The original ....// fragment actually contributes parent
navigation, including sequential deletion that exposes a surviving ../. -/
namespace CWE

abbrev DoubledDotDotSlashTraversal (m : RelativePathInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal (fun value => value = ['.', '.', '.', '.', '/', '/']) request

theorem doubledDotDotSlash_implies_relativePathTraversal
    {m : RelativePathInput Request Resource Directory} {request : Request}
    (h : DoubledDotDotSlashTraversal m request) : RelativePathTraversal m.restriction request :=
  relativeFragmentTraversal_implies_relativePathTraversal h

end CWE
