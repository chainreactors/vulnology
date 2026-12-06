import Vulnology.Mod.PathRestriction
import Vulnology.Theories.DataTransform
import Vulnology.CWE.CWE38BackslashAbsolutePath

/-! CWE-39, Variant. A volume-letter prefix redirects the actual resolution.
Both drive-rooted and drive-relative forms use their real volume context. -/
namespace CWE

abbrev DriveLetterPathTraversal (m : RootedPathInput Request Resource Directory) (request : Request) : Prop :=
  m.Traversal (fun anchor => ∃ index rooted, anchor = .drive index rooted) request

theorem driveLetter_implies_absolutePathTraversal
    {m : RootedPathInput Request Resource Directory} {request : Request}
    (h : DriveLetterPathTraversal m request) : AbsolutePathTraversal m.restriction request :=
  rootedInputTraversal_implies_absolutePathTraversal h

end CWE
