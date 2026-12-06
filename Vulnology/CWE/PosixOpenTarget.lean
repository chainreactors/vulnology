import Vulnology.CWE.UnixSymbolicLink
import Vulnology.CWE.FileLinkRace
import Vulnology.CWE.PosixTemporaryRead

namespace CWE.TemporaryPermissions.Posix

/-- The recorded reader has exactly one invocation and one returned descriptor. -/
abbrev ReadReport.openedAt (r : ReadReport) (_ : Unit) (name : String) (target : Node) : Prop :=
  name = r.read.name ∧ target = r.read.opened.node

theorem ReadReport.symbolic_open_excluded (r : ReadReport) (same : r.SameTarget)
    (m : LinkAccess Unit String Node L) (intended : m.reference.intended () r.opened.node) :
    ¬ UnixSymbolicLinkFollowing m r.openedAt () := by
  apply UnixSymbolicLink.excluded_by_open_target
  rintro _ _ ⟨_, rfl⟩
  exact same.2.2.2 ▸ intended

/-- A checked directory entry and the read descriptor denoting the same node
cannot instantiate the two distinct objects of a replacement occurrence. -/
theorem ReadReport.replacement_excluded (r : ReadReport) (listed : r.LinkedListing) (same : r.SameTarget)
    (p : CheckedResourceUse S E String T) (f : FileLinkChange S E String T Node L) (initial : S) :
    ¬ ∃ w : f.Occurrence p initial, w.name = r.name ∧
      w.original = r.entry.node ∧ w.target = r.read.opened.node := by
  rintro ⟨w, _, original, target⟩
  exact w.different_target (original.trans (listed.2.1.symm.trans (same.2.2.2.trans target.symm)))

end CWE.TemporaryPermissions.Posix
