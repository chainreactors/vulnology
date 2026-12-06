import Vulnology.CWE.DirectoryQuery
import Vulnology.CWE.AuthenticationModel

namespace CWE.DirectoryQuery

/-- Verification failure needs an accepted decision and independent evidence
against the exact property verified. -/
theorem unsound_verification {I W M : Type} {q : QueryFlow I W M} {i} {claim : Prop} {check : Option Bool}
    (h : LDAPInjection q i) (accepted : QueryInjection q i → check = some true) (invalid : ¬ claim) :
    ¬ Decision.Sound claim check :=
  fun sound => invalid (Decision.sound_accepted_implies_property sound (accepted h.1))

/-- The directory result must actually drive a separate identity decision,
where an accepted claim lacks sufficient evidence for that same identity. -/
theorem accepted_unproved {I W M S A E : Type} {q : QueryFlow I W M} {i}
    {m : Authentication S A E} {s : S} (h : LDAPInjection q i) (applies : m.Applies s)
    (accepted : QueryInjection q i → m.check s = some true) (unproved : ¬ m.Proven s) : ImproperAuthentication m s :=
  ⟨applies,unsound_verification h accepted unproved⟩

theorem independent_check {S A E : Type} (m : Authentication S A E) (s : S) (sound : m.CheckSufficient s) :
    LDAPInjection (differentAssertion.query language) () ∧ ¬ ImproperAuthentication m s :=
  ⟨by decide,sufficientAuthentication_excludes_improperAuthentication sound⟩

end CWE.DirectoryQuery
