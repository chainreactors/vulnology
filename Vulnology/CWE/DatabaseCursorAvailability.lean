import Vulnology.CWE.DatabaseCursor
import Vulnology.CWE.PrivateResourceModel

namespace CWE

/-- The private-resource relation must concern the same cursor, recipient and
observation. A usable but still private cursor need not cross any trust boundary. -/
theorem danglingCursor_with_recipient_implies_402 {m : HandleManagement C T} {live : C → T → Prop}
    {p : PrivateResourceAvailability T Actor C} {c t actor}
    (privateCursor : p.intendedOnlyProduct t c) (untrusted : p.untrusted t actor)
    (recipient : live c t → p.available t actor c)
    (dangling : DanglingDatabaseCursor m live c t) : TransmissionOfPrivateResources p t :=
  ⟨actor, c, privateCursor, untrusted, recipient dangling.2.2⟩

theorem danglingCursor_without_recipient {m : HandleManagement C T} {live : C → T → Prop} {c t}
    (dangling : DanglingDatabaseCursor m live c t) :
    ∃ p : PrivateResourceAvailability T Unit C, DanglingDatabaseCursor m live c t ∧
      p.intendedOnlyProduct t c ∧ p.untrusted t () ∧ ¬ TransmissionOfPrivateResources p t := by
  let p : PrivateResourceAvailability T Unit C := ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => False⟩
  exact ⟨p, dangling, trivial, trivial, noPrivateResourceAvailability_excludes_402 (by intros; exact id)⟩

end CWE
