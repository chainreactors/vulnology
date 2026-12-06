namespace CWE.PointerOrigin

inductive Use where
  | read | write | invoke
  deriving DecidableEq

/-- An operand identifies the value in its provenance chain, and a result
identifies the produced pointer. Equal numeric representations do not join events. -/
structure Flow (Occurrence Provider Operand Pointer : Type) where
  received : Occurrence → Provider → Operand → Prop
  untrusted : Occurrence → Provider → Operand → Prop
  converted : Occurrence → Operand → Pointer → Prop
  used : Occurrence → Pointer → Use → Prop

end CWE.PointerOrigin

namespace CWE

def UntrustedPointerDereference (m : PointerOrigin.Flow O S V P) (o : O) : Prop :=
  ∃ s v p k, m.received o s v ∧ m.untrusted o s v ∧ m.converted o v p ∧ m.used o p k

namespace PointerOrigin

theorem confined {m : Flow O S V P} {o}
    (trusted : ∀ s v p k, m.received o s v → m.converted o v p → m.used o p k → ¬ m.untrusted o s v) :
    ¬ UntrustedPointerDereference m o := by
  rintro ⟨s, v, p, k, source, trust, converted, used⟩
  exact trusted s v p k source converted used trust

structure Observation (Provider Operand Pointer : Type) where
  obtained : Provider × Operand
  untrusted : Bool
  conversion : Option (Operand × Pointer)
  use : Option (Pointer × Use)

def Observation.flow (e : Observation S V P) : Flow Unit S V P where
  received _ s v := e.obtained = (s, v)
  untrusted _ _ _ := e.untrusted = true
  converted _ v p := e.conversion = some (v, p)
  used _ p k := e.use = some (p, k)

def Observation.linked [DecidableEq V] [DecidableEq P] (e : Observation S V P) : Bool :=
  match e.conversion, e.use with
  | some (v, p), some (q, _) => e.untrusted && decide (v = e.obtained.2 ∧ q = p)
  | _, _ => false

theorem Observation.linked_iff [DecidableEq V] [DecidableEq P] (e : Observation S V P) :
    e.linked = true ↔ UntrustedPointerDereference e.flow () := by
  rcases e with ⟨⟨s,v⟩, t, (_ | ⟨a,p⟩), (_ | ⟨q,k⟩)⟩ <;>
    simp [linked, UntrustedPointerDereference, flow, and_assoc]

end PointerOrigin
end CWE
