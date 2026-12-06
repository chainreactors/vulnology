/-! A real control handoff or state transition and its actual receiver are
bound to the same occurrence. Need, security relevance and actual provision
are separate relations. Missing ordinary or unneeded data is not this Class;
no successful receiver outcome or downstream exploitation is required. -/
namespace CWE

structure DataStatePropagation (Occurrence : Type u) (Receiver : Type v) (Datum : Type w) where
  inScope : Occurrence → Prop
  receiver : Occurrence → Receiver
  passesControl : Occurrence → Receiver → Prop
  transitionsState : Occurrence → Receiver → Prop
  securityCritical : Occurrence → Datum → Prop
  needed : Occurrence → Receiver → Datum → Prop
  provided : Occurrence → Receiver → Datum → Prop

/-- CWE-1475, Class, Incomplete. The same actual receiver lacks some needed
security-critical data/state at the actual handoff or transition. -/
def IncompleteDataStatePropagation
    (m : DataStatePropagation Occurrence Receiver Datum) (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧
    (m.passesControl occurrence (m.receiver occurrence) ∨
      m.transitionsState occurrence (m.receiver occurrence)) ∧
    ∃ datum, m.securityCritical occurrence datum ∧ m.needed occurrence (m.receiver occurrence) datum ∧
      ¬ m.provided occurrence (m.receiver occurrence) datum

theorem completeSecurityState_excludes_1475
    {m : DataStatePropagation Occurrence Receiver Datum} {occurrence}
    (complete : ∀ datum, m.securityCritical occurrence datum →
      m.needed occurrence (m.receiver occurrence) datum → m.provided occurrence (m.receiver occurrence) datum) :
    ¬ IncompleteDataStatePropagation m occurrence := by
  rintro ⟨_, _, datum, critical, needed, absent⟩
  exact absent (complete datum critical needed)

theorem noHandoffOrTransition_excludes_1475
    {m : DataStatePropagation Occurrence Receiver Datum} {occurrence}
    (noControl : ¬ m.passesControl occurrence (m.receiver occurrence))
    (noTransition : ¬ m.transitionsState occurrence (m.receiver occurrence)) :
    ¬ IncompleteDataStatePropagation m occurrence :=
  fun defect => defect.2.1.elim noControl noTransition

end CWE
