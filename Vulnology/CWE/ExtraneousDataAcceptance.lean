import Vulnology.CWE.DataOriginItems

namespace CWE
open DataOrigin

/-- The primary inputs actually being processed, accompanying extra fields,
admission decisions and trusted uses refer to the same processing occurrence. -/
structure DataProcessing (F O : Type) where
  processing : List (Item F O)
  accompanying : List (Item F O)
  accepted : List (Item F O)
  treatedAsTrusted : List (Item F O)

def DataProcessing.admitsAsTrusted {F O : Type} (p : DataProcessing F O) (item : Item F O) : Prop :=
  item ∈ p.accepted ∧ item ∈ p.treatedAsTrusted

def AcceptanceOfExtraneousUntrustedData {F O : Type} (trusted : Item F O → Bool) (p : DataProcessing F O) : Prop :=
  (∃ base ∈ p.processing, trusted base = true) ∧
    ∃ extra ∈ p.accompanying, trusted extra = false ∧ p.admitsAsTrusted extra

instance {F O : Type} [DecidableEq F] [DecidableEq O] (trusted : Item F O → Bool) (p : DataProcessing F O) :
    Decidable (AcceptanceOfExtraneousUntrustedData trusted p) := by
  unfold AcceptanceOfExtraneousUntrustedData DataProcessing.admitsAsTrusted
  infer_instance

/-- A blanket admission policy specializes to each actual untrusted addition.
The trusted primary and a present extra prevent a vacuous witness. -/
theorem DataProcessing.blanket_admission {F O : Type} {trusted : Item F O → Bool} (p : DataProcessing F O)
    (primary : ∃ base ∈ p.processing, trusted base = true)
    (extra : ∃ x ∈ p.accompanying, trusted x = false)
    (blanket : ∀ x ∈ p.accompanying, trusted x = false → p.admitsAsTrusted x) :
    AcceptanceOfExtraneousUntrustedData trusted p := by
  obtain ⟨x, present, untrusted⟩ := extra
  exact ⟨primary, x, present, untrusted, blanket x present untrusted⟩

end CWE
