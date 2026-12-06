import Vulnology.CWE.SourceSizedAccess

namespace VulnologyTests.Proofs.SourceSizedAccess

theorem case_806_decision : (
open CWE CWE.SourceSizedAccess in ∀ o : Observation, o.finding ↔ o.distinctObjects ∧ o.operand = .source ∧ o.target.requested = o.sourceExtent ∧ 0 < o.target.observed ∧ o.possible.violated = true
) :=
CWE.SourceSizedAccess.Observation.decision

theorem case_806_admitted_read : (
open CWE CWE.SourceSizedAccess in partialRead.finding
) :=
by decide

theorem case_806_equal_number_without_origin : (
open CWE CWE.SourceSizedAccess in ¬ ({partialRead with operand := .independent}).finding
) :=
by decide

theorem case_806_target_origin : (
open CWE CWE.SourceSizedAccess in ¬ ({partialRead with operand := .destination}).finding
) :=
by decide

theorem case_806_same_object : (
open CWE CWE.SourceSizedAccess in ¬ ({partialRead with distinctObjects := false}).finding
) :=
by decide

theorem case_806_different_source_size : (
open CWE CWE.SourceSizedAccess in ¬ ({partialRead with sourceExtent := 4}).finding
) :=
by decide

theorem case_806_not_performed : (
open CWE CWE.SourceSizedAccess in ¬ (⟨⟨2, 0, 3, 0, 2, false, by decide⟩, 3, true, .source, 3, by decide⟩ : Observation).finding
) :=
by decide

theorem case_806_checked_range : (
open CWE CWE.SourceSizedAccess in ¬ (⟨⟨2, 0, 3, 1, 2, false, by decide⟩, 3, true, .source, 2, by decide⟩ : Observation).finding
) :=
by decide

theorem case_806_sufficient_target : (
open CWE CWE.SourceSizedAccess in ¬ (⟨⟨3, 0, 3, 1, 2, false, by decide⟩, 3, true, .source, 3, by decide⟩ : Observation).finding
) :=
by decide

theorem case_806_realized_write : (
open CWE CWE.SourceSizedAccess in (⟨⟨2, 0, 3, 3, 2, true, by decide⟩, 3, true, .source, 3, by decide⟩ : Observation).finding ∧ IncorrectBufferAccessLength (⟨⟨2, 0, 3, 3, 2, true, by decide⟩, 3, true, .source, 3, by decide⟩ : Observation).target.model ()
) :=
⟨by decide, (⟨⟨2, 0, 3, 3, 2, true, by decide⟩, 3, true, .source, 3, by decide⟩ : CWE.SourceSizedAccess.Observation).target.violated_iff.mp rfl⟩

theorem case_806_without_805 : (
open CWE CWE.SourceSizedAccess in partialRead.finding ∧ ¬ IncorrectBufferAccessLength partialRead.target.model ()
) :=
CWE.SourceSizedAccess.possible_before_actual

theorem case_806_to_805 : (
open CWE CWE.SourceSizedAccess in ∀ {R B O S : Type} {m : SourceSizedAccess R B O S} {r : R}, BufferAccessUsingSizeOfSourceBuffer m r → (∀ op src dst t i, m.RiskAt r op src dst t i → m.sequence.performs r op dst t i ∧ ¬ m.sequence.approvedLength r op dst t.length ∧ ∃ approved, m.sequence.approvedLength r op dst approved ∧ approved ≤ i) → IncorrectBufferAccessLength m.sequence r
) :=
by intros R B O S m r bad actual; exact CWE.SourceSizedAccess.to_805 bad actual

end VulnologyTests.Proofs.SourceSizedAccess
