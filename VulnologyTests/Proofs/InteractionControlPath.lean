import Vulnology.CWE.InteractionControlPath

namespace VulnologyTests.Proofs.InteractionControlPath

theorem case_799_excess_entry_count : (
open CWE in ∀ {L A C E : Type} [DecidableEq L] {m : InteractionFrequency A C E} {f : ControlFlow.Model C A Unit L} {a c} (entry : L) (steps : E → List L), f.inScope c → f.specified c a () → f.performs c a () ((m.events c).flatMap steps) → (∀ e ∈ m.events c, m.counts a c e = true → entry ∈ steps e) → (∀ path limit, m.maximum a c = some limit → f.conforms c a () path → path.count entry ≤ limit) → ImproperControlOfInteractionFrequency m a c → InsufficientControlFlowManagement f c
) :=
@CWE.excessive_interactions_reach_unexpected_path

end VulnologyTests.Proofs.InteractionControlPath
