import Vulnology.CWE.HttpInterpretation

namespace VulnologyTests.Proofs.HttpInterpretation

theorem case_444_route_and_views : (
open CWE CWE.HTTPInterpretation in ∀ {V B : Type} (p : Pair V) (extra : InterpretingInteraction Unit Node B Unit V), InconsistentInterpretationOfHTTPMessages p.route (p.bind extra) () () ↔ p.weakness
) :=
@CWE.HTTPInterpretation.Pair.weakness_iff

theorem case_444_ordinary_input : (
open CWE CWE.HTTPInterpretation in ∀ {V : Type} {p : Pair V}, p.exceptional = false → ¬ p.weakness
) :=
@CWE.HTTPInterpretation.Pair.ordinary_excludes

theorem case_444_view_agreement : (
open CWE CWE.HTTPInterpretation in ∀ {V : Type} {p : Pair V}, p.agrees → ¬ p.weakness
) :=
@CWE.HTTPInterpretation.Pair.agreement_excludes

theorem case_444_to_436 : (
open CWE CWE.HTTPInterpretation in ∀ {C E W B V : Type} {r : Route C E W} {i : InterpretingInteraction C E B W V} {c wire}, InconsistentInterpretationOfHTTPMessages r i c wire → (∀ a b, i.interprets c r.intermediary wire a → i.interprets c r.destination wire b → a ≠ b → ∃ op, i.produces c r.intermediary r.destination op ∧ i.actsOnPerception c r.intermediary r.destination wire a b op ∧ ¬ i.correct c r.intermediary r.destination op) → InterpretationConflict i c
) :=
@CWE.HTTPInterpretation.to_436

end VulnologyTests.Proofs.HttpInterpretation
