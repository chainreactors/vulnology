import Vulnology.CWE.ServerErrorDisplay

namespace VulnologyTests.Proofs.ServerErrorDisplay

theorem case_550_209 : (
open CWE CWE.ServerErrorDisplay in ∀ {R S C A I V : Type} {m : Model R S C A I V} {r s v}, ServerGeneratedSensitiveErrorMessage m r s v → SensitiveErrorMessage m.insertion r
) :=
fun bad => CWE.ServerErrorDisplay.to_209 bad

theorem case_550_no_display : (
open CWE CWE.ServerErrorDisplay in ∀ {R S C A I V : Type} {m : Model R S C A I V} {r s v}, (∀ a, ¬ m.displayedOn r a v) → ¬ ServerGeneratedSensitiveErrorMessage m r s v
) :=
fun hidden => CWE.ServerErrorDisplay.withheld hidden

theorem case_550_parent_withheld : (
open CWE CWE.ServerErrorDisplay in let e : Observation := ⟨true,true,false,true,true⟩; SensitiveErrorMessage e.model.insertion () ∧ ¬ ServerGeneratedSensitiveErrorMessage e.model () () ()
) :=
open CWE CWE.ServerErrorDisplay in undisplayed_parent

theorem case_550_different_artifact : (
open CWE CWE.ServerErrorDisplay in ∃ m : Model Unit Unit Unit Bool Unit Unit, SensitiveErrorMessage m.insertion () ∧ (∃ a, m.presents () () () a) ∧ ¬ ServerGeneratedSensitiveErrorMessage m () () ()
) :=
open CWE CWE.ServerErrorDisplay in separate_messages

theorem case_550_observation : (
open CWE CWE.ServerErrorDisplay in ∀ e : Observation, ServerGeneratedSensitiveErrorMessage e.model () () () ↔ e.generated ∧ e.issuerResponded ∧ e.displayed ∧ e.containsItem ∧ e.sensitive
) :=
open CWE CWE.ServerErrorDisplay in Observation.meaning_iff

end VulnologyTests.Proofs.ServerErrorDisplay
