import Vulnology.CWE.ArgumentDelimiters

namespace VulnologyTests.Proofs.ArgumentDelimiters

theorem case_88_decision : (
open CWE CWE.ArgumentDelimiter in ∀ o : Observation, o.finding ↔ o.separateComponent ∧ o.anotherControlSphere ∧ o.forCommand ∧ o.delimiterPresent ∧ o.groupingPreserved = some o.intended ∧ o.decoded ≠ some o.intended
) :=
CWE.ArgumentDelimiter.Observation.decision

theorem case_88_separated : (
open CWE CWE.ArgumentDelimiter in separated.finding
) :=
by decide

theorem case_88_grouped : (
open CWE CWE.ArgumentDelimiter in ¬ ({separated with decoded := some requested}).finding
) :=
by decide

theorem case_88_one_component : (
open CWE CWE.ArgumentDelimiter in ¬ ({separated with separateComponent := false}).finding
) :=
by decide

theorem case_88_one_sphere : (
open CWE CWE.ArgumentDelimiter in ¬ ({separated with anotherControlSphere := false}).finding
) :=
by decide

theorem case_88_data_record : (
open CWE CWE.ArgumentDelimiter in ¬ ({separated with forCommand := false}).finding
) :=
by decide

theorem case_88_no_delimiter : (
open CWE CWE.ArgumentDelimiter in ¬ ({separated with delimiterPresent := false}).finding
) :=
by decide

theorem case_88_no_grouping_cause : (
open CWE CWE.ArgumentDelimiter in ¬ ({separated with groupingPreserved := none}).finding
) :=
by decide

theorem case_88_to_77 : (
open CWE CWE.ArgumentDelimiter in ∀ {R : Type} {m : Model R} {r : R}, ImproperNeutralizationOfArgumentDelimiters m r → m.command.elements.received r → m.command.elements.externallyInfluenced r → CommandInjection m.command r
) :=
by intros R m r bad received external; exact CWE.ArgumentDelimiter.to_77 bad received external

theorem case_88_without_77 : (
open CWE CWE.ArgumentDelimiter in ({separated with externalInput := false}).finding ∧ ¬ CommandInjection ({separated with externalInput := false}).model.command ()
) :=
⟨CWE.ArgumentDelimiter.independentlyComposed.1, CWE.ArgumentDelimiter.independentlyComposed.2.1⟩

theorem case_88_to_74 : (
open CWE CWE.ArgumentDelimiter in ∀ {R : Type} {m : Model R} {r : R}, ImproperNeutralizationOfArgumentDelimiters m r → m.command.elements.received r → m.command.elements.externallyInfluenced r → DownstreamInjection m.command.elements r
) :=
by intros R m r bad received external; exact CWE.ArgumentDelimiter.to_74 bad received external

theorem case_88_without_74 : (
open CWE CWE.ArgumentDelimiter in ({separated with externalInput := false}).finding ∧ ¬ DownstreamInjection ({separated with externalInput := false}).model.command.elements ()
) :=
⟨CWE.ArgumentDelimiter.independentlyComposed.1, CWE.ArgumentDelimiter.independentlyComposed.2.2⟩

end VulnologyTests.Proofs.ArgumentDelimiters
