import Vulnology.CWE.ExecutableRegex

namespace VulnologyTests.Proofs.ExecutableRegex

theorem case_624_fixed_data_pattern : (
open CWE CWE.ExecutableRegex in ∀ {O P S C V : Type} {m : Application O P S C V} {o}, (∀ part, ¬ m.executablePart o (m.matching.expression o) part) → (∀ original v changed, ¬ m.insertModifier o original v changed) → ¬ ExecutableRegularExpressionError m o
) :=
CWE.ExecutableRegex.fixed_data_pattern

theorem case_624_same_command : (
open CWE CWE.ExecutableRegex in ∀ {O P S C V Meaning : Type} {m : Application O P S C V} {c : CommandFlow O P Meaning} {o}, ExecutableRegularExpressionError m o → c.elements.flow.inScope o → c.elements.received o → c.elements.externallyInfluenced o → c.elements.constructed o → (∀ p v, m.cause o p v → ∃ result, SpecialElementChange c.elements o p result ∧ c.interpretCommand (c.language o) p result) → CommandInjection c o
) :=
CWE.ExecutableRegex.to_77

end VulnologyTests.Proofs.ExecutableRegex
