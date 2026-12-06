import Vulnology.CWE.CryptographicMethod

namespace VulnologyTests.Proofs.CryptographicMethod

theorem case_327_broken_protocol : (
open CWE CWE.CryptographicMethod in UseOfBrokenOrRiskyCryptographicAlgorithm (⟨some (.protocol 1), [1]⟩ : Use Nat Nat Nat) [⟨.protocol 1,1,.broken⟩]
) :=
by decide

theorem case_327_risky_algorithm : (
open CWE CWE.CryptographicMethod in UseOfBrokenOrRiskyCryptographicAlgorithm (⟨some (.algorithm 1), [1]⟩ : Use Nat Nat Nat) [⟨.algorithm 1,1,.risky⟩]
) :=
by decide

theorem case_327_acceptable_protocol : (
open CWE CWE.CryptographicMethod in ¬ UseOfBrokenOrRiskyCryptographicAlgorithm (⟨some (.protocol 1), [1]⟩ : Use Nat Nat Nat) [⟨.protocol 1,1,.acceptable⟩]
) :=
by decide

theorem case_327_supported_never_used : (
open CWE CWE.CryptographicMethod in ¬ UseOfBrokenOrRiskyCryptographicAlgorithm (⟨none, [1]⟩ : Use Nat Nat Nat) [⟨.algorithm 1,1,.broken⟩]
) :=
by decide

theorem case_327_protocol_not_algorithm : (
open CWE CWE.CryptographicMethod in ¬ UseOfBrokenOrRiskyCryptographicAlgorithm (⟨some (.protocol 1), [1]⟩ : Use Nat Nat Nat) [⟨.algorithm 1,1,.broken⟩]
) :=
by decide

theorem case_327_different_parameter_set : (
open CWE CWE.CryptographicMethod in ¬ UseOfBrokenOrRiskyCryptographicAlgorithm (⟨some (.algorithm 2), [1]⟩ : Use Nat Nat Nat) [⟨.algorithm 1,1,.broken⟩]
) :=
by decide

theorem case_327_superseded_review : (
open CWE CWE.CryptographicMethod in ¬ UseOfBrokenOrRiskyCryptographicAlgorithm (⟨some (.algorithm 1), [2]⟩ : Use Nat Nat Nat) [⟨.algorithm 1,1,.risky⟩,⟨.algorithm 1,2,.acceptable⟩]
) :=
by decide

end VulnologyTests.Proofs.CryptographicMethod
