import Vulnology.CWE.PrimitiveImplementation

namespace VulnologyTests.Proofs.PrimitiveImplementation

theorem case_1240_nonstandard : (
open CWE CWE.PrimitiveImplementation in UseOfCryptographicPrimitiveWithRiskyImplementation (⟨some 1, some ⟨1,2,3⟩, [4]⟩ : Use Nat Nat Nat Nat) [⟨⟨1,2,3⟩,4,.nonstandard⟩]
) :=
by decide

theorem case_1240_unproven : (
open CWE CWE.PrimitiveImplementation in UseOfCryptographicPrimitiveWithRiskyImplementation (⟨some 1, some ⟨1,2,3⟩, [4]⟩ : Use Nat Nat Nat Nat) [⟨⟨1,2,3⟩,4,.unproven⟩]
) :=
by decide

theorem case_1240_disallowed : (
open CWE CWE.PrimitiveImplementation in UseOfCryptographicPrimitiveWithRiskyImplementation (⟨some 1, some ⟨1,2,3⟩, [4]⟩ : Use Nat Nat Nat Nat) [⟨⟨1,2,3⟩,4,.disallowed⟩]
) :=
by decide

theorem case_1240_noncompliant : (
open CWE CWE.PrimitiveImplementation in UseOfCryptographicPrimitiveWithRiskyImplementation (⟨some 1, some ⟨1,2,3⟩, [4]⟩ : Use Nat Nat Nat Nat) [⟨⟨1,2,3⟩,4,.noncompliant⟩]
) :=
by decide

theorem case_1240_same_algorithm_other_build : (
open CWE CWE.PrimitiveImplementation in ¬ UseOfCryptographicPrimitiveWithRiskyImplementation (⟨some 1, some ⟨1,2,5⟩, [4]⟩ : Use Nat Nat Nat Nat) [⟨⟨1,2,3⟩,4,.disallowed⟩]
) :=
by decide

theorem case_1240_other_algorithm : (
open CWE CWE.PrimitiveImplementation in ¬ UseOfCryptographicPrimitiveWithRiskyImplementation (⟨some 1, some ⟨1,5,3⟩, [4]⟩ : Use Nat Nat Nat Nat) [⟨⟨1,2,3⟩,4,.disallowed⟩]
) :=
by decide

theorem case_1240_other_primitive_needed : (
open CWE CWE.PrimitiveImplementation in ¬ UseOfCryptographicPrimitiveWithRiskyImplementation (⟨some 6, some ⟨1,2,3⟩, [4]⟩ : Use Nat Nat Nat Nat) [⟨⟨1,2,3⟩,4,.disallowed⟩]
) :=
by decide

theorem case_1240_no_cryptographic_need : (
open CWE CWE.PrimitiveImplementation in ¬ UseOfCryptographicPrimitiveWithRiskyImplementation (⟨none, some ⟨1,2,3⟩, [4]⟩ : Use Nat Nat Nat Nat) [⟨⟨1,2,3⟩,4,.disallowed⟩]
) :=
by decide

theorem case_1240_unselected : (
open CWE CWE.PrimitiveImplementation in ¬ UseOfCryptographicPrimitiveWithRiskyImplementation (⟨some 1, none, [4]⟩ : Use Nat Nat Nat Nat) [⟨⟨1,2,3⟩,4,.disallowed⟩]
) :=
by decide

theorem case_1240_different_standard_edition : (
open CWE CWE.PrimitiveImplementation in ¬ UseOfCryptographicPrimitiveWithRiskyImplementation (⟨some 1, some ⟨1,2,3⟩, [5]⟩ : Use Nat Nat Nat Nat) [⟨⟨1,2,3⟩,4,.disallowed⟩]
) :=
by decide

theorem case_1240_no_adverse_finding : (
open CWE CWE.PrimitiveImplementation in ¬ UseOfCryptographicPrimitiveWithRiskyImplementation (⟨some 1, some ⟨1,2,3⟩, [4]⟩ : Use Nat Nat Nat Nat) []
) :=
by decide

end VulnologyTests.Proofs.PrimitiveImplementation
