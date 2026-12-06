import Vulnology.CWE.DirectoryQueryAuthentication

namespace VulnologyTests.Proofs.DirectoryQueryAuthentication

theorem case_90_property_verification : (
open CWE CWE.DirectoryQuery in ∀ {I W M : Type} {q : QueryFlow I W M} {i} {claim : Prop} {check : Option Bool}, LDAPInjection q i → (QueryInjection q i → check = some true) → ¬ claim → ¬ Decision.Sound claim check
) :=
CWE.DirectoryQuery.unsound_verification

theorem case_90_identity_check : (
open CWE CWE.DirectoryQuery in ∀ {I W M S A E : Type} {q : QueryFlow I W M} {i} {m : Authentication S A E} {s : S}, LDAPInjection q i → m.Applies s → (QueryInjection q i → m.check s = some true) → ¬ m.Proven s → ImproperAuthentication m s
) :=
CWE.DirectoryQuery.accepted_unproved

theorem case_90_independent_check : (
open CWE CWE.DirectoryQuery in ∀ {S A E : Type} (m : Authentication S A E) (s : S), m.CheckSufficient s → LDAPInjection (differentAssertion.query language) () ∧ ¬ ImproperAuthentication m s
) :=
CWE.DirectoryQuery.independent_check

end VulnologyTests.Proofs.DirectoryQueryAuthentication
