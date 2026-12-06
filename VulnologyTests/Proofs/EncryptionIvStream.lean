import Vulnology.CWE.EncryptionIvStream

namespace VulnologyTests.Proofs.EncryptionIvStream

theorem case_323_counter_induction : (
open CWE CWE.EncryptionIV in ∀ limit attempt, cursor limit attempt = min attempt limit
) :=
CWE.EncryptionIV.cursor_eq

theorem case_323_counter_no_wrap : (
open CWE CWE.EncryptionIV in ∀ limit (bound : limit ≤ 256) n, (next limit (cursor limit n)).2 = if n < limit then some n else none
) :=
CWE.EncryptionIV.emission

theorem case_323_counter_complete_key_lifetime : (
open CWE CWE.EncryptionIV in ∀ n (bound : n ≤ 256) d a b, ¬ ReusingNonceKeyPair ((Stream.counter n bound).model d) a b
) :=
CWE.EncryptionIV.counter_no_reuse

theorem case_1204_unique_counter_unpredictability_irrelevant : (
open CWE CWE.EncryptionIV in ∀ n (bound : n ≤ 256) d c, ¬ GenerationOfWeakInitializationVector ((Stream.counter n bound).model d) ((Stream.counter n bound).requirements d) c
) :=
CWE.EncryptionIV.counter_no_weak_iv

theorem case_1204_independent_random_generator_quality : (
open CWE CWE.EncryptionIV in ∀ enough (d : Draws) c, GenerationOfWeakInitializationVector ((Stream.random enough).model d) ((Stream.random enough).requirements d) c ↔ (d c).isSome = true ∧ enough = false
) :=
CWE.EncryptionIV.random_weak_iff

end VulnologyTests.Proofs.EncryptionIvStream
