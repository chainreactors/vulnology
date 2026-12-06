import Vulnology.CWE.CbcIv

namespace VulnologyTests.Proofs.CbcIv

theorem case_329_occurrence : (
open CWE CWE.EncryptionIV in ∀ {C K P V L : Type} (m : EncryptionVectorUse C K P V L) (cbc : P → Prop) (r : IVRequirements K P L) (c : C), GenerationOfPredictableIVWithCBCMode m cbc r c ↔ ∃ l, m.schemes.applied c l ∧ ∃ k p v, m.encrypts c k p v l ∧ cbc p ∧ ¬ r.sufficientlyUnpredictable k p l
) :=
fun _ _ _ _ => Iff.rfl

theorem case_329_cbc_law : (
open CWE CWE.EncryptionIV in ∀ enough d c, (Stream.random enough).predictableCBC d c ↔ (d c).isSome = true ∧ enough = false
) :=
fun enough d c => ((CWE.EncryptionIV.Stream.random enough).predictableCBC_iff d c).trans (CWE.EncryptionIV.random_weak_iff enough d c)

theorem case_329_different_vectors : (
open CWE CWE.EncryptionIV in let draws : Draws := fun n => if n = 0 then some 0 else some 1
draws 0 ≠ draws 1 ∧ (Stream.random false).predictableCBC draws 0 ∧ (Stream.random false).predictableCBC draws 1
) :=
CWE.EncryptionIV.different_draws_can_be_predictable

theorem case_329_gcm : (
open CWE CWE.EncryptionIV in ∀ n h d c, ¬ (Stream.counter n h).predictableCBC d c
) :=
fun n h d c bad => CWE.EncryptionIV.counter_no_weak_iv n h d c (((CWE.EncryptionIV.Stream.counter n h).predictableCBC_iff d c).mp bad)

theorem case_329_to_1204 : (
open CWE CWE.EncryptionIV in ∀ {C K P V L : Type} {m : EncryptionVectorUse C K P V L} {cbc : P → Prop} {r : IVRequirements K P L} {c}, GenerationOfPredictableIVWithCBCMode m cbc r c → (∀ p, cbc p → r.usesIV p ∧ r.requiresUnpredictable p) → GenerationOfWeakInitializationVector m r c
) :=
@CWE.EncryptionIV.CBC.weakIV

theorem case_329_unique_only : (
open CWE CWE.EncryptionIV in let m := samples (fun c => c / 2)
GenerationOfWeakInitializationVector m uniqueOnly 0 ∧ ¬ GenerationOfPredictableIVWithCBCMode m (fun _ => False) uniqueOnly 0
) :=
CWE.EncryptionIV.unique_shortfall_without_cbc

theorem case_329_to_573 : (
open CWE CWE.EncryptionIV in ∀ {C K P V L : Type} {m : EncryptionVectorUse C K P V L} {cbc : P → Prop} {r : IVRequirements K P L} {c}, GenerationOfPredictableIVWithCBCMode m cbc r c → ∀ {required : C → K → P → CallerSpecification.Origin → Prop}, (∀ k p v l, m.encrypts c k p v l → cbc p → ∃ origin, required c k p origin) → ImproperFollowingOfSpecificationByCaller (CBC.caller m cbc r required) c
) :=
@CWE.EncryptionIV.CBC.caller_violation

theorem case_329_no_caller_duty : (
open CWE CWE.EncryptionIV in let s := Stream.random false
let d : Draws := fun _ => some 0
s.predictableCBC d 0 ∧ ¬ ImproperFollowingOfSpecificationByCaller (CBC.caller (s.model d) (· = .cbc) (s.requirements d) (fun _ _ _ _ => False)) 0
) :=
CWE.EncryptionIV.predictable_without_caller_duty

end VulnologyTests.Proofs.CbcIv
