import Vulnology.CWE.ChannelObservation

namespace VulnologyTests.Proofs.ChannelObservation

theorem case_514_use : (
open CWE CWE.Channel in ∀ {R F A V P : Type} {m : Use R F A V P} {p s r a b}, m.Transfer p s r a b ↔ m.intended p s r a b = some false ∧ m.controls p s a b ∧ (m.difference p).Pair r a b
) :=
Iff.rfl

theorem case_514_attributed : (
open CWE CWE.Channel in ∀ {R F A V P : Type} {m : Use R F A V P} {p s r a b}, (m.difference p).Pair r a b → m.intended p s r a b = some false → m.controls p s a b → CovertChannel m
) :=
CWE.Channel.from_pair

theorem case_514_designer_intended : (
open CWE CWE.Channel in ∀ {R F A V P : Type} {m : Use R F A V P} {p s r a b}, m.intended p s r a b = some true → ¬ m.Transfer p s r a b
) :=
fun h => CWE.Channel.design_required (by rw [h]; decide)

theorem case_514_designer_unknown : (
open CWE CWE.Channel in ∀ {R F A V P : Type} {m : Use R F A V P} {p s r a b}, m.intended p s r a b = none → ¬ m.Transfer p s r a b
) :=
fun h => CWE.Channel.design_required (by rw [h]; decide)

theorem case_514_sender_required : (
open CWE CWE.Channel in ∀ {R F A V P : Type} {m : Use R F A V P} {p s r a b}, ¬ m.controls p s a b → ¬ m.Transfer p s r a b
) :=
CWE.Channel.sender_required

theorem case_514_uniform : (
open CWE CWE.Channel in ∀ {R F A V P : Type} {m : Use R F A V P} {p s r a b}, ((m.difference p).intendedSame r a b → (m.difference p).observation r a = (m.difference p).observation r b) → ¬ m.Transfer p s r a b
) :=
CWE.Channel.uniform_excludes_transfer

theorem case_514_permission_independent : (
open CWE CWE.Channel in ∀ {R F A V P : Type} (m : Use R F A V P) (decideAccess : A → F → Option Bool), CovertChannel {m with difference := fun p => {m.difference p with authorization := decideAccess}} ↔ CovertChannel m
) :=
fun _ _ => Iff.rfl

theorem case_385_timed_evidence : (
open CWE CWE.Channel in ∀ {R F A V P : Type} (m : Timing R F A V P) (p : P) (r : A) (a : R), m.Temporal p r a ↔ m.protectedFact ((m.use.difference p).fact a) ∧ ∃ v, m.temporalView p a = some v ∧ (m.use.difference p).observation r a = some v
) :=
fun _ _ _ _ => Iff.rfl

theorem case_385_to_514 : (
open CWE CWE.Channel in ∀ {R F A V P : Type} {m : Timing R F A V P}, CovertTimingChannel m → CovertChannel m.use
) :=
CWE.Channel.timing_to_channel

theorem case_385_without_timing : (
open CWE CWE.Channel in ∀ {R F A V P : Type} (m : Use R F A V P), CovertChannel m → CovertChannel m ∧ ¬ CovertTimingChannel (⟨m, fun _ _ => none, fun _ => True⟩ : Timing R F A V P)
) :=
CWE.Channel.without_timing

theorem case_515_store_evidence : (
open CWE CWE.Channel in ∀ {R F A V P C : Type} (m : Storage R F A V P C) (p : P) (s r : A) (a : R) (c : C), m.Stored p s r a c ↔ ∃ v, (m.use.difference p).observation r a = some v ∧ m.readFrom p a s r c v ∧ m.representedOnPurpose p a s c v ((m.use.difference p).fact a)
) :=
fun _ _ _ _ _ _ => Iff.rfl

theorem case_515_to_514 : (
open CWE CWE.Channel in ∀ {R F A V P C : Type} {m : Storage R F A V P C}, CovertStorageChannel m → CovertChannel m.use
) :=
CWE.Channel.storage_to_channel

theorem case_515_without_storage : (
open CWE CWE.Channel in ∀ {R F A V P C : Type} (m : Use R F A V P), CovertChannel m → CovertChannel m ∧ ¬ CovertStorageChannel (⟨m, fun _ _ _ _ (_ : C) _ => False, fun _ _ _ _ _ _ => True⟩ : Storage R F A V P C)
) :=
CWE.Channel.without_storage

theorem case_515_ordinary : (
open CWE CWE.Channel in ∀ {R F A V P C : Type} {m : Storage R F A V P C}, (∀ p a s c v f, ¬ m.representedOnPurpose p a s c v f) → ¬ CovertStorageChannel m
) :=
CWE.Channel.no_deliberate_storage

theorem case_515_no_read : (
open CWE CWE.Channel in ∀ {R F A V P C : Type} {m : Storage R F A V P C}, (∀ p a s r c v, ¬ m.readFrom p a s r c v) → ¬ CovertStorageChannel m
) :=
CWE.Channel.no_store_reads

theorem case_385_elapsed : (
open CWE CWE.Channel in ∀ {R F A V P : Type} {m : Timing R F A V P} {p s r a b} (e : TimingDifference R F A V), e.difference = m.use.difference p → e.difference.Pair r a b → m.use.intended p s r a b = some false → m.use.controls p s a b → (∀ x, e.completed x → e.difference.observation r x = some (e.elapsed x) ∧ m.temporalView p x = some (e.elapsed x)) → e.completed a ∧ e.completed b → (∀ x, e.securityRelevant (e.difference.fact x) → m.protectedFact ((m.use.difference p).fact x)) → e.securityRelevant (e.difference.fact a) ∧ e.securityRelevant (e.difference.fact b) → CovertTimingChannel m
) :=
CWE.Channel.from_elapsed

end VulnologyTests.Proofs.ChannelObservation
