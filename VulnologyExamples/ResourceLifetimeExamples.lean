import Vulnology.CWE.CWE664ResourceControl
import Vulnology.CWE.ResourceReleaseRules
import Vulnology.CWE.CWE672OperationAfterRelease
import Vulnology.CWE.ResourceTrace
import Vulnology.Mod.PointerHistory
import Vulnology.CWE.CWE416UseAfterFree

/-! Indexed recorded histories distinguish lifetime identity from address reuse.
The separate executable single-slot protocol reuses the existing transition
system to prove safety over every finite admitted execution. -/
namespace CWE.ResourceExamples

export ResourceTrace (Record recordAt history)
open scoped ResourceTrace

abbrev release (records : List Record) : ResourceRelease Nat (Fin records.length) where
  history := history records
  releaseDue := fun resource observed => ∃ ended : Fin records.length,
    ended.val < observed.val ∧ (recordAt records ended).ends resource = true
  correctRelease := fun resource moment => (recordAt records moment).correctRelease resource = true

abbrev memory (records : List Record) : MemoryManagement Nat (Fin records.length) Nat :=
  ResourceTrace.memoryManagement records (release records) fun lifetime observed =>
    ∃ freed : Fin records.length, freed.val ≤ observed.val ∧ (recordAt records freed).releases lifetime = true

abbrev handles (records : List Record) : HandleManagement Nat (Fin records.length) where
  release := release records
  opened := fun lifetime moment => recordAt records moment = .openHandle lifetime

abbrev pointers := @ResourceTrace.pointers

def leak : List Record := [.allocate 0 4096, .endLifetime 0, .observe]
def lateCleanup : List Record := [.allocate 0 4096, .endLifetime 0, .observe, .free 0 4096 true true]
def handleLeak : List Record := [.openHandle 0, .endLifetime 0, .observe]
def doubleFree : List Record := [.allocate 0 4096, .free 0 4096 true true, .free 0 4096 false false]
def stale : List Record :=
  [.allocate 0 4096, .free 0 4096 true true, .allocate 1 4096, .dereference 0 4096]
def reused : List Record :=
  [.allocate 0 4096, .free 0 4096 true true, .allocate 1 4096, .free 1 4096 true true]
def revoked : List Record := [.openHandle 0, .revoke 0, .reference 0 5]
def expired : List Record := [.openHandle 0, .expire 0, .reference 0 5]
def wrongRelease : List Record :=
  [.allocate 0 4096, .free 0 4096 true false, .endLifetime 0, .observe]
def nonFreeDeallocation : List Record := [.allocate 0 4096, .deallocate 0, .dereference 0 4096]

theorem resource_not_released : MissingResourceRelease (release leak) 0 ⟨2, by decide⟩ := by
  dsimp only [MissingResourceRelease, release, history, ResourceHistory.AtOrBefore]
  decide

theorem memory_not_reusable : MissingMemoryRelease (memory leak) 0 ⟨2, by decide⟩ :=
  ⟨resource_not_released, ⟨⟨0, by decide⟩, 4096, Or.inl (by decide), rfl⟩,
    by change ¬ ∃ freed : Fin 3, freed.val ≤ 2 ∧ (recordAt leak freed).releases 0 = true; decide⟩

theorem handle_not_released : MissingHandleRelease (handles handleLeak) 0 ⟨2, by decide⟩ := by
  refine ⟨?_, ⟨0, by decide⟩, Or.inl (by decide), rfl⟩
  dsimp only [MissingResourceRelease, release, history, ResourceHistory.AtOrBefore]
  decide

theorem later_release_does_not_fix_earlier_observation :
    MissingResourceRelease (release lateCleanup) 0 ⟨2, by decide⟩ ∧
      ¬ MissingResourceRelease (release lateCleanup) 0 ⟨3, by decide⟩ := by
  constructor
  · dsimp only [MissingResourceRelease, release, history, ResourceHistory.AtOrBefore]
    decide
  · intro h
    exact h.2.2.2.2 ⟨⟨3, by decide⟩, Or.inr rfl, rfl⟩

theorem grace_period_is_not_a_missed_deadline :
    ¬ MissingResourceRelease { release leak with releaseDue := fun _ _ => False } 0 ⟨2, by decide⟩ :=
  fun h => h.2.1

theorem actual_double_free : DoubleFree (memory doubleFree) 0 ⟨2, by decide⟩ :=
  ⟨trivial, ⟨0, by decide⟩, ⟨1, by decide⟩, 4096, 4096, rfl, by decide,
    ⟨true, true, rfl⟩, by decide, ⟨false, false, rfl⟩⟩

theorem stale_allocation_is_used : UseAfterFree (memory stale) 0 ⟨3, by decide⟩ :=
  ⟨trivial, ⟨0, by decide⟩, ⟨1, by decide⟩, 4096, 4096, rfl, by decide,
    rfl, by decide, Or.inr rfl⟩

theorem deallocation_need_not_be_free_call :
    UseAfterFree (memory nonFreeDeallocation) 0 ⟨2, by decide⟩ :=
  ⟨trivial, ⟨0, by decide⟩, ⟨1, by decide⟩, 4096, 4096, rfl, by decide,
    rfl, by decide, Or.inr rfl⟩

theorem stale_use_lifts_with_binding : OperationAfterRelease (history stale) 0 ⟨3, by decide⟩ :=
  useAfterFree_with_operation_binding_implies_operationAfterRelease stale_allocation_is_used
    (fun _ _ => rfl)

theorem stale_pointer_is_dereferenced : ExpiredPointerDereference (pointers stale) 0 ⟨3, by decide⟩ := by
  refine ⟨trivial, ⟨4096, rfl⟩, ?_, ⟨0, by decide⟩, by decide, ?_⟩
  · intro valid
    exact valid.2 ⟨⟨1, by decide⟩, by decide, Or.inl rfl⟩
  · change (∃ acquired : Fin 4, acquired.val ≤ 0 ∧ (recordAt stale acquired).acquires 0 = true) ∧
      ¬ ∃ invalidated : Fin 4, invalidated.val ≤ 0 ∧ (history stale).Invalidated 0 invalidated
    decide

theorem free_is_not_a_pointer_dereference :
    ¬ ExpiredPointerDereference (pointers stale) 0 ⟨1, by decide⟩ := by
  rintro ⟨_, ⟨address, called⟩, _⟩
  cases called

theorem revocation_without_free : OperationAfterRelease (history revoked) 0 ⟨2, by decide⟩ :=
  ⟨trivial, rfl, ⟨1, by decide⟩, by decide, Or.inr (Or.inr rfl)⟩

theorem expiration_without_free : OperationAfterRelease (history expired) 0 ⟨2, by decide⟩ :=
  ⟨trivial, rfl, ⟨1, by decide⟩, by decide, Or.inr (Or.inl rfl)⟩

theorem completed_but_incorrect_release :
    ImproperResourceRelease (release wrongRelease) 0 ⟨3, by decide⟩ ∧
      ¬ MissingResourceRelease (release wrongRelease) 0 ⟨3, by decide⟩ := by
  constructor
  · dsimp only [ImproperResourceRelease, release, history, ResourceHistory.AtOrBefore]
    decide
  · intro h
    exact h.2.2.2.2 ⟨⟨1, by decide⟩, Or.inl (by decide), rfl⟩

theorem address_reuse_is_not_double_free : ¬ DoubleFree (memory reused) 1 ⟨3, by decide⟩ := by
  rintro ⟨_, acquired, first, _, address, allocated, prior, called, firstPrior, _⟩
  have firstBound : first.val < 3 := firstPrior
  have acquiredBound : acquired.val < first.val := prior
  have options : acquired.val = 0 ∨ acquired.val = 1 := by omega
  rcases options with zero | one
  · have eq : acquired = (⟨0, by decide⟩ : Fin 4) := Fin.ext zero
    rw [eq] at allocated
    cases allocated
  · have eq : acquired = (⟨1, by decide⟩ : Fin 4) := Fin.ext one
    rw [eq] at allocated
    cases allocated

theorem one_free_is_not_double_free :
    ¬ DoubleFree (memory [.allocate 0 4096, .free 0 4096 true true]) 0 ⟨1, by decide⟩ := by
  rintro ⟨_, acquired, first, _, _, _, prior, _, firstPrior, _⟩
  have acquiredPrior : acquired.val < first.val := prior
  have firstBound : first.val < 1 := firstPrior
  omega

theorem memory_cleanup_excludes_memory_leak :
    ¬ MissingMemoryRelease (memory lateCleanup) 0 ⟨3, by decide⟩ :=
  fun h => later_release_does_not_fix_earlier_observation.2 h.1

theorem missing_resource_does_not_establish_handle_kind :
    MissingResourceRelease (release leak) 0 ⟨2, by decide⟩ ∧
      ¬ MissingHandleRelease (handles leak) 0 ⟨2, by decide⟩ := by
  refine ⟨resource_not_released, ?_⟩
  rintro ⟨_, opened, _, called⟩
  have noOpen : ¬ ∃ moment : Fin 3, recordAt leak moment = .openHandle 0 := by decide
  exact noOpen ⟨opened, called⟩

theorem invalidation_without_operation_is_not_use :
    ¬ OperationAfterRelease (history expired) 0 ⟨1, by decide⟩ := by
  intro h
  have impossible : false = true := h.2.1
  cases impossible

structure Machine where
  live : Bool
  generation : Nat
  bad : Bool

inductive Action where
  | acquire
  | release (generation : Nat)
  | use (generation : Nat)

def initial : Machine := ⟨false, 0, false⟩

def allowed (state : Machine) : Action → Prop
  | .acquire => state.live = false
  | .release generation | .use generation => state.live = true ∧ generation = state.generation

def effect (state : Machine) : Action → Machine
  | .acquire => if state.live then { state with bad := true }
      else { state with live := true, generation := state.generation + 1 }
  | .release generation =>
    { state with
      live := false
      bad := state.bad || !(state.live && generation == state.generation) }
  | .use generation => { state with
      bad := state.bad || !(state.live && generation == state.generation) }

abbrev guarded : ResourceProtocol Machine Action Unit where
  step := fun state event next => allowed state event ∧ next = effect state event
  inScope := fun _ _ => True
  controlled := fun state _ => state.bad = false

abbrev unguarded : ResourceProtocol Machine Action Unit :=
  { guarded with step := fun state event next => next = effect state event }

theorem allowed_effect_preserves_control {state : Machine} {event : Action}
    (permitted : allowed state event) (safe : state.bad = false) : (effect state event).bad = false := by
  cases event with
  | acquire =>
    change state.live = false at permitted
    simp [effect, permitted, safe]
  | release generation =>
    rcases permitted with ⟨live, generation⟩
    simp [effect, live, generation, safe]
  | use generation =>
    rcases permitted with ⟨live, generation⟩
    simp [effect, live, generation, safe]

theorem guarded_all_histories_safe : ¬ ImproperResourceControl guarded initial :=
  resourceInvariant_excludes_improperResourceControl guarded (fun _ _ => rfl) (by
    rintro state event next ⟨permitted, rfl⟩ safe resource _
    exact allowed_effect_preserves_control permitted (safe resource trivial))

theorem unguarded_loses_control : ImproperResourceControl unguarded initial := by
  refine ⟨[.acquire, .release 1, .use 1], ⟨false, 1, true⟩,
    .cons rfl (.cons rfl (.cons rfl (.nil _))), ?_⟩
  intro safe
  exact Bool.noConfusion (safe () trivial)

theorem old_generation_is_rejected_after_reuse :
    ¬ allowed (effect (effect (effect initial .acquire) (.release 1)) .acquire) (.use 1) ∧
      allowed (effect (effect (effect initial .acquire) (.release 1)) .acquire) (.use 2) := by
  change ¬ ((true : Bool) = true ∧ (1 : Nat) = 2) ∧ ((true : Bool) = true ∧ (2 : Nat) = 2)
  decide

end CWE.ResourceExamples
