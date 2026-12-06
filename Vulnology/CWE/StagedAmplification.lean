import Vulnology.CWE.EarlyAmplification
import Vulnology.CWE.ResourceAmplification
import Vulnology.CWE.PrimaryPasswordAuthentication

namespace CWE.StagedAmplification

open AuthenticationMethodUse (Role)

abbrev Calls (Method : Type) := List (Role × Method)

/-- This unit is one additional verifier invocation. The work inside a
verifier needs a different measurement. -/
def additionalCount (calls : Calls K) : Nat :=
  (calls.filter (fun call => decide (call.1 = .additional))).length

def exchange (calls : Calls K) (ceiling investment : Nat) (reachable requiresAuthority : Prop) :=
  ResourceExchange.metered () ⟨(), .consumed, additionalCount calls⟩ ceiling investment reachable requiresAuthority

/-- Events are sequential calls in the same invocation. The host specifies
which successful primary verifier, if any, establishes sufficient clearance
for this additional operation. A true final return is not a prior event. -/
def admission (calls : Calls K) (passed : Bool) (qualifies : K → Prop) (legitimate expensive : Prop) :
    OperationAdmission Unit Nat where
  performed _ t := ∃ method, calls[t]? = some (.additional, method)
  legitimate _ := legitimate
  expensive _ _ := expensive
  clearance _ _ c := passed = true ∧ ∃ method, calls[c]? = some (.primary, method) ∧ qualifies method
  order _ := ⟨Nat.lt, Nat.lt_irrefl, Nat.lt_trans⟩

def stages (enabled passed : Bool) (primary : K) (additional : Option K) : Calls K :=
  if enabled then [(.primary, primary)] ++
    (if passed then additional.toList.map (fun m => (.additional, m)) else []) else []

theorem count_stages (enabled passed : Bool) (primary : K) (additional : Option K) :
    additionalCount (stages enabled passed primary additional) =
      (if enabled && passed && additional.isSome then 1 else 0) := by
  cases enabled <;> cases passed <;> cases additional <;> rfl

theorem exchange_stages (enabled passed : Bool) (p : K) (a : Option K) (limit investment : Nat)
    (reachable requiresAuthority : Prop) :
    AsymmetricResourceConsumption (exchange (stages enabled passed p a) limit investment reachable requiresAuthority) ↔
      enabled = true ∧ passed = true ∧ a.isSome = true ∧ reachable ∧ limit = 0 ∧ investment = 0 ∧ ¬ requiresAuthority := by
  unfold exchange
  rw [ResourceExchange.metered_iff]
  simp only [count_stages]
  cases enabled <;> cases passed <;> cases a <;> simp [and_assoc, and_left_comm, and_comm, Nat.lt_one_iff]

private theorem no_additional {calls : Calls K} (absent : ∀ k, (.additional, k) ∉ calls)
    (passed qualifies legitimate expensive) : ¬ EarlyAmplification (admission calls passed qualifies legitimate expensive) := by
  rintro ⟨_, _, ⟨k, atSite⟩, _⟩
  exact absent k (List.mem_of_getElem? atSite)

private theorem pair_iff (p a : K) (qualifies : K → Prop) (legitimate expensive : Prop) :
    EarlyAmplification (admission [(.primary,p),(.additional,a)] true qualifies legitimate expensive) ↔
      legitimate ∧ expensive ∧ ¬ qualifies p := by
  constructor
  · rintro ⟨_, t, ⟨k, atSite⟩, legit, costly, absent⟩
    refine ⟨legit, costly, fun approved => absent ⟨0, ⟨rfl,p,rfl,approved⟩, ?_⟩⟩
    cases t with
    | zero => simp at atSite
    | succ t => exact Nat.zero_lt_succ _
  · rintro ⟨legit,costly,unqualified⟩
    refine ⟨(), 1, ⟨a,rfl⟩, legit, costly, ?_⟩
    rintro ⟨c, ⟨_, k, atSite, qualified⟩, prior⟩
    have z : c = 0 := Nat.lt_one_iff.mp prior
    subst c
    have same : p = k := (Prod.mk.inj (Option.some.inj atSite)).2
    exact unqualified (same ▸ qualified)

theorem admission_stages (enabled passed : Bool) (p : K) (a : Option K)
    (qualifies : K → Prop) (legitimate expensive : Prop) :
    EarlyAmplification (admission (stages enabled passed p a) passed qualifies legitimate expensive) ↔
      enabled = true ∧ passed = true ∧ a.isSome = true ∧ legitimate ∧ expensive ∧ ¬ qualifies p := by
  cases enabled <;> cases passed <;> cases a <;> simp only [stages, Bool.false_eq_true,
    if_true, if_false, Option.toList_none, Option.toList_some, List.map_nil, List.map_cons,
    List.append_nil, List.cons_append, List.nil_append, Option.isSome_none, Option.isSome_some,
    true_and, false_and, iff_false]
  all_goals first | exact pair_iff .. | exact no_additional (by simp) _ _ _ _

end CWE.StagedAmplification
