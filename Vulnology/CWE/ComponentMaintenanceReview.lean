import Vulnology.Theories.Material
import Vulnology.CWE.ComponentMaintenance

namespace CWE.ComponentMaintenance

structure ProviderActivity where
  actor : String
  supports : Bool
  maintains : Bool
  deriving Lean.FromJson

structure Review where
  thirdParty : Bool
  owner : String
  proxies : List String
  delegatesComplete : Bool
  activity : List ProviderActivity
  deriving Lean.FromJson

def Review.authorizes (r : Review) (actor : String) := decide (actor = r.owner ∨ actor ∈ r.proxies)

def Review.model (r : Review) : ComponentMaintenance Unit String where
  relies _ := True
  thirdParty _ := r.thirdParty = true
  original _ a := a = r.owner
  trustedProxy _ o a := o = r.owner ∧ a ∈ r.proxies
  activeSupport _ a := ∃ row ∈ r.activity, row.actor = a ∧ row.supports = true
  activeMaintenance _ a := ∃ row ∈ r.activity, row.actor = a ∧ row.maintains = true

def Review.hasProvider (r : Review) := r.activity.any fun row =>
  r.authorizes row.actor && (row.supports || row.maintains)

theorem Review.provider_iff (r : Review) : r.hasProvider = true ↔ r.model.serviced () := by
  have auth (a) : r.authorizes a = true ↔ r.model.authorized () a := by
    simp [Review.authorizes, ComponentMaintenance.authorized, Review.model]
  simp only [hasProvider, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, auth]
  constructor
  · rintro ⟨row, mem, allowed, hs | hm⟩
    · exact ⟨row.actor, allowed, Or.inl ⟨row, mem, rfl, hs⟩⟩
    · exact ⟨row.actor, allowed, Or.inr ⟨row, mem, rfl, hm⟩⟩
  · rintro ⟨_, allowed, ⟨row, mem, rfl, h⟩ | ⟨row, mem, rfl, h⟩⟩
    · exact ⟨row, mem, allowed, Or.inl h⟩
    · exact ⟨row, mem, allowed, Or.inr h⟩

abbrev Review.meaning (r : Review) := UseOfUnmaintainedThirdPartyComponent r.model ()
def Review.test (r : Review) := r.thirdParty && !r.hasProvider

theorem Review.correct (r : Review) : r.test = true ↔ r.meaning := by
  change _ ↔ True ∧ r.thirdParty = true ∧ ¬ r.model.serviced ()
  rw [← r.provider_iff]
  simp [test]

inductive Error where | invalidProvider | duplicateProvider | openDelegation | missingActivity (actor : String)
  deriving DecidableEq

/-- Presence needs one authorized provider. Absence needs a closed delegation
roster and an explicit support and maintenance observation for each authority. -/
private def Review.missing (r : Review) : Option String :=
  (r.owner :: r.proxies).find? (fun a => !(r.activity.map (·.actor)).contains a)

def Review.check (r : Review) : Except Error Review :=
  let actors := r.activity.map (·.actor)
  if r.owner.isEmpty || r.proxies.any String.isEmpty || actors.any String.isEmpty then .error .invalidProvider
  else if !r.proxies.Nodup || !actors.Nodup then .error .duplicateProvider
  else if !r.test then .ok r
  else if !r.delegatesComplete then .error .openDelegation
  else match r.missing with
    | some a => .error (.missingActivity a)
    | none => .ok r

theorem Review.checked_absence {r : Review} (checked : r.check = .ok r) (unmaintained : r.test = true) :
    r.delegatesComplete = true ∧ ∀ a ∈ r.owner :: r.proxies, ∃ row ∈ r.activity, row.actor = a := by
  dsimp only [check] at checked
  simp only [unmaintained, Bool.not_true, Bool.false_eq_true, if_false] at checked
  split at checked <;> try contradiction
  split at checked <;> try contradiction
  cases closed : r.delegatesComplete <;> simp [closed] at checked
  refine ⟨rfl, ?_⟩
  cases missing : r.missing with
  | some actor => simp [missing] at checked
  | none =>
    intro actor authorized
    have member := List.find?_eq_none.mp missing actor authorized
    simpa using member

end CWE.ComponentMaintenance
