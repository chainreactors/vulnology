import Vulnology.CWE.AuthorizationRules
import Vulnology.CWE.Materials

/-! Executable lookup semantics. The check context is distinct from the context
of use so that wrong-subject, wrong-resource and stale-state checks remain
expressible. This is a model implementation, not an interpreter for host code. -/
namespace CWE.KeyLookup

universe u v w x

structure Context (State : Type u) (Actor : Type v) (Resource : Type w) where
  state : State
  actor : Actor
  resource : Resource

structure Implementation (State : Type u) (Actor : Type v) (Key : Type w)
    (Resource : Type x) where
  lookup : State → Key → Option Resource
  context : State → Actor → Key → Resource → Context State Actor Resource
  check : State → Actor → Resource → Option Bool
  gate : Option Bool → Bool

variable {State : Type u} {Actor : Type v} {Key : Type w} {Resource : Type x}

def requireAllow : Option Bool → Bool
  | some true => true
  | _ => false

theorem requireAllow_eq_true_iff (decision : Option Bool) :
    requireAllow decision = true ↔ decision = some true := by
  cases decision with
  | none => decide
  | some decision => cases decision <;> decide

def Implementation.decision (l : Implementation State Actor Key Resource)
    (state : State) (actor : Actor) (key : Key) (resource : Resource) : Option Bool :=
  let context := l.context state actor key resource
  l.check context.state context.actor context.resource

def Implementation.run (l : Implementation State Actor Key Resource)
    (state : State) (actor : Actor) (key : Key) : Option Resource :=
  (l.lookup state key).bind fun resource =>
    if l.gate (l.decision state actor key resource) then some resource else none

/-- Delivery entails both selection of this exact resource and passage through
the actual gate. Neither a successful check nor a successful lookup suffices. -/
theorem run_eq_some_iff (l : Implementation State Actor Key Resource)
    (state : State) (actor : Actor) (key : Key) (resource : Resource) :
    l.run state actor key = some resource ↔
      l.lookup state key = some resource ∧
        l.gate (l.decision state actor key resource) = true := by
  unfold Implementation.run
  cases found : l.lookup state key with
  | none => simp
  | some selected =>
    change (if l.gate (l.decision state actor key selected) = true
      then some selected else none) = some resource ↔
        some selected = some resource ∧
          l.gate (l.decision state actor key resource) = true
    by_cases pass : l.gate (l.decision state actor key selected) = true
    · simp only [if_pos pass, Option.some.injEq]
      constructor
      · intro same
        subst selected
        exact ⟨rfl, pass⟩
      · exact fun h => h.1
    · simp only [if_neg pass, reduceCtorEq, false_iff]
      rintro ⟨same, allowed⟩
      cases Option.some.inj same
      exact pass allowed

/-- Checker soundness alone does not establish access safety. The gate must
require an affirmative check, and the context checked must imply entitlement
in the context of use. Equality is sufficient but not necessary for the latter. -/
theorem run_respects_policy (l : Implementation State Actor Key Resource)
    (policy : State → Actor → Resource → Prop)
    (gate : ∀ decision, l.gate decision = true → decision = some true)
    (checker : ∀ state actor resource,
      l.check state actor resource = some true → policy state actor resource)
    (state : State) (actor : Actor)
    (context : ∀ key resource,
      let checked := l.context state actor key resource
      policy checked.state checked.actor checked.resource → policy state actor resource)
    {key : Key} {resource : Resource}
    (delivered : l.run state actor key = some resource) : policy state actor resource := by
  have passed := (run_eq_some_iff l state actor key resource).mp delivered
  exact context key resource (checker _ _ _ (gate _ passed.2))

/-- Bind operational delivery to the existing key-access interpretation. Policy
and evidence bindings are premises, never synthesized from candidate proofs. -/
theorem enforced_lookup_excludes_key_bypass
    (l : Implementation State Actor Key Resource) (state : State)
    (k : KeyAccess Actor Key Resource)
    (enforced : ∀ key resource,
      l.run state k.actor key = some resource → k.entitled resource)
    (delivery : ∀ key resource,
      k.accessible key resource → l.run state k.actor key = some resource)
    (resource : Resource) : ¬ UserControlledKeyBypass k resource :=
  enforcedEntitlement_excludes_userControlledKeyBypass
    (fun key resource access => enforced key resource (delivery key resource access)) resource

/-- A total, correct checker gives a correct authorization occurrence when it
is invoked on the actual context of use. Keep totality separate from fail-closed
delivery safety: a missing check can deny every request and still be CWE-862. -/
theorem bound_check_is_correct
    (l : Implementation State Actor Key Resource)
    (state : State) (actor : Actor) (key : Key) (resource : Resource)
    (a : Authorization Resource)
    (context : l.context state actor key resource = ⟨state, actor, resource⟩)
    (binding : a.check resource = l.decision state actor key resource)
    (checker : ∃ decision, l.check state actor resource = some decision ∧
      a.DecisionCorrect resource decision) : a.CheckCorrect resource := by
  rcases checker with ⟨decision, present, correct⟩
  refine ⟨decision, ?_, correct⟩
  rw [binding, Implementation.decision, context]
  exact present

end CWE.KeyLookup
