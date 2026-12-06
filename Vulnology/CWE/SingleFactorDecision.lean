import Vulnology.CWE.DecisionInput

namespace CWE

inductive SecurityFactorKind where
  | condition | objectIntegrity | entityIntegrity
  deriving DecidableEq

/-- A site binds one mechanism's final decision to a restricted target.
Cases distinguish security contexts fixed independently of factor values.
The host identifies factors and the sets of cases substantial for this target. -/
structure AccessDecision (Site Case Field Value Resource : Type) where
  inputs : DecisionInput (Site × Case) Field Value
  restrictedTarget : Site → Option Resource
  factor : Site → Field → Option SecurityFactorKind
  substantial : Site → (Case → Prop) → Prop

namespace AccessDecision

/-- The factor can switch a completed grant to denial with other fields fixed.
Its value suffices to compute the final answer on *every* feasible input of
this case, including inputs on which execution short-circuits. -/
def determines (m : AccessDecision S C F V R) (site : S) (c : C) (field : F) (answer : V → Bool) : Prop :=
  m.inputs.Applies (site, c) ∧
  (∃ grant deny, m.inputs.feasible (site, c) grant ∧ m.inputs.feasible (site, c) deny ∧
    DecisionInput.AgreeExcept field grant deny ∧
    m.inputs.check (site, c) grant = some true ∧ m.inputs.check (site, c) deny = some false) ∧
  ∀ v, m.inputs.feasible (site, c) v → m.inputs.check (site, c) v = some (answer (v field))

def decidesOn (m : AccessDecision S C F V R) (site : S) (field : F) (cases : C → Prop) : Prop :=
  (∃ c, cases c) ∧ ∃ answer, ∀ c, cases c → m.determines site c field answer

def reliesOn (m : AccessDecision S C F V R) (site : S) (field : F) : Prop :=
  m.decidesOn site field (fun c => m.inputs.inScope (site, c)) ∨
    ∃ cases, m.substantial site cases ∧ m.decidesOn site field cases

theorem determining_case {m : AccessDecision S C F V R} {site field}
    (relies : m.reliesOn site field) : ∃ c answer, m.determines site c field answer := by
  have extract (cases) (h : m.decidesOn site field cases) : ∃ c answer, m.determines site c field answer := by
    obtain ⟨⟨c, member⟩, answer, covers⟩ := h
    exact ⟨c, answer, covers c member⟩
  rcases relies with full | ⟨_, _, part⟩
  · exact extract _ full
  · exact extract _ part

end AccessDecision

def RelianceOnSingleFactorInSecurityDecision (m : AccessDecision S C F V R) (site : S) (target : R) : Prop :=
  m.restrictedTarget site = some target ∧
    ∃ field kind, m.factor site field = some kind ∧ m.reliesOn site field

theorem constant_access_excludes_single_factor {m : AccessDecision S C F V R} {site target}
    (constant : ∀ c x y, m.inputs.feasible (site, c) x → m.inputs.feasible (site, c) y →
      m.inputs.check (site, c) x = m.inputs.check (site, c) y) :
    ¬ RelianceOnSingleFactorInSecurityDecision m site target := by
  rintro ⟨_, field, _, _, reliance⟩
  obtain ⟨c, _, determines⟩ := AccessDecision.determining_case reliance
  obtain ⟨grant, deny, fg, fd, _, granted, denied⟩ := determines.2.1
  have equal := constant c grant deny fg fd
  rw [granted, denied] at equal
  cases equal

end CWE
