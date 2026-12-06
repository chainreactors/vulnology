import Vulnology.CWE.AuthenticationModel

/-! Actual or feasible identity establishment, distinct from a check result.
The actor, claim, material and establishment all belong to the SAME occurrence.
Legitimacy can include approved delegation; it is not merely identity equality.
`canPresent` is actor capability, not syntactic constructibility of model data. -/
namespace CWE

structure AuthenticationExecution (Site : Type u) (Identity : Type v) (Evidence : Type w) (Actor : Type x) where
  authentication : Authentication Site Identity Evidence
  actor : Site → Actor
  legitimate : Site → Actor → Identity → Prop
  feasible : Site → Prop
  canPresent : Site → Actor → Evidence → Prop
  establishes : Site → Identity → Prop

variable {Site : Type u} {Identity : Type v} {Evidence : Type w} {Actor : Type x}

/-- A claimed identity is actually established in this feasible required
occurrence using material the actor can present. This does not by itself say
whether the identity or this use of authenticated material is authorized. -/
abbrev AuthenticationExecution.EstablishedClaim
    (m : AuthenticationExecution Site Identity Evidence Actor) (site : Site) : Prop :=
  m.authentication.SiteApplies site ∧ m.feasible site ∧ ∃ identity,
    m.authentication.claimed site = some identity ∧
      m.canPresent site (m.actor site) (m.authentication.evidence site) ∧ m.establishes site identity

/-- Distinct execution occurrences may resolve to the same request/context
value. All fields use the same projection; request equality is not event identity. -/
def AuthenticationExecution.onOccurrences {Occurrence : Type y}
    (m : AuthenticationExecution Site Identity Evidence Actor) (resolve : Occurrence → Site) :
    AuthenticationExecution Occurrence Identity Evidence Actor where
  authentication := {
    inScope := fun occurrence => m.authentication.inScope (resolve occurrence)
    reached := fun occurrence => m.authentication.reached (resolve occurrence)
    required := fun occurrence => m.authentication.required (resolve occurrence)
    claimed := fun occurrence => m.authentication.claimed (resolve occurrence)
    evidence := fun occurrence => m.authentication.evidence (resolve occurrence)
    supports := fun occurrence => m.authentication.supports (resolve occurrence)
    check := fun occurrence => m.authentication.check (resolve occurrence) }
  actor := fun occurrence => m.actor (resolve occurrence)
  legitimate := fun occurrence => m.legitimate (resolve occurrence)
  feasible := fun occurrence => m.feasible (resolve occurrence)
  canPresent := fun occurrence => m.canPresent (resolve occurrence)
  establishes := fun occurrence => m.establishes (resolve occurrence)

theorem sufficientEnforcedAuthentication_excludes_unsupportedEstablishment
    {m : AuthenticationExecution Site Identity Evidence Actor} {site}
    (sufficient : m.authentication.CheckSufficient site)
    (enforced : ∀ identity, m.establishes site identity → m.authentication.check site = some true)
    (unsupported : ¬ m.authentication.Proven site) : ∀ identity, ¬ m.establishes site identity := by
  intro identity established
  exact unsupported (Decision.sound_accepted_implies_property sufficient (enforced identity established))

end CWE
