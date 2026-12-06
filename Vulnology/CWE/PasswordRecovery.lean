import Vulnology.CWE.PasswordSettingModel
import Vulnology.CWE.CredentialAcquisitionModel

/-! Forgotten-password recovery has several independent failure mechanisms.
Question acquisition, message delivery, actual reset effects and original
secret transmission are not interchangeable. Reset entries denote distinct
actual occurrences; list completeness and causality are host obligations. -/
namespace CWE

structure RecoveryLimit where
  width : Nat
  budget : Nat
  deriving DecidableEq

structure RecoveryResetEvent (Identity : Type u) (Actor : Type v) where
  target : Identity
  actor : Actor
  moment : Nat
  committed : Bool
  deriving DecidableEq

def recentRecoveryResets [DecidableEq Identity] [DecidableEq Actor]
    (events : List (RecoveryResetEvent Identity Actor)) (target : Identity) (actor : Actor)
    (now : Nat) (limit : RecoveryLimit) : Nat :=
  events.countP fun event => decide (event.target = target ∧ event.actor = actor ∧ event.committed = true ∧
    event.moment ≤ now ∧ now < event.moment + limit.width)

structure PasswordRecovery (Site : Type u) (Identity : Type v) (Evidence : Type w)
    (Actor : Type x) (Address : Type y) (Credential : Type z) (Plan : Type a) where
  setting : PasswordSetting Site Identity Evidence
  forgotten : Site → Prop
  withoutOriginal : Site → Prop
  answers : CredentialAcquisition Site Unit Credential Plan
  questionAuthenticates : Site → Credential → Prop
  questionFor : Site → Identity
  delivered : Site → Address → Credential → Prop
  recoveryMaterial : Site → Identity → Credential → Prop
  approvedRecipient : Site → Identity → Address → Prop
  original : Site → Option (Identity × Credential)
  actor : Site → Actor
  attacker : Site → Prop
  canInitiate : Site → Prop
  executedHistory : Site → Prop
  events : Site → List (RecoveryResetEvent Identity Actor)
  now : Site → Nat
  limit : Site → Option RecoveryLimit
  short : Site → Prop
  causallyDenied : Site → Prop

abbrev PasswordRecovery.Applies (m : PasswordRecovery Site Identity Evidence Actor Address Credential Plan)
    (site : Site) : Prop := m.setting.Applies site ∧ m.forgotten site ∧ m.withoutOriginal site

abbrev WeakRecoveryQuestion (m : PasswordRecovery Site Identity Evidence Actor Address Credential Plan)
    (site : Site) : Prop :=
  m.questionFor site = m.setting.target site ∧ ∃ answer,
    m.questionAuthenticates site answer ∧ m.answers.use.Used site answer ∧ m.answers.Obtainable site answer

abbrev RecoveryMisdelivery (m : PasswordRecovery Site Identity Evidence Actor Address Credential Plan)
    (site : Site) : Prop := ∃ address material,
  m.delivered site address material ∧ m.recoveryMaterial site (m.setting.target site) material ∧
    ¬ m.approvedRecipient site (m.setting.target site) address

abbrev RecoveryOriginalPasswordSent (m : PasswordRecovery Site Identity Evidence Actor Address Credential Plan)
    (site : Site) : Prop := ∃ address original,
  m.original site = some (m.setting.target site, original) ∧ m.delivered site address original

abbrev RecoveryResetDenial [DecidableEq Identity] [DecidableEq Actor]
    (m : PasswordRecovery Site Identity Evidence Actor Address Credential Plan) (site : Site) : Prop :=
  m.attacker site ∧ m.canInitiate site ∧ m.executedHistory site ∧
    m.setting.changed site ∧ m.causallyDenied site ∧ m.short site ∧ ∃ limit,
    m.limit site = some limit ∧ 0 < limit.width ∧
      limit.budget < recentRecoveryResets (m.events site) (m.setting.target site) (m.actor site) (m.now site) limit

end CWE
