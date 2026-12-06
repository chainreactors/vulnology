namespace CWE.CrossDomainPolicy

/-- An occurrence fixes the protected destination, client, operation and
policy context. A listed peer can still be denied by the effective policy. -/
structure Model (Occurrence Policy Domain : Type) where
  deployed : Occurrence → Policy → Prop
  localDomain : Occurrence → Domain
  peer : Occurrence → Domain
  includes : Policy → Occurrence → Domain → Prop
  permission : Policy → Occurrence → Domain → Option Bool
  trusted : Occurrence → Domain → Option Bool

end CWE.CrossDomainPolicy

namespace CWE
variable {O P D : Type}

def PermissiveCrossDomainPolicy (m : CrossDomainPolicy.Model O P D) (o : O) : Prop :=
  m.peer o ≠ m.localDomain o ∧ m.trusted o (m.peer o) = some false ∧
    ∃ p, m.deployed o p ∧ m.includes p o (m.peer o) ∧ m.permission p o (m.peer o) = some true

namespace CrossDomainPolicy

structure Assessment where
  policy : String
  deployed : Option String
  target : String
  remote : String
  listed : List String
  checked : String
  permitted : Option Bool
  reviewed : String
  trust : Option Bool

def Assessment.model (a : Assessment) : Model Unit Unit String where
  deployed _ _ := a.deployed = some a.policy
  localDomain _ := a.target
  peer _ := a.remote
  includes _ _ d := d ∈ a.listed
  permission _ _ d := if d = a.checked then a.permitted else none
  trusted _ d := if d = a.reviewed then a.trust else none

theorem Assessment.finding_iff (a : Assessment) : PermissiveCrossDomainPolicy a.model () ↔
    a.remote ≠ a.target ∧ a.remote = a.reviewed ∧ a.trust = some false ∧
    a.deployed = some a.policy ∧ a.remote ∈ a.listed ∧ a.remote = a.checked ∧ a.permitted = some true := by
  by_cases review : a.remote = a.reviewed <;> by_cases check : a.remote = a.checked <;>
    simp [PermissiveCrossDomainPolicy,Assessment.model,review,check,and_assoc]

instance (a : Assessment) : Decidable (PermissiveCrossDomainPolicy a.model ()) :=
  decidable_of_iff _ a.finding_iff.symm

def allowed : Assessment := ⟨"reader",some "reader","catalog","studio",["studio"],"studio",some true,"studio",some false⟩

end CrossDomainPolicy
end CWE
