namespace CWE

/-- Component identity includes its release. Each model concerns one product
and review time; delegation is explicitly tied to an original developer. -/
structure ComponentMaintenance (Component Actor : Type) where
  relies : Component → Prop
  thirdParty : Component → Prop
  original : Component → Actor → Prop
  trustedProxy : Component → Actor → Actor → Prop
  activeSupport : Component → Actor → Prop
  activeMaintenance : Component → Actor → Prop

def ComponentMaintenance.authorized (m : ComponentMaintenance C A) (c : C) (a : A) : Prop :=
  m.original c a ∨ ∃ owner, m.original c owner ∧ m.trustedProxy c owner a

def ComponentMaintenance.serviced (m : ComponentMaintenance C A) (c : C) : Prop :=
  ∃ a, m.authorized c a ∧ (m.activeSupport c a ∨ m.activeMaintenance c a)

def UseOfUnmaintainedThirdPartyComponent (m : ComponentMaintenance C A) (c : C) : Prop :=
  m.relies c ∧ m.thirdParty c ∧ ¬ m.serviced c

theorem active_provider_excludes_1104 {m : ComponentMaintenance C A} {c a}
    (authorized : m.authorized c a) (active : m.activeSupport c a ∨ m.activeMaintenance c a) :
    ¬ UseOfUnmaintainedThirdPartyComponent m c := fun h => h.2.2 ⟨a, authorized, active⟩

end CWE
