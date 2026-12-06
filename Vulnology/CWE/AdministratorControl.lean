namespace CWE

/-- A site fixes the product, environment, security feature and effective setting.
A route can represent a sequence of supported administrative actions. It delivers
a value if the administrator can establish that effective value by taking it. -/
structure SecurityAdministration (Site Actor Route Value : Type) where
  usesSecurityFeature : Site → Prop
  administrator : Site → Actor → Prop
  needed : Site → Value → Prop
  available : Site → Actor → Route → Prop
  delivers : Site → Route → Value → Prop

def SecurityAdministration.CanSet (m : SecurityAdministration S A R V) (s : S) (a : A) (v : V) :=
  ∃ route, m.available s a route ∧ m.delivers s route v

/-- CWE-671 at a particular environmental requirement. All supported routes
for this administrator at this site participate, including alternate interfaces. -/
def LackOfAdministratorControlOverSecurity (m : SecurityAdministration S A R V) (s : S) (a : A) (v : V) :=
  m.usesSecurityFeature s ∧ m.administrator s a ∧ m.needed s v ∧ ¬ m.CanSet s a v

namespace AdministratorControl

theorem available_route {m : SecurityAdministration S A R V} {s a v route}
    (available : m.available s a route) (effective : m.delivers s route v) :
    ¬ LackOfAdministratorControlOverSecurity m s a v :=
  fun finding => finding.2.2.2 ⟨route, available, effective⟩

theorem other_requirement {m : SecurityAdministration S A R V} {s a v}
    (notNeeded : ¬ m.needed s v) : ¬ LackOfAdministratorControlOverSecurity m s a v :=
  fun finding => notNeeded finding.2.2.1

end AdministratorControl
end CWE
