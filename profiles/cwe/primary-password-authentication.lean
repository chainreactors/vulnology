namespace CWE

/-- The host identifies password verifiers and the authentication role of a
call at the scoped site. A method can be primary and still require a second
step before identity establishment. -/
structure AuthenticationMethodUse (Site : Type u) (Method : Type v) where
  inScope : Site → Prop
  primaryUsed : Site → Method → Prop
  passwordSystem : Method → Prop

abbrev PasswordPrimaryAuthentication (m : AuthenticationMethodUse Site Method) (site : Site) : Prop :=
  m.inScope site ∧ ∃ method, m.primaryUsed site method ∧ m.passwordSystem method

namespace AuthenticationMethodUse

inductive Role where
  | primary | additional
  deriving DecidableEq

def ofCalls (password : Method → Prop) (scope : Site → Prop)
    (calls : Site → List (Role × Method)) : AuthenticationMethodUse Site Method where
  inScope := scope
  primaryUsed s method := (.primary, method) ∈ calls s
  passwordSystem := password

/-- The complete trace may contain any number of additional verifications. -/
theorem primary_then_additional {password : Method → Prop} {primary : Method}
    (additional : List Method) :
    PasswordPrimaryAuthentication (ofCalls password (fun _ : Unit => True)
      (fun _ => (.primary, primary) :: additional.map (fun m => (.additional, m)))) () ↔ password primary := by
  simp [PasswordPrimaryAuthentication, ofCalls]

theorem no_calls {password : Method → Prop} (scope : Site → Prop) (s : Site) :
    ¬ PasswordPrimaryAuthentication (ofCalls password scope (fun _ => [])) s := by
  simp [PasswordPrimaryAuthentication, ofCalls]

end AuthenticationMethodUse
end CWE
