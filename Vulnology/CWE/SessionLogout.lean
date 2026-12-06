import Vulnology.CWE.SessionModel

/-! Logout is an actual attempt concerning the SAME authenticated session.
The surrounding invalidation contract remains independent: logout support,
an inactive flag and client-side artifact deletion do not establish effective
termination. Source adapters must derive `attempted` from the executed operation,
not a label supplied with the conclusion. -/
namespace CWE

structure SessionLogoutInvalidation (Occurrence Session Identity Evidence Actor Moment : Type) where
  invalidation : SessionInvalidation Occurrence Session Identity Evidence Actor Moment
  attempted : Occurrence → Session → Prop

end CWE
