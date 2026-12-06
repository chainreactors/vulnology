/-! Actual cookie use and attributes, shared by the independent CWE leaves.
These are known actual attributes, not absence-of-observation defaults.
An observation interpreter must reject unknown records before constructing a
model. Scope, sensitive information and context policy are host-approved. -/
namespace CWE

structure CookieAttributes (SameSite : Type) where
  secure : Bool
  httpOnly : Bool
  sameSite : Option SameSite
  deriving DecidableEq

structure CookieEvent (Request Cookie CookieContext Information SameSite : Type) where
  request : Request
  cookie : Cookie
  context : CookieContext
  information : Information
  attributes : CookieAttributes SameSite

structure CookieSecurity (Occurrence Request Cookie CookieContext Information SameSite : Type) where
  inScope : Occurrence → Prop
  reached : Occurrence → Prop
  event : Occurrence → Option (CookieEvent Request Cookie CookieContext Information SameSite)
  uses : Occurrence → Request → Cookie → CookieContext → Information → Prop
  sensitive : Information → Prop
  httpsSession : Request → CookieContext → Prop
  insecureSameSite : CookieContext → SameSite → Prop

abbrev CookieSecurity.Applies
    (m : CookieSecurity Occurrence Request Cookie CookieContext Information SameSite)
    (occurrence : Occurrence) (event : CookieEvent Request Cookie CookieContext Information SameSite) : Prop :=
  m.inScope occurrence ∧ m.reached occurrence ∧ m.event occurrence = some event ∧
    m.uses occurrence event.request event.cookie event.context event.information

abbrev CookieSecurity.SensitiveUse
    (m : CookieSecurity Occurrence Request Cookie CookieContext Information SameSite)
    (occurrence : Occurrence) (event : CookieEvent Request Cookie CookieContext Information SameSite) : Prop :=
  m.Applies occurrence event ∧ m.sensitive event.information

end CWE
