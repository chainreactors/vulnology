/-! Executable input-dependence fixture. `verified` is the actual approved
credential verifier's result for this authentication context, outside the
mutable input map. No claimant-supplied field can set it. IP/Referer/identity
are represented as opaque values; this is not an HTTP or address parser. -/
namespace CWE.AuthenticationDataProtocol

inductive Field where
  | address | referer | identity | diagnostic
  deriving DecidableEq

structure Context where
  expected : Nat
  verified : Bool
  frozen : Bool
  deriving DecidableEq

abbrev Values := Field → Nat
abbrev Checker := Context → Values → Option Bool

def repaired (context : Context) (_ : Values) : Option Bool := some context.verified

def byAddress (context : Context) (values : Values) : Option Bool :=
  some (values .address == context.expected)

def byReferer (context : Context) (values : Values) : Option Bool :=
  some (values .referer == context.expected)

def byIdentity (context : Context) (values : Values) : Option Bool :=
  some (values .identity == context.expected)

def changeOnly (values : Values) (field : Field) (value : Nat) : Values :=
  fun other => if other = field then value else values other

end CWE.AuthenticationDataProtocol
