import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken

/-! Macro, substitution and variable syntax share expansion assessment, while
retaining distinct lookup sources and actual resolved values. A missing result
records a real failed lookup, not an invented successful expansion. -/
namespace CWE

inductive ExpansionRole where
  | macro | substitution | variableName
  deriving DecidableEq

inductive ExpansionEffect (Token : Type u) (Name : Type v) where
  | macro (name : Name) (result : Option (List Token))
  | substitution (index : Nat) (argument : Option (List Token))
  | variableName (name : Name) (value : Option (List Token))
  | malformed (role : ExpansionRole)
  deriving DecidableEq

def ExpansionEffect.role {Token : Type u} {Name : Type v} : ExpansionEffect Token Name → ExpansionRole
  | .macro _ _ => .macro
  | .substitution _ _ => .substitution
  | .variableName _ _ => .variableName
  | .malformed role => role

abbrev ExpansionSyntax (Input : Type u) (Wire : Type v) (Meaning : Type w)
    (Token : Type x) (Name : Type y) := InterpretedSyntax Input Wire Meaning Token (ExpansionEffect Token Name)

variable {Input : Type u} {Wire : Type v} {Meaning : Type w} {Token : Type x} {Name : Type y}

def ExpansionSyntax.forRole (m : ExpansionSyntax Input Wire Meaning Token Name) (role : ExpansionRole) :
    ExpansionSyntax Input Wire Meaning Token Name :=
  { m with mustNeutralize := fun input use => use.effect.role = role ∧ m.mustNeutralize input use }

end CWE
