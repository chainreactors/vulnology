/-! Parser differences concern the same input, a shared format and a
security-relevant interpretation difference. Different outputs alone are not
sufficient. This capability relation does not require a downstream exploit or
an operation to have been authorized using either interpretation. -/
namespace CWE

structure ParserDifferential (Context : Type u) (Component : Type v) (Parser : Type w)
    (Format : Type x) (Input : Type y) (Meaning : Type z) where
  inScope : Context → Prop
  uses : Context → Component → Parser → Prop
  sharedFormat : Context → Component → Component → Format → Prop
  interprets : Context → Parser → Format → Input → Meaning → Prop
  securityDifference : Context → Input → Meaning → Meaning → Prop

variable {Context : Type u} {Component : Type v} {Parser : Type w}
  {Format : Type x} {Input : Type y} {Meaning : Type z}

/-- CWE-1471, Class, Incomplete. The two interpretations share their input
and format. A containment decision after parsing cannot erase this witness. -/
def InsufficientlyControlledParserDifferential
    (m : ParserDifferential Context Component Parser Format Input Meaning) (context : Context) : Prop :=
  m.inScope context ∧ ∃ left right first second format input a b,
    left ≠ right ∧ first ≠ second ∧
    m.uses context left first ∧ m.uses context right second ∧
    m.sharedFormat context left right format ∧
    m.interprets context first format input a ∧ m.interprets context second format input b ∧
    m.securityDifference context input a b

theorem no_security_difference_excludes_1471
    {m : ParserDifferential Context Component Parser Format Input Meaning} {context}
    (agree : ∀ input a b, ¬ m.securityDifference context input a b) :
    ¬ InsufficientlyControlledParserDifferential m context := by
  rintro ⟨_, _, _, _, _, _, input, a, b, _, _, _, _, _, _, _, different⟩
  exact agree input a b different

end CWE
