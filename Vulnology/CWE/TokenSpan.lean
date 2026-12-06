/-! A nonempty parser token sequence at an actual output position. This value
type does not assign a grammar role or assert a source/provenance relationship;
the consuming parser assessment must bind both to the same actual message. -/
namespace CWE

structure TokenSpan (Token : Type u) where
  spelling : List Token
  position : Nat
  deriving DecidableEq

def TokenSpan.Valid (fragment : TokenSpan Token) (extent : Nat) : Prop :=
  fragment.spelling ≠ [] ∧ fragment.position + fragment.spelling.length ≤ extent

end CWE
