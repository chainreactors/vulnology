import Vulnology.CWE.InterpretedSyntax
import Vulnology.CWE.SyntaxToken

/-! Actual whitespace interpretation is an observed state transition. The state
may represent fields, indentation, normalization or another host-approved grammar;
no fixed character set or universal delimiter effect is assumed. -/
namespace CWE

structure WhitespaceEffect (MachineState : Type u) where
  before : MachineState
  after : MachineState
  deriving DecidableEq

abbrev WhitespaceSyntax (Input : Type u) (Wire : Type v) (Meaning : Type w)
    (Token : Type x) (MachineState : Type y) :=
  InterpretedSyntax Input Wire Meaning Token (WhitespaceEffect MachineState)

end CWE
