/-! A code unit can remain literal data or be eligible for grammar syntax.
Encoding is shared; each consuming grammar determines the actual interpretation. -/
namespace CWE

inductive SyntaxToken (Data : Type u) where
  | literal (value : Data)
  | syntax (value : Data)
  deriving DecidableEq

def SyntaxToken.value : SyntaxToken Data → Data
  | .literal value | .syntax value => value

def SyntaxToken.raw (input : List Data) : List (SyntaxToken Data) := input.map SyntaxToken.syntax
def SyntaxToken.quoted (input : List Data) : List (SyntaxToken Data) := input.map SyntaxToken.literal

end CWE
