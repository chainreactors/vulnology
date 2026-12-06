import Vulnology.Theories.Material
import Vulnology.Theories.SourceByteSpan

namespace CWE.ClassRelations.Source

structure File where
  revision : String
  text : String

structure ClassDeclaration where
  site : Nat
  name : String
  name_byte : Nat
  end_byte : Nat
  base : Option Nat
  deriving BEq, Lean.FromJson

structure MemberDeclaration where
  site : Nat
  name : String
  owner : Nat
  kind : String
  end_byte : Nat
  deriving BEq, Lean.FromJson

private def classEndsAt (text : String) (endByte : Nat) : Bool :=
  (SourceByteSpan.mk (endByte - 1) endByte).read text == some "}"

def checkClasses (classes : List ClassDeclaration) (file : File) : Except Nat Unit := do
  let mut previousEnd := 0
  let mut prior : List ClassDeclaration := []
  for row in classes do
    if !(previousEnd ≤ row.site && row.site < row.name_byte &&
        row.name_byte + row.name.utf8ByteSize < row.end_byte) ||
        !classEndsAt file.text row.end_byte ||
        !SourceByteSpan.identifier file.text row.name_byte row.name || prior.any (fun other => other.name == row.name) then throw row.site
    if row.base.any (fun base => !(prior.any fun other => other.site == base)) then throw row.site
    prior := row :: prior
    previousEnd := row.end_byte

def MemberDeclaration.insideOwner (row : MemberDeclaration) (owner : ClassDeclaration) (file : File) : Bool :=
  (row.kind == "field" || row.kind == "method") && owner.name_byte < row.site &&
    row.site + row.name.utf8ByteSize ≤ row.end_byte && row.end_byte < owner.end_byte &&
    (SourceByteCursor.advance false file.text.toList row.end_byte []).isSome

end CWE.ClassRelations.Source
