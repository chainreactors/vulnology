import Vulnology.Theories.Material
import Vulnology.Theories.SourceXmlTags
import Vulnology.Theories.SourceDigest

namespace CWE.Struts.BeanRegistration

structure Declaration where
  moduleRevision : String
  name : String
  implementation : String
  deriving Lean.FromJson

inductive Error where
  | differentModule | invalidDeclaration | differentRegistration
  deriving DecidableEq

/-- One complete module containing one named form-bean declaration. Both
identities are taken from the independently bound configuration bytes. -/
def read (d : Declaration) (xml revision : String) : Except Error String := do
  if !SourceDigest.isSha256 revision || revision != d.moduleRevision then throw .differentModule
  if d.name.isEmpty || d.name.length > 40 || !d.name.toList.all Char.isAlphanum ||
      d.implementation.isEmpty || xml.utf8ByteSize > 32768 then throw .invalidDeclaration
  let expected : List SourceXML.Tag := [
    ⟨"struts-config",[],none⟩, ⟨"form-beans",[],none⟩,
    ⟨"form-bean",[("name",d.name),("type",d.implementation)],none⟩,
    ⟨"/form-bean",[],none⟩, ⟨"/form-beans",[],none⟩, ⟨"/struts-config",[],none⟩]
  if !SourceXML.matchesTags xml none expected then throw .differentRegistration
  return d.implementation

end CWE.Struts.BeanRegistration
