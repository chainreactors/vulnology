import Vulnology.CWE.ClassRelationsReport
import Vulnology.CWE.CWE1062ParentRefersToChild
import Vulnology.CWE.CWE1090CrossClassMemberAccess

namespace CWE.ClassRelations.Source

private def Report.selectClass (report : Report) (name : String) : Except Error ClassDeclaration :=
  CheckedInput.require (.unknownClass name) (report.classes.find? fun row => row.name == name)

def parentReferencesChild (report : Report) (file : File) (name : String) : Except Error Bool := do
  let snapshot ← report.read file
  let parent ← report.selectClass name
  return decide (CWE.ParentClassWithReferencesToChildClass snapshot.hierarchy snapshot.references parent.site)

def methodAccessesOtherClass (report : Report) (file : File) (owner name : String) : Except Error Bool := do
  let snapshot ← report.read file
  let parent ← report.selectClass owner
  let method ← CheckedInput.require (.unknownMethod owner name) (report.members.find? fun row =>
    row.owner == parent.site && row.name == name && row.kind == "method")
  return decide (CWE.MethodContainingAccessOfMemberFromAnotherClass snapshot.accesses method.site)

end CWE.ClassRelations.Source
