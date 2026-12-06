import Vulnology.Theories.Material
import Vulnology.CWE.StrutsValidateDefinition
import Vulnology.CWE.StrutsRegisteredClass
import Vulnology.CWE.StrutsJavaClass
import Vulnology.Theories.SourceBracedBody
import Vulnology.Theories.SourceInspectionRule

namespace CWE.Struts.ValidateSource

structure Call where
  site : Nat
  superSite : Option Nat
  declaring : String
  parameters : List String
  deriving Lean.FromJson

structure Implementation where
  site : Nat
  body : SourceByteSpan
  calls : List Call
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  compiler : JavaObjectMethod.Compiler
  owner : String
  qualified : String
  lineage : List String
  isValidator : Bool
  implementation : Option Implementation
  deriving Lean.FromJson

abbrev Project := RegisteredClass.Project Report
abbrev Review := RegisteredClass.Review
abbrev Evidence := ValidateDefinition String (List String)

inductive Error where
  | registeredClass (reason : RegisteredClass.Error)
  | wrongFormat | differentSource | differentReport | differentCompiler | differentHierarchy
  | differentClassification | invalidMethod | invalidCall | differentTarget
  deriving DecidableEq

private def http := ["org.apache.struts.action.ActionMapping","javax.servlet.http.HttpServletRequest"]

private def Implementation.superCalls (m : Implementation) (source : String) (parents : List String) :
    Except Error (List (List String)) := do
  if !m.body.bracedBody source || m.site + 8 ≥ m.body.start_byte ||
      !SourceByteSpan.identifier source m.site "validate" || m.calls.length > 128 then throw .invalidMethod
  let mut calls := []
  let mut prior := m.site
  for c in m.calls do
    if c.site ≤ prior || !m.body.containsSpan ⟨c.site,c.site+8⟩ ||
        !SourceByteSpan.identifier source c.site "validate" || c.declaring.isEmpty ||
        c.parameters.any String.isEmpty then throw .invalidCall
    if let some receiver := c.superSite then
      if receiver ≤ prior || !m.body.containsSpan ⟨receiver,c.site⟩ || receiver + 5 ≥ c.site ||
          !SourceByteSpan.identifier source receiver "super" then throw .invalidCall
      let some punctuation := (SourceByteSpan.mk (receiver+5) c.site).read source | throw .invalidCall
      if punctuation.toList.filter (!·.isWhitespace) != ['.'] then throw .invalidCall
      if !parents.contains c.declaring then throw .differentTarget
      calls := c.parameters :: calls
    prior := c.site
  return calls.reverse

def rule : SourceInspection.Rule Project Review Error Evidence where
  inspect p source sr rr a := do
    let r := p.receipt
    let registered ← (a.read r.qualified sr p.moduleXML p.moduleRevision).mapError Error.registeredClass
    if r.format != "witness-struts-validate/1" then throw .wrongFormat
    if !SourceDigest.isSha256 sr || r.source_sha256 != sr || source.utf8ByteSize > 32768 then throw .differentSource
    if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
    if !r.compiler.matches a.compiler 11 then throw .differentCompiler
    let me :: parent :: rest := r.lineage | throw .differentHierarchy
    if me != r.qualified || !JavaSource.identifier r.owner.toList true ||
        !("." ++ r.owner).toList.reverse.isPrefixOf r.qualified.toList.reverse || JavaClass.parents parent != some (parent :: rest) then throw .differentHierarchy
    let parents := parent :: rest
    if r.isValidator != JavaClass.validatorRoots.any parents.contains then throw .differentClassification
    let observed ← r.implementation.mapM (fun m => m.superCalls source parents)
    return ⟨⟨me,some registered,r.lineage,JavaClass.validatorRoots⟩,http,observed⟩
  meaning := StrutsIncompleteValidateMethod
  decideMeaning e := by
    unfold StrutsIncompleteValidateMethod ValidateDefinition.inScope BeanInheritance.validBase ValidateDefinition.incomplete
    cases e.superCalls <;> infer_instance

end CWE.Struts.ValidateSource
