import Vulnology.Theories.Material
import Vulnology.CWE.AspnetValidation
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput

namespace CWE.AspNetValidation.Replay

structure Sample where
  title : String
  errors : List String
  accepted : Bool
  deriving Lean.FromJson, BEq

structure Report where
  format : String
  sourceRevision : String
  projectRevision : String
  sdk : String
  toolRevision : String
  assemblyRevision : String
  framework : String
  implementation : String
  samples : List Sample
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  projectRevision : String
  reportRevision : String
  toolRevision : String
  assemblyRevision : Option String
  scope : String
  model : String
  field : String
  validation : String
  title : Option String
  deriving Lean.FromJson

structure Input where
  receipt : Report
  project : String
  projectRevision : String

inductive Error where
  | wrongFormat | differentSource | differentProject | differentReport | differentTool
  | unobservedDeployment | unknownAssembly | differentAssembly | differentValidator
  | differentProperty | unknownSample | differentSample | invalidResults
  deriving DecidableEq

def resolve (input : Input) (source sr rr : String) (a : Review) : Except Error Scenario := do
  let r := input.receipt
  if r.format != "witness-aspnet-validation/1" then throw .wrongFormat
  if source.isEmpty || !SourceDigest.isSha256 sr || sr != a.sourceRevision || sr != r.sourceRevision then throw .differentSource
  if input.project.isEmpty || !SourceDigest.isSha256 input.projectRevision || input.projectRevision != r.projectRevision ||
      input.projectRevision != a.projectRevision then throw .differentProject
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .differentReport
  if r.sdk != "8.0.428" || !SourceDigest.isSha256 r.toolRevision || r.toolRevision != a.toolRevision then throw .differentTool
  if a.scope != "compiled-local-gallery" then throw .unobservedDeployment
  let assembly ← CheckedInput.require .unknownAssembly a.assemblyRevision
  if !SourceDigest.isSha256 assembly || r.assemblyRevision != assembly then throw .differentAssembly
  if r.framework != "Microsoft.AspNetCore.Mvc.Core" ||
      r.implementation != "Microsoft.AspNetCore.Mvc.ModelBinding.Validation.DefaultObjectValidator" then throw .differentValidator
  if a.model != "GalleryCard" || a.field != "card.Title" || a.validation != "required-title" then throw .differentProperty
  let title ← CheckedInput.require .unknownSample a.title
  if r.samples != [⟨"Map", [], true⟩, ⟨"", [a.field], false⟩] then throw .invalidResults
  let row ← CheckedInput.lookupUnique .differentSample .invalidResults title (r.samples.map fun s => (s.title,s))
  let expected := !row.title.isEmpty
  return ⟨true, true, some (row.accepted == expected)⟩

def inputFramework : SourceInspection.Rule Input Review Error Scenario where
  inspect := resolve
  meaning s := AspNetMissingInputValidationFramework s.application
  decideMeaning s := decidable_of_iff _ s.missing.symm

def modelValidation : SourceInspection.Rule Input Review Error Scenario where
  inspect := resolve
  meaning s := AspNetImproperModelValidation s.application () ()
  decideMeaning s := decidable_of_iff _ s.improper.symm

end CWE.AspNetValidation.Replay
