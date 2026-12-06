import Vulnology.Theories.Material
import Vulnology.CWE.StrutsForms
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceXmlTags

namespace CWE.Struts.Source

structure Bean where
  name : String
  properties : List String
  deriving Lean.FromJson

structure Action where
  path : String
  bean : String
  «attribute» : String
  setting : String
  deriving Lean.FromJson

structure Field where
  property : String
  rule : String
  deriving Lean.FromJson

structure Declaration where
  site : Nat
  name : String
  fields : List Field
  deriving Lean.FromJson

structure Route where
  path : String
  key : String
  enabled : Bool
  deriving BEq, Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  validationRevision : String
  jdk : String
  components : List String
  beans : List Bean
  actions : List Action
  forms : List Declaration
  routes : List Route
  effective : List Nat
  duplicates : List String
  deriving Lean.FromJson

structure Project where
  receipt : Report
  validationXML : String
  validationRevision : String

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  validationRevision : String
  jdk : String
  components : List String
  path : Option String
  site : Option Nat
  property : Option String
  reachablePaths : Option (List String)
  manualKeys : Option (List String)
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentValidation | differentReport | differentParser
  | invalidModule | invalidFormset | differentModuleXML | differentValidationXML
  | wrongRoutes | wrongSelection | unknownRoute | unknownForm | unknownProperty
  | differentBinding | missingUseReview | invalidUseReview
  deriving DecidableEq

private def name (s : String) := s.length ≤ 40 && s.toList.head?.any Char.isAlpha && s.toList.all Char.isAlphanum
private def pathName (s : String) := match s.toList with
  | '/' :: suffix => name (String.mk suffix)
  | _ => false

private abbrev Attrs := List (String × String)
private def tags (tag : String) (attrs : Attrs) (children : List SourceXML.Tag) (site : Option Nat := none) :=
  SourceXML.Tag.mk tag attrs site :: children ++ [⟨"/" ++ tag,[],none⟩]

private def moduleTags (r : Report) : List SourceXML.Tag :=
  let beans := r.beans.flatMap fun b => tags "form-bean" [("name",b.name),("type","org.apache.struts.validator.DynaValidatorForm")]
    (b.properties.flatMap fun p => tags "form-property" [("name",p),("type","java.lang.String")] [])
  let actions := r.actions.flatMap fun a =>
    let attrs := [("path",a.path),("name",a.bean),("type","org.apache.struts.action.Action")]
    tags "action" (attrs ++ (if a.attribute == "" then [] else [("attribute",a.attribute)]) ++
      (if a.setting == "" then [] else [("validate",a.setting)])) []
  let resources := "/org/apache/struts/validator/validator-rules.xml,/WEB-INF/validation.xml"
  let plugin := tags "plug-in" [("className","org.apache.struts.validator.ValidatorPlugIn")]
    (tags "set-property" [("property","pathnames"),("value",resources)] [])
  tags "struts-config" [] (tags "form-beans" [] beans ++ tags "action-mappings" [] actions ++ plugin)

private def formTags (r : Report) : List SourceXML.Tag :=
  tags "form-validation" [] (tags "formset" [] (r.forms.flatMap fun f =>
    tags "form" [("name",f.name)] (f.fields.flatMap fun p =>
      tags "field" [("property",p.property),("depends",p.rule)] []) (some f.site)))

private def doctype : SourceXML.PublicDoctype :=
  ⟨"form-validation", "-//Apache Software Foundation//DTD Commons Validator Rules Configuration 1.3.0//EN",
    "http://jakarta.apache.org/commons/dtds/validator_1_3_0.dtd"⟩

private def matchesDocument (text : String) (dtd : Option SourceXML.PublicDoctype) (tags : List SourceXML.Tag) :=
  text.utf8ByteSize ≤ 32768 && tags.length ≤ 2 * 128 && SourceXML.matchesTags text dtd tags

abbrev Schema := Form Nat String String
abbrev Link := Binding Nat String String

private def Action.route (a : Action) : Route :=
  ⟨a.path, if a.attribute.isEmpty then a.bean else a.attribute, a.setting != "false"⟩

/-- The source retains every physical declaration. Commons Validator registers the
first declaration of a name in a FormSet and diagnoses each subsequent one. -/
structure Table where
  declarations : List Schema
  selected : List Schema
  actions : List (Route × Link)

def observe (p : Project) (source sr rr : String) (a : Review) : Except Error Table := do
  let r := p.receipt
  if r.format != "witness-struts-forms/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || a.scope.revision != sr || r.source_sha256 != sr ||
      a.scope.language != "xml" || a.scope.callable != "default" then throw .differentSource
  if !SourceDigest.isSha256 p.validationRevision || r.validationRevision != p.validationRevision ||
      a.validationRevision != p.validationRevision then throw .differentValidation
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .differentReport
  if r.jdk.isEmpty || r.jdk != a.jdk || r.components != a.components || r.components.length != 11 ||
      !r.components.all SourceDigest.isSha256 then throw .differentParser
  if !(r.beans.map (·.name)).Nodup || !(r.actions.map (·.path)).Nodup ||
      !r.beans.all (fun b => name b.name && b.properties.all name && decide b.properties.Nodup) then throw .invalidModule
  if !(r.forms.map (·.site)).Nodup || !r.forms.all (fun f => name f.name && decide (f.fields.map (·.property)).Nodup &&
      f.fields.all (fun x => name x.property && ["required","integer"].contains x.rule)) then throw .invalidFormset
  if !matchesDocument source none (moduleTags r) then throw .differentModuleXML
  if !matchesDocument p.validationXML (some doctype) (formTags r) then throw .differentValidationXML
  let mut all := []
  let mut selected : List Schema := []
  let mut duplicates := []
  for f in r.forms do
    let props := f.fields.map (·.property)
    let schema : Schema := ⟨f.site,f.name,props,props⟩
    all := schema :: all
    if selected.any (·.name == f.name) then duplicates := f.name :: duplicates else selected := schema :: selected
  selected := selected.reverse
  if r.effective != selected.map (·.site) || r.duplicates != duplicates.reverse then throw .wrongSelection
  if r.routes != r.actions.map Action.route then throw .wrongRoutes
  let bindings ← r.actions.mapM fun action => do
    if !pathName action.path || !(action.attribute.isEmpty || name action.attribute) ||
        !["","false","true"].contains action.setting then throw .invalidModule
    let some bean := r.beans.find? (·.name == action.bean) | throw .invalidModule
    let route := action.route
    return (route, (⟨route.key,bean.properties,selected.filter (·.name == route.key)⟩ : Link))
  return ⟨all.reverse,selected,bindings⟩

def Table.route (t : Table) (a : Review) : Except Error (Route × Link) := do
  let path ← CheckedInput.require .unknownRoute a.path
  CheckedInput.require .unknownRoute (t.actions.find? (fun row => row.1.path == path))

def Table.form (t : Table) (a : Review) : Except Error Schema := do
  let s ← CheckedInput.require .unknownForm a.site
  CheckedInput.require .unknownForm (t.declarations.find? (·.site == s))

def property (a : Review) (fields : List String) : Except Error String := do
  let p ← CheckedInput.require .unknownProperty a.property
  if !fields.contains p then throw .unknownProperty
  return p

def Table.usedSites (t : Table) (a : Review) : Except Error (List Nat) := do
  let paths ← CheckedInput.require .missingUseReview a.reachablePaths
  let manual ← CheckedInput.require .missingUseReview a.manualKeys
  if !paths.Nodup || !manual.Nodup || !paths.all (fun p => t.actions.any (fun row => row.1.path == p)) ||
      !manual.all (fun k => t.selected.any (·.name == k)) then throw .invalidUseReview
  let automatic := t.actions.filterMap fun (r,_) => if r.enabled && paths.contains r.path then some r.key else none
  return (t.selected.filter fun f => (manual ++ automatic).contains f.name).map (·.site)

end CWE.Struts.Source
