import Vulnology.Theories.Material
import Vulnology.CWE.ServletGuarantee
import Vulnology.Theories.SourceTextFields
import Vulnology.Theories.SourceXmlTags
import Vulnology.Theories.SourceDigest

namespace CWE.ServletDescriptor

structure Resource where
  path : String
  method : String
  deriving DecidableEq, Lean.FromJson

structure Collection where
  name : String
  patterns : List String
  methods : List String
  deriving Lean.FromJson

structure Constraint where
  collections : List Collection
  authorizedRoles : Option (List String)
  guarantee : Option WebTransport.Guarantee
  deriving Lean.FromJson

inductive Error where
  | differentSource | differentReport | differentValidator | differentGrammar | differentXML
  | invalidResource | overlappingPatterns | overlappingConstraints | unknownDeployment | missingObservation
  | differentExchange | inconsistentDisposition
  deriving DecidableEq

def Resource.valid (r : Resource) : Bool :=
  let segments := SourceTextFields.split (· == '/') r.path.toList
  r.path = "/" || segments.head? == some [] && segments.tail.all (fun part =>
    !part.isEmpty && part != ['.'] && part != ['.','.'] &&
      part.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.')

def patternMatches (pattern path : String) : Bool := Id.run do
  let p := pattern.toList
  let value := path.toList
  if p == ['/'] || p == ['/','*'] then return true
  if p.take 2 == ['*','.'] then
    let component := value.reverse.takeWhile (· != '/')
    return (p.drop 1).reverse.isPrefixOf component
  if p.reverse.take 2 == ['*','/'] then
    let base := (p.reverse.drop 2).reverse
    return value == base || (base ++ ['/']).isPrefixOf value
  return value == p

inductive Selected where | uncovered | covered (constraint : Constraint)

def choose (constraints : List Constraint) (resource : Resource) : Except Error Selected := do
  if !resource.valid || resource.method.isEmpty || !resource.method.toList.all Char.isUpper then throw .invalidResource
  let patterns := (constraints.flatMap (fun c => c.collections.flatMap (·.patterns))).eraseDups.filter
    (fun pattern => patternMatches pattern resource.path)
  match patterns with
  | [] => return .uncovered
  | [pattern] =>
    match constraints.filter (fun c => c.collections.any (fun g =>
        g.patterns.contains pattern && (g.methods.isEmpty || g.methods.contains resource.method))) with
    | [] => return .uncovered
    | [c] => return .covered c
    | _ => throw .overlappingConstraints
  | _ => throw .overlappingPatterns

open SourceXML (Content wrap leaf)

structure Report where
  format : String
  source_sha256 : String
  dtdRevision : String
  validatorRevision : String
  constraints : List Constraint
  roles : List String
  deriving Lean.FromJson

private def constraintXML (c : Constraint) : Content :=
  let collections := c.collections.flatMap fun g => wrap "web-resource-collection" (
    leaf "web-resource-name" g.name ++ g.patterns.flatMap (leaf "url-pattern") ++ g.methods.flatMap (leaf "http-method"))
  let roles := c.authorizedRoles.toList.flatMap fun names => wrap "auth-constraint" (names.flatMap (leaf "role-name"))
  let protection := c.guarantee.toList.flatMap fun level => wrap "user-data-constraint" (leaf "transport-guarantee" (
    match level with | .NONE => "NONE" | .INTEGRAL => "INTEGRAL" | .CONFIDENTIAL => "CONFIDENTIAL"))
  wrap "security-constraint" (collections ++ roles ++ protection)

def Report.sourceMatches (r : Report) (source : String) : Bool :=
  let dtd := SourceXML.PublicDoctype.mk "web-app" "-//Sun Microsystems, Inc.//DTD Web Application 2.3//EN"
    "http://java.sun.com/dtd/web-app_2_3.dtd"
  SourceXML.matchesContent source (some dtd) (wrap "web-app" (r.constraints.flatMap constraintXML ++
    r.roles.flatMap (fun name => wrap "security-role" (leaf "role-name" name))))

def Report.select (r : Report) (source sr rr approvedSource approvedReport approvedValidator deployment : String)
    (resource : Resource) : Except Error Selected := do
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || approvedSource != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || approvedReport != rr then throw .differentReport
  if !SourceDigest.isSha256 r.validatorRevision || r.validatorRevision != approvedValidator then throw .differentValidator
  if r.format != "witness-servlet-transport/1" ||
      r.dtdRevision != "ff3e86f439d497ff479421ad6d7a8433a49c95604bd15f18ddca0a61d191896c" then throw .differentGrammar
  if source.utf8ByteSize > 32768 || !r.sourceMatches source then throw .differentXML
  if deployment.isEmpty then throw .unknownDeployment
  choose r.constraints resource

end CWE.ServletDescriptor
