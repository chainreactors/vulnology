import Vulnology.Theories.Material
import Vulnology.CWE.TechnicalDocumentation
import Vulnology.Theories.SourcePhysicalLines
import Vulnology.Theories.CheckedInput

namespace CWE.TechnicalDocumentation.Source

structure File where
  scope : String
  text : String

structure RequirementInput where
  area : String
  topic : String
  acceptable : List String
  deriving Lean.FromJson

structure Policy where
  format : String
  scope : String
  required : List RequirementInput
  deriving Lean.FromJson

inductive Error where
  | wrongFormat (format : String)
  | wrongScope (found : String)
  | noRequirements
  | invalidRequirement (position : Nat)
  | invalidHeader
  | incompleteInventory
  | invalidRecord (line : Nat)
  | duplicateRecord (line : Nat)
  | text (error : SourcePhysicalLines.Error)
  deriving DecidableEq

private def areaOf (value : String) : Option Area :=
  match value with
  | "elements" => some .elements
  | "design" => some .design
  | "io" => some .io
  | "execution" => some .execution
  | "errors" => some .errors
  | _ => none

private def clean (raw : List Char) : List Char :=
  ((raw.dropWhile SourcePhysicalLines.horizontalSpace).reverse.dropWhile SourcePhysicalLines.horizontalSpace).reverse

private def identifier (key : String) : Bool :=
  !key.isEmpty && key.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '-')

def Policy.approved (policy : Policy) (file : File) : Except Error Standard := do
  if policy.format != "witness-technical-documentation-policy/1" then throw (.wrongFormat policy.format)
  if !identifier file.scope || policy.scope != file.scope then throw (.wrongScope policy.scope)
  if policy.required.isEmpty then throw .noRequirements
  let requirements ← (policy.required.zipIdx 1).foldlM (fun (prior : List Requirement) (row, index) => do
    let invalid := Error.invalidRequirement index
    let area ← CheckedInput.require invalid (areaOf row.area)
    if !identifier row.topic || row.acceptable.isEmpty || row.acceptable.any (fun value =>
        (clean value.toList).isEmpty || value.toList != clean value.toList || value.toList.any (fun c => c == '\n' || c == '\r')) ||
        prior.any (fun rule => rule.area == area && rule.topic == row.topic) then throw invalid
    return ⟨area, row.topic, row.acceptable⟩ :: prior) []
  return ⟨policy.scope, requirements.reverse⟩

private def parseEntry (line : List Char) : Option (String × String) := do
  let key := line.takeWhile (· != ':')
  let suffix := line.drop (key.length + 1)
  if key.isEmpty || suffix.isEmpty then none else
    let topic := String.mk (clean key)
    let contents := clean suffix
    if identifier topic && !contents.isEmpty then some (topic, String.mk contents) else none

/-- The host supplies the complete reference bundle for the selected release.
The project format enumerates the documented sections of that bundle. -/
def File.observe (file : File) : Except Error Corpus := do
  let lines ← (SourcePhysicalLines.physicalLines file.text).mapError Error.text
  if lines.head? != some ("# " ++ file.scope).toList then throw .invalidHeader
  if (lines.drop 1).head? != some "inventory: complete".toList then throw .incompleteInventory
  let mut sections : List (Area × Descriptions) := []
  for (line, pos) in (lines.drop 2).zipIdx 3 do
    if (clean line).isEmpty then continue
    if line.take 3 == "## ".toList then
      let area ← CheckedInput.require (.invalidRecord pos) (areaOf (String.mk (clean (line.drop 3))))
      if sections.any (fun entry => entry.1 == area) then throw (.duplicateRecord pos)
      sections := (area, []) :: sections
    else
      let (area, entries) ← CheckedInput.require (.invalidRecord pos) sections.head?
      let (topic, description) ← CheckedInput.require (.invalidRecord pos) (parseEntry line)
      if entries.any (fun entry => entry.1 == topic) then throw (.duplicateRecord pos)
      sections := (area, (topic, description) :: entries) :: sections.drop 1
  let designPresent := sections.any (fun entry => entry.1 == .design)
  let describe := fun area => match sections.find? (fun entry => entry.1 == area) with
    | some (_, entries) => some entries
    | none => some [] -- The entire release bundle has been inspected.
  return ⟨file.scope, some designPresent, describe⟩

inductive Finding where
  | technical | missingDesign | incompleteDesign | io | execution | errors
  deriving DecidableEq

def Finding.holds (finding : Finding) (standard : Standard) (corpus : Corpus) : Bool :=
  match finding with
  | .technical => decide (CWE.InsufficientTechnicalDocumentation standard corpus)
  | .missingDesign => decide (CWE.MissingDocumentationForDesign corpus)
  | .incompleteDesign => decide (CWE.IncompleteDesignDocumentation standard corpus)
  | .io => decide (CWE.IncompleteIODocumentation standard corpus)
  | .execution => decide (CWE.IncompleteDocumentationOfProgramExecution standard corpus)
  | .errors => decide (CWE.InsufficientDocumentationOfErrorHandling standard corpus)

def verify (policy : Policy) (file : File) (finding : Finding) : Except Error Bool := do
  let standard ← policy.approved file
  let corpus ← file.observe
  return finding.holds standard corpus

end CWE.TechnicalDocumentation.Source
