import Vulnology.Theories.Material
import Vulnology.CWE.CriticalPresentation
import Vulnology.CWE.TextDialogObservation
import Vulnology.Theories.SourceInspectionRule

namespace CWE.CriticalPanel

open TextDialog

/-- The reviewer specifies all permitted outcomes under this reader's conditions
when a field is missing or carries a different value. Empty lists are meaningful. -/
structure ReaderRule where
  missing : List PresentationRisk
  changed : List PresentationRisk
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  reportRevision : String
  entry : String
  reader : String
  reference : Option String
  critical : Option Bool
  information : Option ReaderRule
  origin : Option ReaderRule
  deriving Lean.FromJson

inductive Error where
  | trace (cause : ObservationError) | unreviewedReader | unknownReference | unknownCriticality
  | missingReaderRule | repeatedRisk | malformedField | duplicateField | incompleteReference
  deriving DecidableEq

private def fields (events : List Step) (stream : String) : Except Error (List (PresentationFacet × String)) := do
  let lines := (events.filter fun e => e.1 == stream).map Prod.snd
  let rows ← lines.mapM fun line => do
    let (name, suffix) := line.toList.span (· != '=')
    let '=' :: data := suffix | throw .malformedField
    let '\n' :: reversed := data.reverse | throw .malformedField
    if reversed.isEmpty || !reversed.all Char.isAlphanum then throw .malformedField
    let value := String.mk reversed.reverse
    let facet ← match String.mk name with
      | "reading" => pure PresentationFacet.information
      | "instrument" => pure PresentationFacet.origin
      | _ => throw .malformedField
    return (facet, value)
  if !(rows.map Prod.fst).Nodup then throw .duplicateField
  return rows

structure Field where
  actual : String
  shown : Option String
  reader : ReaderRule

def Field.faithful (f : Field) : Bool := f.shown == some f.actual

def Field.risks (f : Field) : List PresentationRisk :=
  match f.shown with
  | none => f.reader.missing
  | some value => if value == f.actual then [] else f.reader.changed

structure Evidence where
  critical : Bool
  information : Field
  origin : Field

def Evidence.field (e : Evidence) : PresentationFacet → Field
  | .information => e.information
  | .origin => e.origin

def Evidence.model (e : Evidence) : CriticalPresentation Unit where
  ui _ := True
  critical _ := e.critical = true
  adequate _ := e.information.faithful = true ∧ e.origin.faithful = true
  permits _ facet risk := risk ∈ (e.field facet).risks

abbrev Evidence.violation (e : Evidence) := MisrepresentationOfCriticalInformation e.model ()

theorem Evidence.violation_iff (e : Evidence) : e.violation ↔
    e.critical = true ∧ ¬ (e.information.faithful = true ∧ e.origin.faithful = true) ∧
    (e.information.risks ≠ [] ∨ e.origin.risks ≠ []) := by
  simp only [Evidence.violation, MisrepresentationOfCriticalInformation, Evidence.model, true_and]
  apply and_congr_right; intro
  apply and_congr_right; intro
  constructor
  · rintro ⟨facet, risk, h⟩
    cases facet with
    | information => exact Or.inl (List.ne_nil_of_mem h)
    | origin => exact Or.inr (List.ne_nil_of_mem h)
  · rintro (h | h)
    · obtain ⟨r, member⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨.information, r, member⟩
    · obtain ⟨r, member⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨.origin, r, member⟩

instance (e : Evidence) : Decidable e.violation := decidable_of_iff _ e.violation_iff.symm

def inspect (r : Report) (source sr rr : String) (p : Review) : Except Error Evidence := do
  r.checkHeader.mapError Error.trace
  (r.checkInvocation source sr rr p.sourceRevision p.reportRevision p.entry).mapError Error.trace
  if p.reader.isEmpty then throw .unreviewedReader
  if p.reference != some "output-is-authoritative-instrument-record" then throw .unknownReference
  let critical ← CheckedInput.require .unknownCriticality p.critical
  let record ← fields r.events "output"
  let panel ← fields r.events "screen"
  let bind := fun facet policy => do
    let actual ← CheckedInput.require .incompleteReference (record.lookup facet)
    let rule : ReaderRule ← CheckedInput.require .missingReaderRule policy
    if !rule.missing.Nodup || !rule.changed.Nodup then throw .repeatedRisk
    return Field.mk actual (panel.lookup facet) rule
  return ⟨critical, ← bind .information p.information, ← bind .origin p.origin⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning := Evidence.violation
  decideMeaning _ := inferInstance

end CWE.CriticalPanel
