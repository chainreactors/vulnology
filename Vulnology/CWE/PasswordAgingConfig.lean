import Vulnology.Theories.CheckedInput
import Vulnology.Theories.Decimal
import Vulnology.Theories.SourceTextFields

/-! Complete policy-only INI input. An empty existing section may inherit the
DEFAULT value. An explicit setting retains its origin even if the two values agree. -/
namespace CWE.PasswordAgingConfig

inductive Error where
  | unsupportedLine | invalidSection | duplicateSection | missingSection
  | optionOutsideSection | duplicateOption | invalidDays | missingOption
  deriving DecidableEq

structure Setting where
  raw : String
  days : Option Nat

structure Section where
  name : String
  value : Option Setting

private def decimal (digits : List Char) : Option Nat :=
  if digits.length > 6 || (digits.head? == some '0' && digits.length > 1) then none
  else Decimal.parseNatural digits

private def validSection (name : List Char) : Bool :=
  match SourceTextFields.split (· == '/') name with
  | [kind, subject, slot, incarnation] =>
    kind == "password".toList && [subject, slot, incarnation].all (fun field => (decimal field).isSome)
  | _ => name == "DEFAULT".toList

private def parseLine (sections : List Section) (line : List Char) : Except Error (List Section) := do
  match line with
  | [] | '#' :: _ | ';' :: _ => return sections
  | '[' :: rest =>
    if rest.getLast? != some ']' || !validSection rest.dropLast then throw .invalidSection
    let name := String.mk rest.dropLast
    if sections.any (·.name == name) then throw .duplicateSection
    return ⟨name, none⟩ :: sections
  | _ =>
    let key := "max_days=".toList
    if !key.isPrefixOf line then throw .unsupportedLine
    let current :: rest := sections | throw .optionOutsideSection
    if current.value.isSome then throw .duplicateOption
    let raw := line.drop key.length
    let days ← if raw == "never".toList then pure none else some <$> CheckedInput.require .invalidDays (decimal raw)
    return { current with value := some ⟨String.mk raw, days⟩ } :: rest

structure Effective extends Setting where
  origin : String

def resolve (config target : String) : Except Error Effective := do
  let sections ← (SourceTextFields.split (· == '\n') config.toList).foldlM parseLine []
  let current ← CheckedInput.require .missingSection (sections.find? (·.name == target))
  if let some own := current.value then return ⟨own, target⟩
  let inherited ← CheckedInput.require .missingOption
    ((sections.find? (·.name == "DEFAULT")).bind Section.value)
  return ⟨inherited, "DEFAULT"⟩

end CWE.PasswordAgingConfig
