import Vulnology.Mod.PathRestriction
import Vulnology.Theories.DataTransform

/-! A prefix records a parsed anchor and all remaining path components. This
lexer recognizes slash roots, backslash roots, ASCII volume letters (including
drive-relative paths) and complete backslash UNC server/share prefixes. It
does not interpret filesystem state, device paths, symlinks or case policies. -/
namespace CWE.PathRootSyntax

abbrev Drive := Fin 26

inductive Anchor where
  | slash
  | backslash
  | drive (index : Drive) (rooted : Bool)
  | share (server volume : String)
  deriving DecidableEq

structure Prefix where
  anchor : Anchor
  components : List String
  deriving DecidableEq

def driveIndex (letter : Char) : Option Nat :=
  let value := letter.toNat
  if 65 ≤ value ∧ value ≤ 90 then some (value - 65)
  else if 97 ≤ value ∧ value ≤ 122 then some (value - 97)
  else none

theorem driveIndex_bounded {letter : Char} {index : Nat}
    (recognized : driveIndex letter = some index) : index < 26 := by
  dsimp only [driveIndex] at recognized
  split at recognized
  · have same := Option.some.inj recognized
    omega
  · split at recognized
    · have same := Option.some.inj recognized
      omega
    · cases recognized

def components (input : List Char) : List String :=
  (PathExamples.slashComponents (input.map fun character =>
    if character = '\\' then '/' else character)).map String.mk

def parse (input : String) : Option Prefix :=
  match input.toList with
  | '\\' :: '\\' :: rest =>
    match components rest with
    | server :: volume :: tail =>
      if server ≠ "" ∧ server ≠ "?" ∧ server ≠ "." ∧ volume ≠ "" then
        some ⟨.share server volume, tail⟩ else none
    | _ => none
  | '\\' :: rest => some ⟨.backslash, components rest⟩
  | '/' :: rest => some ⟨.slash, components rest⟩
  | letter :: ':' :: rest =>
    match recognized : driveIndex letter with
    | none => none
    | some index =>
      let drive : Drive := ⟨index, driveIndex_bounded recognized⟩
      match rest with
      | '\\' :: tail | '/' :: tail => some ⟨.drive drive true, components tail⟩
      | _ => some ⟨.drive drive false, components rest⟩
  | _ => none

end CWE.PathRootSyntax
