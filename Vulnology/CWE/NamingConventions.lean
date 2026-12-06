import Vulnology.Mod.SourceConventions

namespace CWE.Conventions.Naming

inductive Role where
  | callable | type | binding
  deriving DecidableEq

inductive Format where
  | lowerInitial | upperInitial | lowerSnake | upperSnake
  deriving DecidableEq

private def asciiLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
private def asciiUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def initial (first : Char → Bool) (word : List Char) : Bool :=
  match word with
  | [] => false
  | head :: tail => first head && tail.all (fun c => asciiLower c || asciiUpper c || digit c)

private def snake (letter : Char → Bool) (word : List Char) (nextStartsSegment : Bool) : Bool :=
  match word with
  | [] => !nextStartsSegment
  | head :: tail =>
      if nextStartsSegment then letter head && snake letter tail false else
      if head == '_' then snake letter tail true else
        (letter head || digit head) && snake letter tail false

def Format.accepts (format : Format) (name : List Char) : Bool :=
  match format with
  | .lowerInitial => initial asciiLower name
  | .upperInitial => initial asciiUpper name
  | .lowerSnake => snake asciiLower name true
  | .upperSnake => snake asciiUpper name true

structure Declaration where
  site : Nat
  name : List Char
  role : Role

structure Inventory where
  scope : String
  language : String
  declarations : List Declaration

structure Standard where
  scope : String
  language : String
  role : Role
  format : Format

def Standard.mismatches (standard : Standard) (inventory : Inventory) : List Nat :=
  inventory.declarations.filterMap fun entry =>
    if entry.role == standard.role && !standard.format.accepts entry.name then some entry.site else none

def Standard.rule (standard : Standard) : Rule Inventory Nat Unit :=
  ⟨"declaration-naming", .naming,
    fun inventory => inventory.scope == standard.scope && inventory.language == standard.language,
    fun inventory => .ok (standard.mismatches inventory)⟩

end CWE.Conventions.Naming
