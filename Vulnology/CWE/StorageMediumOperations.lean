import Vulnology.CWE.DataCarrierOperations
import Vulnology.Mod.TypedResourceProtocol
import Vulnology.Theories.CheckedInput

/-! Narrow operations over the existing authoritative filesystem and typed
heap. No outer information-disclosure admission, second walker, allocator or
lifetime interpreter is introduced. Carrier handles are explicit transport
representations, never the carrier's structural information identity. -/
namespace CWE.StorageMediumOperations

abbrev Carrier := DataProtectionProtocol.Carrier

inductive Failure where
  | unknownCarrier | ambiguousCarrier | duplicateCarrierHandle | duplicateCarrierEncoding
  | negativeHandle | inconsistentCarrier | extentMismatch | incompatibleWriteView
  | duplicateLayout | duplicateLifetime | duplicateLiveAddress
  | heap (reason : TypedResourceProtocol.Failure)
  deriving DecidableEq

structure Codec where
  entries : List (Nat × Carrier)
  deriving DecidableEq

def validateCodec (codec : Codec) : Except Failure Unit := do
  if !(codec.entries.map Prod.fst).Nodup then throw .duplicateCarrierHandle
  if !(codec.entries.map Prod.snd).Nodup then throw .duplicateCarrierEncoding

def decode (codec : Codec) (handle : Nat) : Except Failure Carrier :=
  CheckedInput.lookupUnique .unknownCarrier .ambiguousCarrier handle codec.entries

def encode (codec : Codec) (carrier : Carrier) : Except Failure Nat := do
  let handle ← CheckedInput.lookupUnique .unknownCarrier .ambiguousCarrier carrier
    (codec.entries.map fun entry => (entry.2,entry.1))
  let actual ← decode codec handle
  if actual ≠ carrier then throw .inconsistentCarrier
  pure handle

def decodeWord (codec : Codec) (word : Int) : Except Failure Carrier := do
  if word < 0 then throw .negativeHandle
  decode codec word.toNat

/-- The old heap intentionally exposes first-match lookup. New callers reject
ambiguous applicable host layout IDs before reusing that lookup. -/
def validateLayouts (environment : TypedResourceProtocol.Environment) : Except Failure Unit := do
  let layouts ← CheckedInput.require (.heap .unknownLayouts) environment.layouts
  if !(layouts.map TypedResourceProtocol.Layout.id).Nodup then throw .duplicateLayout

/-- A complete write through a current lifetime. The existing layout, original
view and extent are validated; only existing replaceResource mutates storage. -/
def writeWords (environment : TypedResourceProtocol.Environment)
    (state : TypedResourceProtocol.State) (pointer : TypedResourceProtocol.Pointer)
    (words : List Int) : Except Failure TypedResourceProtocol.State := do
  validateLayouts environment
  let actual ← (TypedResourceProtocol.resolve state pointer).mapError Failure.heap
  let layout ← (TypedResourceProtocol.layout environment actual.layout).mapError Failure.heap
  if pointer.view.type ≠ actual.type ∨ pointer.view.layout ≠ some actual.layout then
    throw .incompatibleWriteView
  if !(TypedResourceProtocol.validShape actual.type layout) then throw (.heap .invalidLayout)
  if actual.address % layout.alignment ≠ 0 then throw (.heap .invalidLayout)
  if actual.words.length ≠ layout.cells ∨ words.length ≠ layout.cells then throw .extentMismatch
  pure {state with resources := TypedResourceProtocol.replaceResource state.resources {actual with words := words}}

end CWE.StorageMediumOperations
