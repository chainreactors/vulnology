import Vulnology.CWE.CookieCleartextModel
import Vulnology.Mod.BrowserStorageRuntime

/-! An explicit source adapter, followed by the unchanged browser machine.
Known clear representations are sealed with the mandatory program key. Unknown
representation remains unknown; existing encryption and all lifetime, setter,
receipt, store, read and failure behavior remain in BrowserStorageRuntime. -/
namespace CWE.CookieCleartextRuntime
open BrowserStorageRuntime

def encryptedChoice (key : Nat) : Representation → Representation
  | .clear | .publicEncoding => .idealSealed key
  | .weakCipher => .weakCipher
  | .idealSealed original => .idealSealed original

def adaptSource (key : Nat) (source : CookieSource) : CookieSource :=
  {source with representation := source.representation.map (encryptedChoice key)}

def adaptCommand (key : Nat) : Command → Command
  | .issue source => .issue (adaptSource key source)
  | command => command

def adaptRequest (key : Nat) (request : Request) : Request :=
  {request with commands := request.commands.map (adaptCommand key)}

def evaluate (key : Nat) (repair : Bool) (request : Request) : Result :=
  BrowserStorageRuntime.evaluate false (if repair then adaptRequest key request else request)

def execute (key : Nat) (repair : Bool) (request : Request) (history : List Audit) : Result × List Audit :=
  BrowserStorageRuntime.execute (evaluate key repair) request history

def packetEncrypted (packet : Packet) : Bool := decide (DataProtectionProtocol.encrypted packet.payload)
def cookieEncrypted (cookie : Cookie) : Bool := cookie.payload.all (fun carrier => decide (DataProtectionProtocol.encrypted carrier))

def eventEncrypted : Event → Bool
  | .issued packet => packetEncrypted packet
  | .cookieStored cookie => cookieEncrypted cookie
  | _ => true

/-- This invariant concerns this execution's actual packets and full trace.
Arbitrary prior audit entries are retained, without claiming they are safe. -/
def EncryptedState (state : BrowserStorageRuntime.State) : Prop :=
  state.packets.all packetEncrypted = true ∧ state.trace.all eventEncrypted = true

end CWE.CookieCleartextRuntime
