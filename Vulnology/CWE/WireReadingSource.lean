import Vulnology.Theories.Material
import Vulnology.CWE.ByteOrderUse
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.WireReading
open PythonSource.FunctionReceipt

inductive Order where | big | little
  deriving DecidableEq, Lean.FromJson

def Order.value (order : Order) (bytes : Nat × Nat) : Nat :=
  match order with
  | .big => bytes.1 * 256 + bytes.2
  | .little => bytes.2 * 256 + bytes.1

structure Report extends Header where
  producer : Order
  reader : Order
  issued : Nat
  received : List (List Nat)
  published : List Nat
  deriving Lean.FromJson

structure Review extends Approval where
  interpreterRevision : String
  protocolOrder : Option Order
  readerOrder : Option Order
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | interpreter | consumer
  | unknownProtocol | unknownReader | wrongProducer | wrongReader | invalidPacket
  | differentReading | differentPublication
  deriving DecidableEq

structure Reading where
  sourceOrder : Order
  readerOrder : Order
  packet : Nat × Nat
  published : Nat

def Reading.use (r : Reading) : ByteOrderUse Order (Nat × Nat) Nat :=
  ⟨True,r.packet,r.sourceOrder,r.readerOrder,Order.value,(· = r.published)⟩

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Reading := do
  (r.toHeader.check "witness-python-wire-reading/1" source sr rr a.toApproval).mapError Error.header
  if a.interpreterRevision != r.python_sha256 then throw .interpreter
  let expected := "def " ++ r.entry ++ "(receive, order, publish):\n    frame = receive()\n    publish(int.from_bytes(frame, order))\n"
  if r.parameters != ["receive","order","publish"] || source != expected then throw .consumer
  let upstream ← CheckedInput.require .unknownProtocol a.protocolOrder
  let reader ← CheckedInput.require .unknownReader a.readerOrder
  if upstream != r.producer then throw .wrongProducer
  if reader != r.reader then throw .wrongReader
  let [[x,y]] := r.received | throw .invalidPacket
  if x ≥ 256 || y ≥ 256 then throw .invalidPacket
  let bytes := (x,y)
  if upstream.value bytes != r.issued then throw .differentReading
  let [published] := r.published | throw .differentPublication
  if reader.value bytes != published then throw .differentPublication
  return ⟨upstream,reader,bytes,published⟩

def layout : SourceInspection.Rule Report Review Error Reading where
  inspect := inspect
  meaning r := RelianceOnDataMemoryLayout r.use.layout
  decideMeaning r := by unfold RelianceOnDataMemoryLayout ByteOrderUse.layout Reading.use; infer_instance

def ordering : SourceInspection.Rule Report Review Error Reading where
  inspect := inspect
  meaning r := UseOfIncorrectByteOrdering r.use
  decideMeaning r := by unfold UseOfIncorrectByteOrdering Reading.use; infer_instance

end CWE.WireReading
