/-! Finite source-call inputs reuse the original complete synchronization
examples. Nonempty old histories include prior errors and blocked attempts. -/
namespace SourceRaceSynchronizationInputs

open CWE.SynchronizationRuntime

abbrev task : Task := CWE.SynchronizationExamples.sharedTask
abbrev cells : Cells := CWE.SynchronizationExamples.zeroCells
abbrev request : Request := CWE.SynchronizationExamples.request
abbrev wrongOwnerRequest : Request := CWE.SynchronizationExamples.wrongOwnerRequest
abbrev rawSerial : List Nat := CWE.SynchronizationExamples.rawSerial
abbrev rawInterleaved : List Nat := CWE.SynchronizationExamples.rawInterleaved
abbrev rawEarly : List Nat := CWE.SynchronizationExamples.rawEarly
abbrev serial : List Actor := CWE.SynchronizationExamples.serial
abbrev rawSerialEarly : List Nat := [0,0,0,0,1,1,1,1]
abbrev serialEarly : List Actor := [.first,.first,.first,.first,.second,.second,.second,.second]

def priorAudit : List Audit :=
  [⟨some 90,none,none,.error .unknownCells⟩,⟨some 91,some 3,some .second,.blocked⟩]

def priorObservationAudit : List (Nat × ObservationAudit) :=
  [(80,.error .unknownState),(81,.observed)]

end SourceRaceSynchronizationInputs
