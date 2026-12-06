import Vulnology.CWE.CWE672OperationAfterRelease
import Vulnology.CWE.ResourceTrace
import Vulnology.CWE.CWE825ExpiredPointer

namespace CWE.ResourceTrace

abbrev pointers (records : List Record) : PointerValidity Nat (Fin records.length) Nat where
  history := history records
  target := id
  valid := fun lifetime current =>
    (∃ acquired : Fin records.length, acquired.val ≤ current.val ∧
      (recordAt records acquired).acquires lifetime = true) ∧
    ¬ ∃ invalidated : Fin records.length, invalidated.val ≤ current.val ∧
      (history records).Invalidated lifetime invalidated
  dereferences := fun lifetime current => ∃ address, recordAt records current = .dereference lifetime address

end CWE.ResourceTrace
