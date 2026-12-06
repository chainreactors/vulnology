import Vulnology.CWE.CbcIv
import Vulnology.CWE.EncryptionIvSource

namespace CWE.EncryptionIV.Go

theorem cbc_verified {result : Except Failure Evidence} (call : Nat) (drawn seen weak : Bool)
    (obligation : result.map (fun e => (e.active call drawn, e.weakIfGenerated)) = .ok (seen,weak)) :
    ∃ e, result = .ok e ∧ e.active call drawn = seen ∧
      ∀ d i, e.stream.predictableCBC d i ↔ weak = true ∧ e.active i (d i).isSome = true := by
  obtain ⟨e, checked, _, active, _, classify⟩ := verified call drawn seen weak obligation
  exact ⟨e, checked, active, fun d i => (e.stream.predictableCBC_iff d i).trans (classify d i)⟩

end CWE.EncryptionIV.Go
