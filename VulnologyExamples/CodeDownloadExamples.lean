import Vulnology.CWE.CodeDownload
import Vulnology.CWE.DataAuthenticity
import Vulnology.CWE.SphereTransfer

namespace CWE.CodeDownloadExamples

def delivery (k : DownloadKind) (origin bytes : Bool) : CodeDownload Unit Unit :=
  ⟨fun _ => True,fun _ _ => True,fun _ => k,fun _ _ => True,fun _ _ => origin = true,fun _ _ => bytes = true⟩

theorem executable : DownloadOfCodeWithoutIntegrityCheck (delivery .executable true false) () () := by
  simp [DownloadOfCodeWithoutIntegrityCheck,delivery]

theorem plainData : ¬ DownloadOfCodeWithoutIntegrityCheck (delivery .data false false) () () := by
  simp [DownloadOfCodeWithoutIntegrityCheck,delivery]

def genuine : DataAuthenticity Unit :=
  ⟨⟨⟨fun _ => True,fun _ => True,fun _ => True,fun _ => none⟩,fun _ => True⟩,
   fun _ => True,fun _ => True,fun _ => False⟩

theorem genuine_unchecked : DownloadOfCodeWithoutIntegrityCheck (delivery .executable true false) () () ∧
    ¬ InsufficientVerificationOfDataAuthenticity genuine () :=
  ⟨executable,DataAuthenticity.valid_receipt (m := genuine) trivial⟩

def confined : SphereTransfer Bool Unit Unit Unit where
  product := true
  origin := false
  destination := true
  crossed _ := True
  control := ⟨fun _ _ _ _ _ => False,fun _ _ _ _ _ => some false⟩

theorem confined_execution : DownloadOfCodeWithoutIntegrityCheck (delivery .executable true false) () () ∧
    ¬ IncorrectResourceTransferBetweenSpheres confined :=
  ⟨executable,SphereTransfer.no_new_control (fun _ _ _ _ _ grant => grant.elim)⟩

end CWE.CodeDownloadExamples
