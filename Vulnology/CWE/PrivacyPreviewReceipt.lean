import Vulnology.CWE.UiPreviewSource
import Vulnology.Theories.SourceDigest

namespace CWE.UI.Preview

structure Receipt where
  report : UI.Preview.Report
  source : String
  sourceRevision : String
  reportRevision : String
  release : UI.Preview.Approval

inductive ReceiptError where
  | preview (reason : Error) | differentReport | differentSource
  deriving DecidableEq

def Receipt.interaction (x : Receipt) (rr control : String) : Except ReceiptError Evidence := do
  if !SourceDigest.isSha256 rr || rr != x.reportRevision then throw .differentReport
  if !SourceDigest.isSha256 x.sourceRevision then throw .differentSource
  (UI.Preview.inspect x.report x.source x.sourceRevision rr control (some x.release)).mapError ReceiptError.preview

end CWE.UI.Preview
