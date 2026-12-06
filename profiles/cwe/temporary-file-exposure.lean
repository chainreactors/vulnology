/-! Exposure kind shared by concrete execution and semantic models. -/
namespace CWE.TemporaryPermissions

inductive TemporaryFileExposure (AccessAction : Type u) where
  | existence
  | access (action : AccessAction)
  deriving DecidableEq, Repr

end CWE.TemporaryPermissions
