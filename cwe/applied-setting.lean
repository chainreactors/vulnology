namespace CWE

/-- One actual assignment in the selected installation or configuration. The origin
identifies the input used in the assignment, including its source occurrence. -/
inductive SettingOperation where | initialize | set
  deriving DecidableEq

structure AppliedSetting (Resource Origin Value : Type) where
  operation : SettingOperation
  resource : Resource
  origin : Origin
  value : Value

end CWE
