namespace SourceBodyTokens

inductive Role where
  | operator
  | operand
  deriving DecidableEq

structure Token where
  role : Role
  spelling : String
  deriving DecidableEq

end SourceBodyTokens
