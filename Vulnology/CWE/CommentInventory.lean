namespace CWE.Conventions.CommentStyle

inductive Form where
  | line
  | block
  | docBlock
  deriving DecidableEq

structure Comment where
  site : Nat
  form : Form
  body : List Char

structure Inventory where
  scope : String
  language : String
  comments : List Comment

end CWE.Conventions.CommentStyle
