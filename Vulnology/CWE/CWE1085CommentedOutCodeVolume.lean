namespace CWE.CommentedOutCode

structure Inventory (Callable Site : Type) where
  callable : Callable
  disabled : List Site

structure Standard (Callable : Type) where
  callable : Callable
  maxLines : Nat

def Inventory.volume {Callable Site : Type} [DecidableEq Site] (measured : Inventory Callable Site) : Nat :=
  measured.disabled.eraseDups.length

end CWE.CommentedOutCode

namespace CWE

open CommentedOutCode

def InvokableWithExcessiveCommentedOutCode {Callable Site : Type} [DecidableEq Callable] [DecidableEq Site]
    (standard : Standard Callable) (measured : Inventory Callable Site) : Prop :=
  standard.callable = measured.callable ∧ measured.volume > standard.maxLines

instance {Callable Site : Type} [DecidableEq Callable] [DecidableEq Site]
    (standard : Standard Callable) (measured : Inventory Callable Site) :
    Decidable (InvokableWithExcessiveCommentedOutCode standard measured) := by
  unfold InvokableWithExcessiveCommentedOutCode
  infer_instance

end CWE
