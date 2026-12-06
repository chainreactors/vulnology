import Vulnology.CWE.FunctionUse

namespace CWE

/-- Source attribution is for a particular operand of a particular executed
call. Equal string values can come from entirely different origins. -/
structure FormatOperand (Request Function Argument Environment Result Origin : Type) where
  use : FunctionUse Request Function (List Argument) Environment Result
  formatSlot : Function → Nat → Prop
  asString : Argument → Option String
  originates : Request → Function → Nat → Argument → Origin → Prop
  external : Request → Origin → Prop

namespace FormatOperand

structure Binding (Function Argument Origin : Type) where
  callee : Function
  slot : Nat
  argument : Argument
  source : Origin

variable {Q F A E R S : Type}

def used (m : FormatOperand Q F A E R S) (q : Q) (b : Binding F A S) : Prop :=
  m.use.ObservedWith q fun f args =>
    f = b.callee ∧ m.formatSlot f b.slot ∧ args[b.slot]? = some b.argument ∧
    (m.asString b.argument).isSome = true ∧ m.originates q f b.slot b.argument b.source

end FormatOperand

variable {Q F A E R S : Type}

def UseOfExternallyControlledFormatString (m : FormatOperand Q F A E R S) (q : Q) : Prop :=
  ∃ b, m.used q b ∧ m.external q b.source

theorem FormatOperand.no_invocation {m : FormatOperand Q F A E R S} {q}
    (skipped : ∀ f args env result, ¬ m.use.invokes q f args env result) :
    ¬ UseOfExternallyControlledFormatString m q := by
  rintro ⟨_,⟨_,f,args,env,result,invoked,_⟩,_⟩
  exact skipped f args env result invoked.1

theorem FormatOperand.internal_formats {m : FormatOperand Q F A E R S} {q}
    (internal : ∀ b, m.used q b → ¬ m.external q b.source) :
    ¬ UseOfExternallyControlledFormatString m q :=
  fun ⟨b,used,external⟩ => internal b used external

end CWE
