/-! An independently approved established authentication algorithm and the
implementation required to implement it in one context. Inputs may include
challenge state and outputs may include protocol transitions, not just a final
Boolean. The host binds the reference and its required applicability; the
candidate implementation cannot choose its own reference. -/
namespace CWE

structure AuthenticationAlgorithm (Context : Type u) (Input : Type v) (Output : Type w) where
  inScope : Context → Prop
  required : Context → Prop
  inputAllowed : Context → Input → Prop
  reference : Context → Input → Output
  implementation : Context → Input → Output

end CWE
