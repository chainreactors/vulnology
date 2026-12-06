/-! Transformations describe actual occurrences, their bound input/output and
the independently required property at the chosen output boundary. Internal
intermediates are not automatically published outputs. -/
namespace CWE

universe u v

structure DataTransformation (Request : Type u) (Value : Type v) (Result : Type v := Value) where
  inScope : Request → Prop
  input : Request → Value
  output : Request → Result
  performed : Request → Value → Result → Prop
  required : Request → Result → Prop

abbrev DataTransformation.Applied (t : DataTransformation Request Value Result) (request : Request) : Prop :=
  t.performed request (t.input request) (t.output request)

structure DataFilter (Request : Type u) (Value : Type v) where
  transformation : DataTransformation Request Value
  reduces : Request → Value → Value → Prop
  reductionChanges : ∀ request input output, reduces request input output → input ≠ output

structure Canonicalization (Request : Type u) (Value : Type v) where
  transformation : DataTransformation Request Value
  canonical : Value → Prop
  equivalent : Value → Value → Prop
  canonicalOutput : ∀ request input output,
    transformation.performed request input output → canonical output
  equivalentOutput : ∀ request input output,
    transformation.performed request input output → equivalent input output

end CWE
