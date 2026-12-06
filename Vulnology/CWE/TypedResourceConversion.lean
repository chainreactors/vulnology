import Vulnology.CWE.TypeConversionModel
import Vulnology.Mod.TypedResourceProtocol
import Vulnology.CWE.TypeConversionProtocol

/-! A conditional bridge for conversions of views of the same resource.
Source and returned references, the actual result-to-access source edge and the
complete approved conversion contract are explicit obligations. Other kinds of
conversion can supply another binding; taxonomy supplies none of these facts. -/
namespace CWE

structure ResourceViewConversionUse (Source : Type u) (Result : Type v) (Resource : Type w) (Access : Type x) where
  sourceResource : Source → Resource
  resultResource : Result → Option Resource
  feeds : Result → Access → Prop

theorem incompatibleViewAccess_with_bound_conversion_implies_incorrectTypeConversion
    {resource : TypedResource Resource Moment TypeTag Access}
    {conversion : TypeConversion Request Source Result ConversionType}
    {original access request result}
    (use : ResourceViewConversionUse Source Result Resource Access)
    (wrong : IncompatibleTypedResourceAccess resource original access)
    (scope : conversion.inScope request)
    (different : conversion.sourceType request ≠ conversion.targetType request)
    (actual : conversion.calculation.produced request result)
    (binding : ∀ lifetime kind originalType accessedType current,
      resource.origin lifetime original kind originalType →
      resource.accesses access lifetime current accessedType →
      use.sourceResource (conversion.source request) = lifetime ∧
      use.resultResource result = some lifetime ∧ use.feeds result access)
    (sameContract : ∀ lifetime kind originalType accessedType current,
      resource.origin lifetime original kind originalType →
      resource.accesses access lifetime current accessedType →
      use.sourceResource (conversion.source request) = lifetime →
      use.resultResource result = some lifetime → use.feeds result access →
      conversion.calculation.correct request result →
      resource.compatible lifetime original originalType access accessedType) :
    IncorrectTypeConversion conversion request := by
  rcases wrong with ⟨lifetime, kind, originalType, accessedType, current, _, origin, _, used, _, incompatible⟩
  rcases binding lifetime kind originalType accessedType current origin used with ⟨source, target, edge⟩
  exact ⟨scope, different, result, actual, fun correct => incompatible
    (sameContract lifetime kind originalType accessedType current origin used source target edge correct)⟩

end CWE

namespace CWE.TypedResourceProtocol

/-- A source edge binds the actual returned cast result to this exact later
access, including its stable resolved resource and intended command. -/
abbrev conversionUse : ResourceViewConversionUse Pointer (State × Result) Nat AccessExecution where
  sourceResource := Pointer.lifetime
  resultResource := fun result => match result.2 with
    | .casted execution => some execution.resource.lifetime
    | _ => none
  feeds := fun result access => ∃ converted,
    result.2 = .casted converted ∧ access.request.pointer = converted.pointer ∧
    converted.request.intent = .use access.request.command ∧ access.resource = converted.resource

theorem CastContext.approved_fed_access_compatible
    (context : CastContext program environment) {result access}
    (edge : conversionUse.feeds result access)
    (approved : context.conversion.calculation.correct () result) :
    compatibility environment access.resource access.request.pointer.view access.request.command = .ok true := by
  rcases edge with ⟨converted, actual, pointer, intent, resource⟩
  have checkedActual : (cast environment context.before context.request).2 = .casted converted := by
    rw [← approved.2.2.2]
    exact actual
  have sameRequest : converted.request = context.request := by
    have actualSource := checkedActual
    simp only [cast, castWith] at actualSource
    split at actualSource
    · simp [fail, record] at actualSource
    · split at actualSource
      · simp [fail, record] at actualSource
      · split at actualSource
        · simp [fail, record] at actualSource
        · simp only [record] at actualSource
          cases actualSource
          rfl
  rw [resource, pointer]
  apply checked_cast_intended_use_compatible checkedActual
  exact sameRequest.symm ▸ intent

end CWE.TypedResourceProtocol
