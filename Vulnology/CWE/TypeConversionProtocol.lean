import Vulnology.CWE.TypeConversionModel
import Vulnology.Mod.TypedResourceProtocol

/-! An execution-indexed pointer-view conversion fixture reuses the typed
resource machine. Its complete approved contract is the checked operation on
the SAME initial state, actual source pointer, intended target and use context.
Only a CastContext with a closed actual cast result admits this model; errors,
unknown observations or a report's casted label cannot construct one. -/
namespace CWE.TypedResourceProtocol

abbrev CastContext.conversion (context : CastContext program environment) :
    TypeConversion Unit Pointer (State × Result) View where
  inScope := fun _ => True
  source := fun _ => context.request.pointer
  sourceType := fun _ => context.request.pointer.view
  targetType := fun _ => context.request.target
  executes := fun _ source sourceType targetType result =>
    source = context.request.pointer ∧ sourceType = context.request.pointer.view ∧
    targetType = context.request.target ∧
    result = castWith program.castMode environment context.before context.request
  contract := fun _ source sourceType targetType result =>
    source = context.request.pointer ∧ sourceType = context.request.pointer.view ∧
    targetType = context.request.target ∧
    result = cast environment context.before context.request
  consumed := fun _ _ _ => False

theorem checked_cast_context_excludes_incorrectConversion (context : CastContext checked environment) :
    ¬ IncorrectTypeConversion context.conversion () := by
  apply correctConversions_exclude_incorrectTypeConversion
  intro result actual
  exact actual

theorem cast_with_rejected_reference_is_incorrectConversion
    (context : CastContext program environment)
    (different : context.request.pointer.view ≠ context.request.target)
    (rejected : (cast environment context.before context.request).2 = .error reason) :
    IncorrectTypeConversion context.conversion () := by
  refine ⟨trivial, different,
    castWith program.castMode environment context.before context.request, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, _, accepted⟩
  have same := congrArg Prod.snd accepted
  rw [context.actual, rejected] at same
  cases same

end CWE.TypedResourceProtocol
