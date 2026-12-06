import Vulnology.CWE.ExceptionTypeBreadth
import Vulnology.Mod.ExceptionalHandling

namespace CWE.ExceptionType

/-- Relating a catch declaration to handling requires a reached occurrence,
the exception actually handled there and a response contract on that exception. -/
theorem catch_implies_755 {sub : T → T → Prop} (sites : L → Site T)
    (m : ExceptionalConditionHandling L T R) (l : L) (response : Option R)
    (caught : CatchForGenericException sub (sites l))
    (scope : m.inScope l) (reached : m.reached l)
    (unusual : m.unusual l (sites l).nominal) (occurred : m.holds l (sites l).nominal)
    (handled : m.responded l (sites l).nominal response)
    (contract : ∀ t, m.intended l t response → ∃ b ∈ (sites l).bounds, sub t b) :
    ImproperExceptionalConditionHandling m l :=
  ⟨scope, reached, (sites l).nominal, response, unusual, occurred, handled,
    fun appropriate => caught.2.2 (contract _ appropriate)⟩

/-- A generic signal instantiated as the actual response to an unusual
condition violates management if its response contract requires specificity. -/
theorem signal_implies_703 {sub : T → T → Prop} (sites : L → Site T)
    (m : ExceptionalConditionManagement L C T) (l : L) (cause : C)
    (signal : ThrowsForGenericException sub (sites l))
    (scope : m.handling.inScope l) (reached : m.handling.reached l)
    (unusual : m.handling.unusual l cause) (occurred : m.handling.holds l cause)
    (raised : m.handling.responded l cause (some (sites l).nominal))
    (contract : ∀ t, m.handling.intended l cause (some t) → ∃ b ∈ (sites l).bounds, sub t b) :
    ImproperExceptionalConditionManagement m l :=
  improperExceptionalHandling_implies_improperExceptionalManagement
    ⟨scope, reached, cause, some (sites l).nominal, unusual, occurred, raised,
      fun appropriate => signal.2.2 (contract _ appropriate)⟩

private def prepared : ExceptionalConditionManagement Unit Nat Nat where
  handling := { inScope := fun _ => True, reached := fun _ => True, unusual := fun _ _ => True,
                holds := fun _ _ => True, responded := fun _ _ r => r = some 0, intended := fun _ _ r => r = some 0 }
  anticipated := fun _ _ => True

/-- A broad catch may choose an appropriate response. A broad declared
interface can also be implemented using only a specific, intended response. -/
theorem appropriate_responses_boundary :
    ∃ m : ExceptionalConditionManagement Unit Nat Nat,
    CatchForGenericException Nat.le ⟨.handler, 1, [0]⟩ ∧
    ThrowsForGenericException Nat.le ⟨.throwsClause, 1, [0]⟩ ∧
    ¬ ImproperExceptionalConditionHandling m.handling () ∧
    ¬ ImproperExceptionalConditionManagement m () := by
  letI : DecidableRel Nat.le := Nat.decLe
  exact ⟨prepared, by decide, by decide, correctResponses_exclude_exceptionalHandlingFailure (fun _ _ _ h => h),
    preparedConditions_exclude_exceptionalManagementFailure (fun _ _ => ⟨trivial, fun _ _ h => h⟩)⟩

end CWE.ExceptionType
