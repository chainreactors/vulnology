import Vulnology.CWE.ResourceIdentifiers
import Vulnology.Mod.ResourceNames

namespace CWE.ResourceIdentifiers

theorem sharedIdentifier_implies_failedControl {assignments : ResourceIdentifiers C W R K}
    {names : ResourceNaming C I K R} {context : C} {input : I} {key : K}
    (collision : UseOfMultipleResourcesWithDuplicateIdentifier assignments context)
    (selected : ∀ other, assignments.requiresUnique context other → other = key)
    (scope : names.reference.inScope context) (received : names.received context input)
    (identifier : names.identifier context input key) (supplied : names.reference.supplied context key)
    (restriction : ResourceNaming.failedRestriction names.inputRestriction (context, input)
      (names.reference.supplied context key))
    (actual : ∃ r, names.reference.uses context key r)
    (resolve : ∀ w r, assignments.possible context w → assignments.used context w r →
      assignments.named context w r key → names.reference.resolves context key r)
    (uniqueTarget : ∀ a b, names.reference.intended context a → names.reference.intended context b → a = b) :
    ImproperControlOfResourceIdentifiers names context := by
  obtain ⟨other, w, required, possible, a, b, distinct, usedA, namedA, usedB, namedB⟩ := collision
  obtain rfl := selected other required
  refine ⟨input, _, scope, received, identifier, restriction, supplied, actual, ?_⟩
  by_cases intended : names.reference.intended context a
  · exact ⟨b, resolve w b possible usedB namedB, fun second => distinct (uniqueTarget a b intended second)⟩
  · exact ⟨a, resolve w a possible usedA namedA, intended⟩

end CWE.ResourceIdentifiers
