import Vulnology.Mod.DataTransformation
import Vulnology.CWE.RepresentationTransformation

/-! CWE-1474, Class. An actual representation change loses or introduces an
interpretation under the independently approved meaning of each format. -/
namespace CWE

abbrev NonEquivalentTransformation
    (t : RepresentationTransformation Request Source Target Meaning) (request : Request) : Prop :=
  t.transformation.inScope request ∧ t.transformation.Applied request ∧ ¬ t.Equivalent request

theorem meaningPreservation_excludes_nonEquivalentTransformation
    {t : RepresentationTransformation Request Source Target Meaning}
    (preserves : ∀ request, t.transformation.inScope request → t.transformation.Applied request →
      t.Equivalent request) (request : Request) : ¬ NonEquivalentTransformation t request := by
  rintro ⟨scope, applied, wrong⟩
  exact wrong (preserves request scope applied)

theorem lostMeaning_implies_nonEquivalentTransformation
    {t : RepresentationTransformation Request Source Target Meaning} {request : Request}
    (scope : t.transformation.inScope request) (applied : t.transformation.Applied request)
    {meaning : Meaning} (original : t.sourceMeaning request (t.transformation.input request) meaning)
    (lost : ¬ t.targetMeaning request (t.transformation.output request) meaning) :
    NonEquivalentTransformation t request :=
  ⟨scope, applied, fun equal => lost ((equal meaning).mp original)⟩

theorem introducedMeaning_implies_nonEquivalentTransformation
    {t : RepresentationTransformation Request Source Target Meaning} {request : Request}
    (scope : t.transformation.inScope request) (applied : t.transformation.Applied request)
    {meaning : Meaning} (added : t.targetMeaning request (t.transformation.output request) meaning)
    (absent : ¬ t.sourceMeaning request (t.transformation.input request) meaning) :
    NonEquivalentTransformation t request :=
  ⟨scope, applied, fun equal => absent ((equal meaning).mpr added)⟩

end CWE
