import Vulnology.CWE.ReflectiveSelectionParents
import Vulnology.CWE.SearchOrder

namespace CWE.ReflectiveSelection.Examples

def method : Pair := ⟨true,true,some .refused,some (.selected "method"),some ["class"]⟩
def namedClass : Pair := {method with comparison := some (.selected "method"), actual := some (.selected "class"), permitted := some ["method"]}

theorem class_or_member : method.weakness ∧ namedClass.weakness ∧
    ¬ ({method with external := false}).weakness ∧ ¬ ({method with reflective := false}).weakness ∧
    ¬ ({method with comparison := method.actual}).weakness ∧ ¬ ({method with actual := some .refused}).weakness ∧
    ¬ ({method with comparison := none}).weakness ∧ ¬ ({method with permitted := some ["method"]}).weakness := by decide

theorem read_confined (a : CodeResourceAccess String) (managed : String → Prop)
    (reads : a.read.effective "method" → a.read.intended "method")
    (writes : a.write.effective "method" → a.write.intended "method") :
    method.weakness ∧ ¬ ImproperControlOfDynamicallyManagedCodeResources a managed "method" :=
  ⟨class_or_member.1,CodeResourceAccess.confined reads writes⟩

theorem contained (r : ReferenceResolution Bool (Outcome String) String)
    (inside : ∀ n t, r.uses true n t → r.intended true t) : method.weakness ∧
    ¬ ExternallyControlledReferenceToAnotherSphere
      (EffectiveChoice.asReference r method.model.external method.model.supplies method.model.lookup) true :=
  ⟨class_or_member.1,ControlledReference.contained _ _ inside⟩

theorem validated (v : InputValidation Bool) (correct : v.Correct true) :
    method.weakness ∧ ¬ ImproperInputValidation v true := ⟨class_or_member.1,correctValidation_excludes_improperInputValidation correct⟩

theorem selected_without_flow (e : Execution String P) (idle : ¬ e.invokes "method") :
    method.weakness ∧ ¬ e.unintended "method" := ⟨class_or_member.1,e.uninvoked idle⟩

/-- The root condition can hold with a constant search order and no denied
authority over any element. Loading new code has independent provenance. -/
theorem fixed_path (o : O) (path : List L) (s : SearchOrder O I L)
    (fixed : ∀ c p, s.path o c = some p → p = path) (a : SearchPathAuthority O A I)
    (t : SearchTarget O I L R) (els : SearchElementAuthority O A L)
    (intended : ∀ actor loc, els.controls o actor loc → els.intended o actor loc ≠ some false) :
    method.weakness ∧ ¬ UntrustedSearchPath s a t o ∧ ¬ UncontrolledSearchPathElement s els o :=
  ⟨class_or_member.1,SearchOrder.fixed_excludes_external path fixed a t,SearchElementAuthority.authorized intended⟩

end CWE.ReflectiveSelection.Examples
