import Vulnology.CWE.IncompleteCleanupModel
import Vulnology.CWE.IncompleteCleanupOperations
import Vulnology.CWE.IncompleteCleanupInterpretation

namespace CWE.IncompleteCleanupRuntime

theorem evaluate_stops_at_first_error (code available request state reason)
    (failed : state.failure = some reason) : evaluate code available request state = state := by
  simp only [evaluate,failed]
theorem execute_stops_at_first_error (operation available request state history reason)
    (failed : state.failure = some reason) :
    execute operation available request state history = (state,history) := by
  simp only [execute,failed]
theorem execute_appends_full_snapshot (operation available request state history)
    (fresh : state.failure = none) :
    execute operation available request state history =
      (operation available request state,
        history ++ [⟨request.occurrence,summary (operation available request state)⟩]) := by
  simp only [execute,fresh,AuditedEvaluation.record]

end CWE.IncompleteCleanupRuntime

namespace CWE

theorem unknown_cleanup_excludes_459 {m : SupportingResourceCleanup Resource Moment}
    {resource boundary} (unknown : m.completedAsRequired resource boundary = none) :
    ¬ IncompleteCleanup m resource boundary := by
  rintro ⟨_,_,_,_,_,incomplete⟩
  rw [unknown] at incomplete
  contradiction

/-- A Relationship refinement supplies no automatic entailment. The bridge
requires the literal resource/use/deadline and the same residue obligation. -/
theorem multistep_cleanup_implies_literal_under_alignment
    {literal : SupportingResourceCleanup Resource Moment}
    {note : MultistepSupportingCleanup Process Step Resource Moment Information}
    {process : Process} {resource : Resource} {boundary : Moment}
    (actual : IncompleteMultistepCleanup note process)
    (scope : note.inScope process → literal.inScope resource boundary)
    (role : literal.temporaryOrSupporting resource)
    (use : ∃ used, literal.before used boundary ∧ literal.used resource used)
    (due : literal.cleanupDue resource boundary)
    (aligned : ∀ original moment information,
      note.actualEnd process original moment →
      note.mustRemove process original moment information → note.remains process original moment information →
      original = resource ∧ moment = boundary ∧ literal.remains resource boundary ∧
        literal.completedAsRequired resource boundary = some false) :
    IncompleteCleanup literal resource boundary := by
  rcases actual with ⟨inScope,first,second,crucial,original,moment,information,
    _,_,_,_,_,_,_,ended,_,required,residue⟩
  obtain ⟨_,_,remains,incomplete⟩ := aligned original moment information ended required residue
  exact ⟨scope inScope,role,use,due,remains,incomplete⟩

end CWE
