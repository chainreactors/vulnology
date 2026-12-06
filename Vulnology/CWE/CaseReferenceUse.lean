import Vulnology.CWE.CaseResourceRuntime
import Vulnology.Mod.ReferenceResolution

namespace CWE.CaseResourceRuntime

def referenceResolution (program : Program) (intended : Request → Nat → Prop) :
    ReferenceResolution Request (List Nat) Nat where
  inScope := fun request => request.name.isSome = true
  supplied := fun request name => request.name = some name
  resolves := fun request name resource => ∃ event, evaluate program request = .ran event ∧
    event.name = name ∧ event.result = true ∧ event.target.identity = resource
  uses := fun request name resource => ∃ event, evaluate program request = .ran event ∧
    event.name = name ∧ event.behavior = .opened resource
  intended := intended

theorem caseMismatch_resolvesAndOpensOutside {program request event intended}
    (observed : evaluate program request = .ran event)
    (wrong : ImproperHandlingOfCaseSensitivity (model program request event observed) ())
    (supplied : request.name = some event.name)
    (different : equivalent event.target.policy event.name event.target.canonical = false)
    (opened : event.behavior = .opened event.target.identity)
    (outside : ¬ intended request event.target.identity) :
    IncorrectlyResolvedReference (referenceResolution program intended) request := by
  obtain ⟨result, performed, _, _, mismatch, _⟩ := wrong
  have reported : event.result = result := Option.some.inj performed.2.2
  change result ≠ equivalent event.target.policy event.name event.target.canonical at mismatch
  rw [different] at mismatch
  have matched : event.result = true := by
    cases result
    · exact (mismatch rfl).elim
    · exact reported
  exact ⟨by simp [referenceResolution, supplied], event.name, event.target.identity, supplied,
    ⟨event, observed, rfl, matched, rfl⟩, ⟨event, observed, rfl, opened⟩, outside⟩

theorem noOpenedResource_excludes_wrongReference {program request event intended}
    (observed : evaluate program request = .ran event)
    (absent : ∀ resource, event.behavior ≠ .opened resource) :
    ¬ IncorrectlyResolvedReference (referenceResolution program intended) request := by
  rintro ⟨_, _, resource, _, _, ⟨actual, ran, _, opened⟩, _⟩
  obtain rfl : actual = event := Evaluation.ran.inj (ran.symm.trans observed)
  exact absent resource opened

end CWE.CaseResourceRuntime
