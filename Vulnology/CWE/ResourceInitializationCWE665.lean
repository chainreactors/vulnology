import Vulnology.CWE.ResourceInitialization

/-! CWE-665, Class, Draft. The complete approved initialization obligation
can fail through missing, incorrect, partial or other initializer behavior.
Its contract is independent of the finite set of modeled descendants. -/
namespace CWE

abbrev ImproperInitialization (m : ResourceInitialization Resource Moment)
    (resource : Resource) (moment : Moment) : Prop :=
  m.history.inScope resource moment ∧ m.due resource moment ∧ m.violatesContract resource moment

theorem completeInitializationContract_excludes_improperInitialization
    {m : ResourceInitialization Resource Moment} {resource moment}
    (approved : ¬ m.violatesContract resource moment) :
    ¬ ImproperInitialization m resource moment := by
  rintro ⟨_, _, violation⟩
  exact approved violation

end CWE
