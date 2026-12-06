import Vulnology.CWE.EntityReliance

/-! CWE-758: an actual entity use relies on a property outside its approved
guarantees. Current success is compatible with missing guarantees. -/
namespace CWE

def RelianceOnUnguaranteedBehavior
    (m : EntityReliance Request Entity Usage Environment Outcome Property) (request : Request) : Prop :=
  m.inScope request ∧ ∃ entity usage environment outcome property,
    m.uses request entity usage environment outcome ∧
      m.relies request entity usage environment outcome property ∧
        ¬ m.guaranteed entity usage environment property

theorem guaranteedActualReliance_excludes_758
    {m : EntityReliance Request Entity Usage Environment Outcome Property} {request}
    (guarantees : ∀ entity usage environment outcome property,
      m.uses request entity usage environment outcome →
      m.relies request entity usage environment outcome property →
      m.guaranteed entity usage environment property) :
    ¬ RelianceOnUnguaranteedBehavior m request := by
  rintro ⟨_, entity, usage, environment, outcome, property, used, relied, absent⟩
  exact absent (guarantees entity usage environment outcome property used relied)

end CWE
