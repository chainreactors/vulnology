import Vulnology.CWE.BehavioralEvolution

namespace CWE

/-- The same entity's behavior changes in a new version or environment, and
its interacting partner does not know or cannot manage that exact change.
Incorrect integrated actions and independent component correctness are not
extra requirements of CWE-439's description. -/
def BehavioralChangeInNewVersionOrEnvironment
    {Context : Type u} {Entity : Type v} {Snapshot : Type w} {Scenario : Type x}
    {Outcome : Type y} {Version : Type z} {Environment : Type a}
    (m : BehavioralEvolution.Model Context Entity Snapshot Scenario Outcome Version Environment)
    (context : Context) : Prop :=
  m.inScope context ∧ ∃ entity partner before after scenario outcome,
    entity ≠ partner ∧ m.interacts context entity partner scenario ∧
      m.UnhandledChange context entity partner before after scenario outcome

end CWE
