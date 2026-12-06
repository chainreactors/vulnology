import Vulnology.CWE.SpecialElementUse

/-! CWE-117. The product constructs a log message from external input and
actually writes that same output to a log whose selected format uses the
unneutralized special element. `fromExternal` binds the selected source span;
a harmless external field cannot lend its origin to a local dangerous field.
Special elements need not contain CR/LF. No reader or successful spoof is needed. -/
namespace CWE

universe a

structure LogNeutralization (Input : Type u) (Wire : Type v)
    (Meaning : Type w) (Token : Type z) (Log : Type a) where
  use : SpecialElementUse Input Wire Meaning Token
  fromExternal : Input → Nat → Nat → Prop
  written : Input → Wire → Log → Prop
  formatUses : Log → Wire → BoundaryUse → Prop

abbrev ImproperLogNeutralization
    (m : LogNeutralization Input Wire Meaning Token Log) (input : Input) : Prop :=
  m.use.boundary.elements.flow.inScope input ∧ m.use.boundary.elements.received input ∧
    m.use.boundary.elements.externallyInfluenced input ∧ m.use.boundary.elements.constructed input ∧
      ∃ log wire use start length,
        m.fromExternal input start length ∧ m.written input wire log ∧
          m.use.ResidualAt input wire use start length ∧ m.formatUses log wire use

theorem log_failure_implies_residual_special_element
    {m : LogNeutralization Input Wire Meaning Token Log} {input}
    (bad : ImproperLogNeutralization m input) : m.use.Failure input := by
  rcases bad with ⟨scope,received,_,_,_,wire,use,start,length,_,_,residual,_⟩
  exact ⟨scope,received,wire,use,start,length,residual⟩

theorem no_log_write_excludes_log_failure
    {m : LogNeutralization Input Wire Meaning Token Log} {input}
    (none : ∀ wire log, ¬ m.written input wire log) : ¬ ImproperLogNeutralization m input := by
  rintro ⟨_,_,_,_,log,wire,_,_,_,_,written,_,_⟩
  exact none wire log written

theorem no_external_input_excludes_log_failure
    {m : LogNeutralization Input Wire Meaning Token Log} {input}
    (internal : ¬ m.use.boundary.elements.externallyInfluenced input) :
    ¬ ImproperLogNeutralization m input :=
  fun bad => internal bad.2.2.1

end CWE
