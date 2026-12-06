import Vulnology.CWE.SpecialElementUse

/-! CWE-93. Product-specific CR/LF control use on one received input/output.
CRLF, standalone LF and standalone CR are admitted only when the actual chosen
consumer uses that span as a special element. Character presence alone does
not suffice. A successful split or an externally controlled input is not needed. -/
namespace CWE

structure CRLFNeutralization (Input : Type u) (Wire : Type v)
    (Meaning : Type w) (Token : Type z) where
  use : SpecialElementUse Input Wire Meaning Token
  carriageReturn : Token
  lineFeed : Token
  crlfUses : Input → Wire → BoundaryUse → Prop

abbrev CRLFNeutralization.HasCRLF
    (m : CRLFNeutralization Input Wire Meaning Token) (wire : Wire) (use : BoundaryUse) : Prop :=
  m.carriageReturn ∈ ((m.use.boundary.tokens wire).drop use.start).take use.length ∨
    m.lineFeed ∈ ((m.use.boundary.tokens wire).drop use.start).take use.length

abbrev ImproperCRLFNeutralization
    (m : CRLFNeutralization Input Wire Meaning Token) (input : Input) : Prop :=
  m.use.boundary.elements.flow.inScope input ∧ m.use.boundary.elements.received input ∧
    ∃ wire use start length,
      m.use.ResidualAt input wire use start length ∧ m.HasCRLF wire use ∧ m.crlfUses input wire use

theorem crlf_failure_implies_residual_special_element
    {m : CRLFNeutralization Input Wire Meaning Token} {input}
    (bad : ImproperCRLFNeutralization m input) : m.use.Failure input := by
  rcases bad with ⟨scope,received,wire,use,start,length,residual,_,_⟩
  exact ⟨scope,received,wire,use,start,length,residual⟩

theorem neutralized_special_elements_exclude_crlf
    {m : CRLFNeutralization Input Wire Meaning Token} {input}
    (safe : ¬ m.use.Failure input) : ¬ ImproperCRLFNeutralization m input :=
  fun bad => safe (crlf_failure_implies_residual_special_element bad)

theorem no_crlf_control_semantics_excludes_crlf
    {m : CRLFNeutralization Input Wire Meaning Token} {input}
    (none : ∀ wire use, ¬ m.crlfUses input wire use) : ¬ ImproperCRLFNeutralization m input := by
  rintro ⟨_,_,wire,use,_,_,_,_,activeCRLF⟩
  exact none wire use activeCRLF

end CWE
