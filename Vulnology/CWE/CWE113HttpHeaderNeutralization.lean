import Vulnology.CWE.SpecialElementUse

/-! CWE-113. The selected source span comes from an HTTP agent/component and
its contribution is actually included in an outgoing request OR response header.
The chosen header grammar gives the residual output span active special-element
semantics. CR/LF, HT/SP and encodings are format-relative, never bare labels.
The agent can be internal; no downstream parse, network send or exploit is needed. -/
namespace CWE

universe a

inductive HTTPHeaderDirection where
  | request | response
  deriving DecidableEq

structure HTTPHeaderNeutralization (Input : Type u) (Wire : Type v)
    (Meaning : Type w) (Token : Type z) (Agent : Type a) where
  use : SpecialElementUse Input Wire Meaning Token
  fromAgent : Input → Nat → Nat → Agent → Prop
  includedInHeaders : Input → Wire → BoundaryUse → HTTPHeaderDirection → Prop
  headerUses : Input → Wire → BoundaryUse → HTTPHeaderDirection → Prop

abbrev ImproperHTTPHeaderNeutralization
    (m : HTTPHeaderNeutralization Input Wire Meaning Token Agent) (input : Input) : Prop :=
  m.use.boundary.elements.flow.inScope input ∧ m.use.boundary.elements.received input ∧
    ∃ agent direction wire use start length,
      m.fromAgent input start length agent ∧ m.includedInHeaders input wire use direction ∧
        m.use.ResidualAt input wire use start length ∧ m.headerUses input wire use direction

theorem http_header_failure_implies_residual_special_element
    {m : HTTPHeaderNeutralization Input Wire Meaning Token Agent} {input}
    (bad : ImproperHTTPHeaderNeutralization m input) : m.use.Failure input := by
  rcases bad with ⟨scope,received,_,_,wire,use,start,length,_,_,residual,_⟩
  exact ⟨scope,received,wire,use,start,length,residual⟩

theorem no_included_header_excludes_http_header_failure
    {m : HTTPHeaderNeutralization Input Wire Meaning Token Agent} {input}
    (none : ∀ wire use direction, ¬ m.includedInHeaders input wire use direction) :
    ¬ ImproperHTTPHeaderNeutralization m input := by
  rintro ⟨_,_,_,direction,wire,use,_,_,_,included,_,_⟩
  exact none wire use direction included

end CWE
