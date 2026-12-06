import Vulnology.Mod.SyntaxBoundaries

/-! Residual special-element use, before any successful parse or exploit.
The existing syntax contract supplies nonempty source/output spans and origin
attribution. `usedAsControl` is the approved selected grammar's active control
semantics for this actual output span, not a caller's neutralization-success
flag. It does not assert that a downstream consumer has already run or read it. -/
namespace CWE

structure SpecialElementUse (Input : Type u) (Wire : Type v)
    (Meaning : Type w) (Token : Type z) where
  boundary : SyntaxBoundaries Input Wire Meaning Token
  usedAsControl : Input → Wire → BoundaryUse → Prop

/-- The selected input span should have been neutralized for this role, but
the same actual produced output retains a control-active contribution from it.
Origins may change offsets and lengths, including decoding followed by encoding.
No interpreted meaning, changed parse tree, attacker or downstream read occurs
in this contract. Those are separate claims with separate evidence. -/
abbrev SpecialElementUse.ResidualAt
    (m : SpecialElementUse Input Wire Meaning Token) (input : Input) (wire : Wire)
    (use : BoundaryUse) (sourceStart sourceLength : Nat) : Prop :=
  m.boundary.elements.flow.produced input wire ∧
    use.Valid (m.boundary.tokens wire).length ∧
      0 < sourceLength ∧ sourceStart + sourceLength ≤ (m.boundary.source input).length ∧
        m.boundary.requiresNeutralization input sourceStart sourceLength use.role ∧
          m.boundary.originates input sourceStart sourceLength wire use ∧
            m.usedAsControl input wire use

abbrev SpecialElementUse.Failure
    (m : SpecialElementUse Input Wire Meaning Token) (input : Input) : Prop :=
  m.boundary.elements.flow.inScope input ∧ m.boundary.elements.received input ∧
    ∃ wire use sourceStart sourceLength, m.ResidualAt input wire use sourceStart sourceLength

theorem no_control_use_excludes_residual_special_element
    {m : SpecialElementUse Input Wire Meaning Token} {input}
    (none : ∀ wire use, m.boundary.elements.flow.produced input wire →
      ¬ m.usedAsControl input wire use) : ¬ m.Failure input := by
  rintro ⟨_,_,wire,use,_,_,residual⟩
  exact none wire use residual.1 residual.2.2.2.2.2.2

theorem no_required_span_excludes_residual_special_element
    {m : SpecialElementUse Input Wire Meaning Token} {input}
    (none : ∀ start length role, ¬ m.boundary.requiresNeutralization input start length role) :
    ¬ m.Failure input := by
  rintro ⟨_,_,wire,use,start,length,residual⟩
  exact none start length use.role residual.2.2.2.2.1

end CWE
