import Vulnology.CWE.NulRepresentation
import Vulnology.Mod.SyntaxBoundaries

namespace CWE.NulRepresentation

variable {I W M C F : Type}

/-- The terminator parent needs a parsed, nonempty terminator event on the same
wire, attributed to the source zero. Other roles for a NUL are possible. -/
theorem to_147 {m : Crossing I W M C F} {p : SyntaxBoundaries I W M Nat} {i}
    (h : NullByteInteractionError m i) (elements : p.elements = m.effects.elements) (source : p.source i = m.source i)
    (trace : ∀ wire outcome pos, m.effects.observes i wire outcome pos → (m.source i)[pos]? = some 0 →
      (p.parse wire).outcome = outcome ∧ ∃ use ∈ (p.parse wire).boundaries,
        use.role = .terminator ∧ use.Valid (p.tokens wire).length ∧
        p.requiresNeutralization i pos 1 .terminator ∧ p.originates i pos 1 wire use) :
    InputTerminatorNeutralization p i := by
  rcases h with ⟨scope,received,wire,outcome,pos,changed,observed,zero,_⟩
  obtain ⟨parsed,use,member,role,valid,required,origin⟩ := trace wire outcome pos observed zero
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp zero
  exact ⟨elements ▸ scope,elements ▸ received,wire,use,pos,1,elements ▸ parsed ▸ changed,
    member,role,valid,by decide,source ▸ bound,required,origin⟩

theorem no_terminator {W M : Type} (p : SyntaxBoundaries Unit W M Nat)
    (absent : ∀ wire use, use ∈ (p.parse wire).boundaries → use.role ≠ .terminator) :
    NullByteInteractionError changed.model () ∧ ¬ InputTerminatorNeutralization p () := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,_,wire,use,_,_,_,member,role,_⟩
  exact absent wire use member role

end CWE.NulRepresentation
