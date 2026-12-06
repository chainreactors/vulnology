import Vulnology.CWE.PathFragment
import Vulnology.Mod.PathEquivalence
import Vulnology.CWE.ParentPaths
import Vulnology.CWE.CWE1284QuantityValidation
import Vulnology.CWE.CWE1285IndexValidation
import Vulnology.CWE.CWE1286SyntaxValidation
import Vulnology.CWE.CWE1287TypeValidation
import Vulnology.CWE.CWE1288ConsistencyValidation
import Vulnology.CWE.CWE1289EquivalenceValidation

/-! A received path spelling, its required validation and its actual special
interpretation are separate. The source span survives construction provenance;
no same-object alias, content disclosure or completed use is assumed. -/
namespace CWE

universe u v

structure PathSpellingInput (Request : Type u) (Resource : Type v) where
  reference : ReferenceResolution Request String Resource
  site : ValidationSite Request
  scopeBinding : ∀ request, site.inScope request ↔ reference.inScope request
  source : Request → String
  constructs : Request → String → String → Prop
  admitted : Request → String → Prop
  admissionBinding : ∀ request name, admitted request name → reference.supplied request name
  applied : Request → PathFragment → String → Resource → Prop
  sourceBinding : ∀ request fragment name target,
    applied request fragment name target → fragment.render = source request
  constructionBinding : ∀ request fragment name target,
    applied request fragment name target → constructs request (source request) name
  resolutionBinding : ∀ request fragment name target,
    applied request fragment name target → reference.resolves request name target

def PathSpellingInput.validation (m : PathSpellingInput Request Resource) : InputValidation Request where
  site := m.site
  property := fun request => ∀ name target, m.constructs request (m.source request) name →
    m.reference.resolves request name target → m.reference.intended request target

abbrev PathSpellingInput.Failure (m : PathSpellingInput Request Resource)
    (form : PathFragment → Prop) (request : Request) : Prop :=
  m.validation.Applies request ∧ ∃ fragment name target, form fragment ∧
    m.applied request fragment name target ∧ m.admitted request name ∧ ¬ m.reference.intended request target

theorem pathSpellingFailure_excludes_required_property
    {m : PathSpellingInput Request Resource} {form : PathFragment → Prop} {request : Request}
    (h : m.Failure form request) : ¬ m.validation.property request := by
  rcases h with ⟨_, fragment, name, target, _, applied, _, outside⟩
  intro valid
  exact outside (valid _ _ (m.constructionBinding _ _ _ _ applied) (m.resolutionBinding _ _ _ _ applied))

theorem correctEnforcedValidation_excludes_pathSpellingFailure
    {m : PathSpellingInput Request Resource} {form : PathFragment → Prop} {request : Request}
    (correct : m.validation.Correct request)
    (gate : ∀ name, m.admitted request name → m.site.check request = some true) :
    ¬ m.Failure form request := by
  intro h
  rcases h.2 with ⟨_, name, _, _, _, admitted, _⟩
  exact pathSpellingFailure_excludes_required_property h
    (Decision.accepted_implies_property correct (gate _ admitted))

theorem pathSpellingFailure_withUse_implies_incorrectResolution
    {m : PathSpellingInput Request Resource} {form : PathFragment → Prop} {request : Request}
    (h : m.Failure form request)
    (used : ∀ fragment name target, m.applied request fragment name target →
      m.admitted request name → m.reference.uses request name target) :
    IncorrectlyResolvedReference m.reference request := by
  rcases h with ⟨scope, fragment, name, target, _, applied, admitted, outside⟩
  exact ⟨(m.scopeBinding _).mp scope.1, name, target, m.admissionBinding _ _ admitted,
    m.resolutionBinding _ _ _ _ applied, used _ _ _ applied admitted, outside⟩

theorem PathSpellingInput.disclosure_of_alias_read
    {m : PathSpellingInput Request Resource} {p : PathEquivalence Request Resource}
    {form : PathFragment → Prop} {request : Request}
    (same : p.reference = m.reference)
    (reads : ∀ fragment name target, form fragment → m.applied request fragment name target →
      m.admitted request name → ¬ m.reference.intended request target →
      (∃ original, p.aliases request original name target) ∧ p.discloses request name target)
    (failure : m.Failure form request) : PathEquivalenceDisclosure p request := by
  obtain ⟨applies, fragment, name, target, shape, applied, admitted, outside⟩ := failure
  obtain ⟨⟨original, alias⟩, read⟩ := reads fragment name target shape applied admitted outside
  refine ⟨?_, original, name, target, alias, ?_, read, ?_⟩
  · exact same.symm ▸ (m.scopeBinding request).mp applies.1
  · exact same.symm ▸ m.admissionBinding request name admitted
  · exact same.symm ▸ outside

theorem PathEquivalence.no_disclosure_without_use
    {p : PathEquivalence Request Resource} {request : Request}
    (unused : ∀ name target, ¬ p.reference.uses request name target) :
    ¬ PathEquivalenceDisclosure p request :=
  noDisclosure_excludes_pathEquivalence fun name target read =>
    unused name target (p.disclosureBinding request name target read)

theorem pathSpellingFailure_weaken_form
    {m : PathSpellingInput Request Resource} {first second : PathFragment → Prop} {request : Request}
    (weaken : ∀ fragment, first fragment → second fragment) (h : m.Failure first request) :
    m.Failure second request := by
  rcases h with ⟨scope, fragment, name, target, form, rest⟩
  exact ⟨scope, fragment, name, target, weaken _ form, rest⟩

namespace PathSpellingSyntax

def Trailing (character : Char) (minimum : Nat) (fragment : PathFragment) : Prop :=
  fragment.before ≠ [] ∧ fragment.after = [] ∧ ∃ count, minimum ≤ count ∧ fragment.value = List.replicate count character

def Leading (character : Char) (minimum : Nat) (fragment : PathFragment) : Prop :=
  fragment.before = [] ∧ fragment.after ≠ [] ∧ ∃ count, minimum ≤ count ∧ fragment.value = List.replicate count character

def Internal (character : Char) (minimum : Nat) (fragment : PathFragment) : Prop :=
  fragment.before ≠ [] ∧ fragment.after ≠ [] ∧ ∃ count, minimum ≤ count ∧ fragment.value = List.replicate count character

def DotDirectory (fragment : PathFragment) : Prop := fragment.value = ['/', '.', '/']

theorem trailing_weaken_minimum {character first second fragment} (bound : first ≤ second)
    (h : Trailing character second fragment) : Trailing character first fragment := by
  rcases h with ⟨before, after, count, countBound, value⟩
  exact ⟨before, after, count, Nat.le_trans bound countBound, value⟩

end PathSpellingSyntax
end CWE
