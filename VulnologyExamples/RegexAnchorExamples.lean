import Vulnology.CWE.RegexAnchors
import VulnologyExamples.RegularExpressionExamples

namespace CWE.RegexAnchors
open RegularExpressionRuntime RegularExpressionExamples

/-- Only the selected boundary settings change between evaluations. Both runs
use the same byte expression, flags, matching mode, input and execution budget. -/
def comparison (a : Approval) (p : Program) (r : Request) (e : Event) (ran : evaluate p r = .ran e)
    (flags : Flags) (mode : Mode) (rx : Regex) (_ : e.configuration.flags = some flags)
    (_ : e.configuration.mode = some mode) (_ : e.expression = some rx) : Application Unit Configuration (List Nat) :=
  ⟨model a p r e ran, fun _ => e.configuration.use ≠ .observe, fun _ _ => True,
   fun _ side => match side with
     | .start => mode = .full ∨ mode = .prefix ∨ e.configuration.anchorStart = true
     | .finish => mode = .full ∨ e.configuration.anchorEnd = true,
   fun _ result => (run flags mode true true e.configuration.budget rx e.input).result = .ok result⟩

def searched := comparison exactApproval searching (request [88,65,89]) searchEvent search_actual
  plain .search (.literal 65) rfl rfl rfl

theorem search_omits : RegularExpressionWithoutAnchors searched () := by
  refine ⟨(by decide : Use.allowMatches ≠ .observe), ⟨.start,trivial,by change ¬ (Mode.search = .full ∨ Mode.search = .prefix ∨ false = true); decide⟩, search_625, false, ?_, rfl⟩
  exact anchored_search_rejects_surrounding_bytes

def prefixed := comparison exactApproval prefixing (request [65,88]) prefixEvent prefix_actual
  plain .prefix (.literal 65) rfl rfl rfl

theorem prefix_omits_end : RegularExpressionWithoutAnchors prefixed () := by
  exact ⟨(by decide : Use.allowMatches ≠ .observe), ⟨.finish,trivial,by change ¬ (Mode.prefix = .full ∨ false = true); decide⟩, prefix_625, false, rfl, rfl⟩

def tooBroad := comparison exactApproval broad (request [66]) broadEvent broad_actual plain .full .any rfl rfl rfl

theorem permissive_fullmatch : PermissiveRegularExpression tooBroad.restriction () ∧
    ¬ RegularExpressionWithoutAnchors tooBroad () := by
  refine ⟨broad_625, bounded ?_⟩
  intro side _
  cases side <;> exact Or.inl rfl

end CWE.RegexAnchors
