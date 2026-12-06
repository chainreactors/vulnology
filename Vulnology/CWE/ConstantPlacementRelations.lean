import Vulnology.CWE.CWE1107SymbolicConstantPlacement
import Vulnology.CWE.CWE1106InsufficientSymbolicConstants

namespace CWE.ConstantPlacement

/-- CWE-1106 and CWE-1107 select different forms at a single use. Other
uses in the same file may independently satisfy either weakness. -/
theorem misplaced_excludes_missing_symbol (p : ConstantPlacement Site Value Symbol Location)
    (centralized isolated : Location → Bool) (mayNeedChange : Site → Prop)
    (misplaced : InsufficientIsolationOfSymbolicConstantDefinitions p centralized isolated) :
    ¬ InsufficientUseOfSymbolicConstants [p.use] mayNeedChange := by
  obtain ⟨symbol, _, _, named, _⟩ := (misplaced_iff _ _ _).mp misplaced
  apply symbolicUses_exclude_insufficientSymbolicConstants
  intro use member
  obtain rfl := List.mem_singleton.mp member
  simp [named]

theorem distinct_uses_can_have_both :
    ∃ (p : ConstantPlacement Nat String Nat Nat) (other : LiteralConstants.Use Nat String Nat),
      p.use.site ≠ other.site ∧ p.use.value = other.value ∧
      InsufficientIsolationOfSymbolicConstantDefinitions p (fun _ => false) (fun _ => false) ∧
      InsufficientUseOfSymbolicConstants [p.use, other] (fun site => site = 1) := by
  refine ⟨⟨⟨0, "ready", .symbolic 8⟩, some (8, 4)⟩, ⟨1, "ready", .literal⟩, ?_⟩
  decide

end CWE.ConstantPlacement
