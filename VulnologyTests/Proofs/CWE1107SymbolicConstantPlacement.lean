import Vulnology.CWE.CWE1107SymbolicConstantPlacement

namespace VulnologyTests.Proofs.CWE1107SymbolicConstantPlacement

theorem case_1107_resolved_definition : (
open CWE in ∀ (p : ConstantPlacement Nat String Nat Nat) (c i : Nat → Bool), InsufficientIsolationOfSymbolicConstantDefinitions p c i ↔ ∃ symbol loc, p.definition = some (symbol, loc) ∧ p.use.form = .symbolic symbol ∧ c loc = false ∧ i loc = false
) :=
open CWE in ConstantPlacement.misplaced_iff

theorem case_1107_misplaced : (
open CWE in InsufficientIsolationOfSymbolicConstantDefinitions (⟨⟨2, "ready", .symbolic 8⟩, some (8, 42)⟩ : ConstantPlacement Nat String Nat Nat) (fun _ => false) (fun _ => false)
) :=
open CWE in by decide

theorem case_1107_isolated : (
open CWE in ¬ InsufficientIsolationOfSymbolicConstantDefinitions (⟨⟨2, "ready", .symbolic 8⟩, some (8, 42)⟩ : ConstantPlacement Nat String Nat Nat) (fun _ => false) (fun _ => true)
) :=
open CWE in by decide

theorem case_1107_centralized : (
open CWE in ¬ InsufficientIsolationOfSymbolicConstantDefinitions (⟨⟨2, "ready", .symbolic 8⟩, some (8, 42)⟩ : ConstantPlacement Nat String Nat Nat) (fun _ => true) (fun _ => false)
) :=
open CWE in by decide

theorem case_1107_unrelated_definition : (
open CWE in ¬ InsufficientIsolationOfSymbolicConstantDefinitions (⟨⟨2, "ready", .symbolic 8⟩, some (9, 42)⟩ : ConstantPlacement Nat String Nat Nat) (fun _ => false) (fun _ => false)
) :=
open CWE in by decide

theorem case_1107_inline_literal : (
open CWE in ¬ InsufficientIsolationOfSymbolicConstantDefinitions (⟨⟨2, "ready", .literal⟩, some (8, 42)⟩ : ConstantPlacement Nat String Nat Nat) (fun _ => false) (fun _ => false)
) :=
open CWE in by decide

end VulnologyTests.Proofs.CWE1107SymbolicConstantPlacement
