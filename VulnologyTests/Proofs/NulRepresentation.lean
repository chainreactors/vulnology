import Vulnology.CWE.NulRepresentation

namespace VulnologyTests.Proofs.NulRepresentation

theorem case_626_changed : (
open CWE CWE.NulRepresentation in NullByteInteractionError changed.model ()
) :=
by decide

theorem case_626_preserved : (
open CWE CWE.NulRepresentation in let a := {changed with actual := changed.intended}; ¬ NullByteInteractionError a.model ()
) :=
by decide

theorem case_626_same_endpoint : (
open CWE CWE.NulRepresentation in let a := {changed with receiver := changed.sender}; ¬ NullByteInteractionError a.model ()
) :=
by decide

theorem case_626_not_transferred : (
open CWE CWE.NulRepresentation in let a := {changed with transferred := false}; ¬ NullByteInteractionError a.model ()
) :=
by decide

theorem case_626_unrelated : (
open CWE CWE.NulRepresentation in let a := {changed with attributed := false}; ¬ NullByteInteractionError a.model ()
) :=
by decide

theorem case_626_no_source_zero : (
open CWE CWE.NulRepresentation in let a := {changed with source := [65,66,67]}; ¬ NullByteInteractionError a.model ()
) :=
by decide

theorem case_626_wrong_position : (
open CWE CWE.NulRepresentation in let a := {changed with position := some 0}; ¬ NullByteInteractionError a.model ()
) :=
by decide

theorem case_626_unlocated : (
open CWE CWE.NulRepresentation in let a := {changed with position := none}; ¬ NullByteInteractionError a.model ()
) :=
by decide

theorem case_626_within_component : (
open CWE CWE.NulRepresentation in let a := {changed with receiver := (changed.sender.1,"terminated")}; NullByteInteractionError a.model ()
) :=
by decide

theorem case_626_source_nul : (
open CWE CWE.NulRepresentation in ∀ {I W M C F : Type} {m : Crossing I W M C F} {i}, NullByteInteractionError m i → 0 ∈ m.source i
) :=
CWE.NulRepresentation.source_nul

end VulnologyTests.Proofs.NulRepresentation
