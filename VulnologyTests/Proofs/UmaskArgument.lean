import Vulnology.CWE.UmaskArgument

namespace VulnologyTests.Proofs.UmaskArgument

theorem case_560_decision : (
open CWE CWE.UmaskArgument CWE.TemporaryPermissions in ∀ e : Observation, UseOfUmaskWithChmodStyleArgument e.model () ↔ e.entered ∧ e.specified = .grants ∧ ¬ e.contract.permits e.supplied
) :=
CWE.UmaskArgument.Observation.decision

theorem case_560_same_operand : (
open CWE CWE.UmaskArgument CWE.TemporaryPermissions in UseOfUmaskWithChmodStyleArgument deniedRead.model () ∧ ¬ UseOfUmaskWithChmodStyleArgument ({deniedRead with specified := .clears}).model ()
) :=
CWE.UmaskArgument.same_operand

theorem case_560_different_scope : (
open CWE CWE.UmaskArgument CWE.TemporaryPermissions in UseOfUmaskWithChmodStyleArgument ({deniedRead with contract := .processMask noneMode}).model () ∧ ¬ UseOfUmaskWithChmodStyleArgument ({deniedRead with contract := .creationMode noneMode noneMode}).model ()
) :=
CWE.UmaskArgument.other_requested_bits

theorem case_560_multiple_valid_masks : (
open CWE CWE.UmaskArgument CWE.TemporaryPermissions in (Contract.creationMode noneMode noneMode).permits ownerRead ∧ (Contract.creationMode noneMode noneMode).permits noneMode ∧ ownerRead ≠ noneMode
) :=
by decide

theorem case_560_stored_and_effective : (
open CWE CWE.UmaskArgument CWE.TemporaryPermissions in ownerRead.masked ownerRead = noneMode ∧ ownerRead ≠ noneMode
) :=
by decide

theorem case_560_skipped : (
open CWE CWE.UmaskArgument CWE.TemporaryPermissions in ¬ UseOfUmaskWithChmodStyleArgument ({deniedRead with entered := false}).model ()
) :=
by decide

theorem case_560_never_grants_unrequested : (
open CWE CWE.UmaskArgument CWE.TemporaryPermissions in ∀ (requested mask : Mode) (who : PrincipalClass) (action : ModeAction), ((requested.masked mask).forClass who).permits action = true → (requested.forClass who).permits action = true
) :=
CWE.TemporaryPermissions.masked_mode_never_adds_a_grant

theorem case_560_to_687 : (
open CWE CWE.UmaskArgument CWE.TemporaryPermissions in ∀ {C F E O T R : Type} {m : Model C} {c : C} {p : FunctionArguments C F Mode E O T Mode R} (callee : F), UseOfUmaskWithChmodStyleArgument m c → p.use.inScope c → (∀ a, m.argument c = some a → ∃ env out, p.Invoked c callee [a] env out) → (∀ a, m.argument c = some a → p.valueAllowed c callee 0 (p.valueOf a) → m.allowedMask c a) → FunctionCallWithIncorrectlySpecifiedArgumentValue p c
) :=
by intros C F E O T R m c p callee bad scope entered values; exact CWE.UmaskArgument.to_687 callee bad scope entered values

theorem case_560_without_687 : (
open CWE CWE.UmaskArgument CWE.TemporaryPermissions in ∀ {F E O T R : Type} (p : FunctionArguments Unit F Mode E O T Mode R), (∀ f i v, p.valueAllowed () f i v) → UseOfUmaskWithChmodStyleArgument deniedRead.model () ∧ ¬ FunctionCallWithIncorrectlySpecifiedArgumentValue p ()
) :=
fun p permitted => CWE.UmaskArgument.without_687 p permitted

end VulnologyTests.Proofs.UmaskArgument
