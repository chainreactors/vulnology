import Vulnology.CWE.StringLengthConsumption

namespace VulnologyTests.Proofs.StringLengthConsumption

theorem string_length_assessed_parent : (
open CWE CWE.StringLengthSource CWE.UnicodeStringLength in ∀ (r : Report) (i : Input) (a : Option Approval) (e : Option Environment) (o : Observation), inspect r i a e = .ok o → ∀ used : Nat → SensitiveUse → Prop, IncorrectCalculation (o.model used).calculation () ↔ assess r i a e = .ok true ∧ ∃ use, used o.result use
) :=
by intro r i a e o actual used; exact CWE.StringLengthSource.assessed_parent_iff actual used

theorem string_length_assessed_negative : (
open CWE CWE.StringLengthSource CWE.UnicodeStringLength in ∀ (r : Report) (i : Input) (a : Option Approval) (e : Option Environment) (o : Observation), inspect r i a e = .ok o → (assess r i a e = .ok false ↔ ∀ used : Nat → SensitiveUse → Prop, ¬ IncorrectMultibyteStringLength (o.model used) ())
) :=
by intro r i a e o actual; exact CWE.StringLengthSource.assessed_negative_iff actual

end VulnologyTests.Proofs.StringLengthConsumption
