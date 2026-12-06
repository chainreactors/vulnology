import Vulnology.CWE.MutableHandoff

namespace VulnologyTests.Proofs.MutableHandoff

theorem case_374_shared_object : (
open CWE CWE.MutableHandoff in ∀ (d : Delivery Nat Nat) (u : Nat → Prop) (a o : Nat), d.channel = .argument → d.recipient = some a → u a → d.Shared o → PassingMutableObjectsToUntrustedMethod d u
) :=
by intro d u a o channel delivered untrusted shared; exact ⟨channel, a, delivered, untrusted, o, shared⟩

theorem case_374_isolated : (
open CWE CWE.MutableHandoff in ∀ (d : Delivery Nat Nat) (u : Nat → Prop), (∀ o, o ∈ d.original → o ∉ d.writable) → ¬ PassingMutableObjectsToUntrustedMethod d u
) :=
by intro d u isolated; exact CWE.MutableHandoff.isolated_excludes isolated

theorem case_374_undelivered : (
open CWE CWE.MutableHandoff in ∀ (d : Delivery Nat Nat) (u : Nat → Prop), d.recipient = none → ¬ PassingMutableObjectsToUntrustedMethod d u
) :=
by intro d u absent; exact CWE.MutableHandoff.no_delivery_excludes absent

theorem case_374_trusted : (
open CWE CWE.MutableHandoff in ∀ (d : Delivery Nat Nat) (u : Nat → Prop), (∀ a, d.recipient = some a → ¬ u a) → ¬ PassingMutableObjectsToUntrustedMethod d u
) :=
by intro d u trusted; exact CWE.MutableHandoff.trusted_recipient_excludes trusted

theorem case_375_shared_object : (
open CWE CWE.MutableHandoff in ∀ (d : Delivery Nat Nat) (u : Nat → Prop) (a o : Nat), d.channel = .returned → d.recipient = some a → u a → d.Shared o → ReturningMutableObjectToUntrustedCaller d u
) :=
by intro d u a o channel delivered untrusted shared; exact ⟨channel, a, delivered, untrusted, o, shared⟩

theorem case_375_isolated : (
open CWE CWE.MutableHandoff in ∀ (d : Delivery Nat Nat) (u : Nat → Prop), (∀ o, o ∈ d.original → o ∉ d.writable) → ¬ ReturningMutableObjectToUntrustedCaller d u
) :=
by intro d u isolated; exact CWE.MutableHandoff.isolated_excludes isolated

theorem case_375_undelivered : (
open CWE CWE.MutableHandoff in ∀ (d : Delivery Nat Nat) (u : Nat → Prop), d.recipient = none → ¬ ReturningMutableObjectToUntrustedCaller d u
) :=
by intro d u absent; exact CWE.MutableHandoff.no_delivery_excludes absent

theorem case_375_trusted : (
open CWE CWE.MutableHandoff in ∀ (d : Delivery Nat Nat) (u : Nat → Prop), (∀ a, d.recipient = some a → ¬ u a) → ¬ ReturningMutableObjectToUntrustedCaller d u
) :=
by intro d u trusted; exact CWE.MutableHandoff.trusted_recipient_excludes trusted

end VulnologyTests.Proofs.MutableHandoff
