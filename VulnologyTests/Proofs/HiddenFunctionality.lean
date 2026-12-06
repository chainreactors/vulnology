import Vulnology.CWE.HiddenFunctionality

namespace VulnologyTests.Proofs.HiddenFunctionality

theorem case_912_hidden_upload : (
open CWE CWE.HiddenFunctionality in HiddenFunctionality hiddenUpload.model ()
) :=
by decide

theorem case_912_documented_only : (
open CWE CWE.HiddenFunctionality in ¬ HiddenFunctionality documentedOnly.model ()
) :=
by decide

theorem case_912_without_publication : (
open CWE CWE.HiddenFunctionality in HiddenFunctionality hiddenUpload.model () ∧ ¬ IncorrectProvisionOfSpecifiedFunctionality unpublished ()
) :=
CWE.HiddenFunctionality.hidden_without_publication

theorem case_912_to_684 : (
open CWE CWE.HiddenFunctionality in ∀ {P B S : Type} {m : Model P B} {p : P}, HiddenFunctionality m p → ∀ (pm : SpecifiedBehavior.PublishedModel P Unit Unit B S) (s : S), pm.published p s → (pm.behavior s).inScope p → (pm.behavior s).specified p () () → (∀ b, m.provides p b → (pm.behavior s).performs p () () b) → (∀ b, (pm.behavior s).conforms p () () b → m.specified b) → IncorrectProvisionOfSpecifiedFunctionality pm p
) :=
fun h pm s published scope covers performs closed => CWE.HiddenFunctionality.to_684 h pm s published scope covers performs closed

theorem case_506_assessed_code : (
open CWE CWE.HiddenFunctionality in documentedWipe.embeddedMalicious
) :=
by decide

theorem case_506_unassessed_code : (
open CWE CWE.HiddenFunctionality in ¬ hiddenUpload.embeddedMalicious
) :=
by decide

theorem case_506_documented_malicious : (
open CWE CWE.HiddenFunctionality in documentedWipe.embeddedMalicious ∧ ¬ HiddenFunctionality documentedWipe.model ()
) :=
CWE.HiddenFunctionality.documented_malicious

theorem case_506_to_912 : (
open CWE CWE.HiddenFunctionality in ∀ {P B : Type} {m : Model P B} {p : P} {appears : B → Prop} {b : B}, EmbeddedMaliciousCode (m.codeReview p appears) b → m.hidden b → HiddenFunctionality m p
) :=
CWE.HiddenFunctionality.malicious_to_912

theorem case_507_hidden_upload : (
open CWE CWE.HiddenFunctionality in TrojanHorse hiddenUpload.model ()
) :=
by decide

theorem case_507_within_policy : (
open CWE CWE.HiddenFunctionality in ¬ TrojanHorse ({ hiddenUpload with violating := [] } : Catalog).model ()
) :=
by decide

theorem case_507_without_assessment : (
open CWE CWE.HiddenFunctionality in TrojanHorse hiddenUpload.model () ∧ ¬ hiddenUpload.embeddedMalicious
) :=
CWE.HiddenFunctionality.trojan_without_assessment

theorem case_507_to_506 : (
open CWE CWE.HiddenFunctionality in ∀ {P B : Type} {m : Model P B} {p : P} {appears : B → Prop}, TrojanHorse m p → (∀ b, m.hidden b → m.violatesPolicy b → appears b) → ∃ b, EmbeddedMaliciousCode (m.codeReview p appears) b
) :=
CWE.HiddenFunctionality.trojan_to_506

theorem case_508_hidden_upload : (
open CWE CWE.HiddenFunctionality in NonReplicatingMaliciousCode hiddenUpload.model ()
) :=
by decide

theorem case_508_replicating : (
open CWE CWE.HiddenFunctionality in TrojanHorse replicating.model () ∧ ¬ NonReplicatingMaliciousCode replicating.model ()
) :=
CWE.HiddenFunctionality.replicating_not_nonreplicating

theorem case_508_to_507 : (
open CWE CWE.HiddenFunctionality in ∀ {P B : Type} {m : Model P B} {p : P}, NonReplicatingMaliciousCode m p → TrojanHorse m p
) :=
CWE.HiddenFunctionality.nonreplicating_to_507

theorem case_509_replicating_upload : (
open CWE CWE.HiddenFunctionality in ReplicatingMaliciousCode replicating.model ()
) :=
by decide

theorem case_509_nonreplicating : (
open CWE CWE.HiddenFunctionality in TrojanHorse hiddenUpload.model () ∧ ¬ ReplicatingMaliciousCode hiddenUpload.model ()
) :=
CWE.HiddenFunctionality.nonreplicating_not_replicating

theorem case_509_to_507 : (
open CWE CWE.HiddenFunctionality in ∀ {P B : Type} {m : Model P B} {p : P}, ReplicatingMaliciousCode m p → TrojanHorse m p
) :=
CWE.HiddenFunctionality.replicating_to_507

theorem case_510_secret_maintenance : (
open CWE CWE.HiddenFunctionality in Trapdoor secretMaintenance.model ()
) :=
by decide

theorem case_510_documented_maintenance : (
open CWE CWE.HiddenFunctionality in ¬ Trapdoor ({ secretMaintenance with documented := ["read","maintenance"] } : Catalog).model ()
) :=
by decide

theorem case_510_without_assessment : (
open CWE CWE.HiddenFunctionality in Trapdoor secretMaintenance.model () ∧ ¬ secretMaintenance.embeddedMalicious
) :=
CWE.HiddenFunctionality.trapdoor_without_assessment

theorem case_510_to_506 : (
open CWE CWE.HiddenFunctionality in ∀ {P B : Type} {m : Model P B} {p : P} {appears : B → Prop}, Trapdoor m p → (∀ b, m.specialInput b → m.bypassesEnforcement b → appears b) → ∃ b, EmbeddedMaliciousCode (m.codeReview p appears) b
) :=
CWE.HiddenFunctionality.trapdoor_to_506

theorem case_512_contact_sync : (
open CWE CWE.HiddenFunctionality in Spyware contactSync.model ()
) :=
by decide

theorem case_512_approved_sync : (
open CWE CWE.HiddenFunctionality in ¬ Spyware ({ contactSync with approved := ["sync"] } : Catalog).model ()
) :=
by decide

theorem case_512_without_assessment : (
open CWE CWE.HiddenFunctionality in Spyware contactSync.model () ∧ ¬ contactSync.embeddedMalicious
) :=
CWE.HiddenFunctionality.spyware_without_assessment

theorem case_512_to_506 : (
open CWE CWE.HiddenFunctionality in ∀ {P B : Type} {m : Model P B} {p : P} {appears : B → Prop}, Spyware m p → (∀ b, m.collectsPersonal b → ¬ m.approved b → appears b) → ∃ b, EmbeddedMaliciousCode (m.codeReview p appears) b
) :=
CWE.HiddenFunctionality.spyware_to_506

end VulnologyTests.Proofs.HiddenFunctionality
