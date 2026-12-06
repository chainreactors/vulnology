import Vulnology.CWE.Deserialization

namespace VulnologyTests.Proofs.Deserialization

theorem case_502_insufficient : (
open CWE CWE.Deserialization in ∀ {B W O V : Type} (m : Model B W O V) (b : B) (origin : O), ¬ m.ensures b origin ↔ ∃ wire value, m.admissible b ⟨wire, origin⟩ ∧ m.decode b wire = some value ∧ ¬ m.valid b value
) :=
CWE.Deserialization.Model.insufficient_iff

theorem case_502_sound_gate : (
open CWE CWE.Deserialization in ∀ {B W O V : Type} (m : Model B W O V) (b : B) (origin : O) (check : W → V → Option Bool), (∀ w v, m.admissible b ⟨w, origin⟩ → m.decode b w = some v → check w v = some true) → (∀ w v, m.admissible b ⟨w, origin⟩ → Decision.Sound (m.valid b v) (check w v)) → m.ensures b origin
) :=
CWE.Deserialization.Model.ensured_by_gate

theorem case_502_decision : (
open CWE CWE.Deserialization in ∀ {B W O V : Type} (m : Model B W O V) (b : B) (i : DataOrigin.Item W O), m.admissible b i → ∀ enough : Bool, (enough = true ↔ m.ensures b i.origin) → (assess (some (m.trusted b i.origin)) (m.decode b i.field) enough = .ok true ↔ DeserializationOfUntrustedData m b i)
) :=
CWE.Deserialization.assess_iff

theorem case_502_valid_sample : (
open CWE CWE.Deserialization in DeserializationOfUntrustedData exampleModel () ⟨true, false⟩ ∧ exampleModel.valid () true
) :=
CWE.Deserialization.accepted_ordinary

theorem case_502_trusted : (
open CWE CWE.Deserialization in assess (some true) (some true) false = .ok false
) :=
rfl

theorem case_502_untrusted : (
open CWE CWE.Deserialization in assess (some false) (some true) false = .ok true
) :=
rfl

theorem case_502_guaranteed : (
open CWE CWE.Deserialization in assess (some false) (some true) true = .ok false
) :=
rfl

theorem case_502_refused : (
open CWE CWE.Deserialization in assess (some false) (none : Option Bool) false = .ok false
) :=
rfl

theorem case_502_unknown_origin : (
open CWE CWE.Deserialization in ∀ result : Option Bool, ∀ enough, assess none result enough = .error .unknownOrigin
) :=
fun _ _ => rfl

theorem case_502_to_913 : (
open CWE CWE.Deserialization in ∀ {B W O V R : Type} {m : Model B W O V} {b : B} {i : DataOrigin.Item W O} {access : CodeResourceAccess R} {managed : R → Prop} {resource : V → R}, DeserializationOfUntrustedData m b i → (∀ v, m.decode b i.field = some v → managed (resource v) ∧ access.unrestricted (resource v)) → ∃ v, m.decode b i.field = some v ∧ ImproperControlOfDynamicallyManagedCodeResources access managed (resource v)
) :=
CWE.Deserialization.to_913

theorem case_502_without_913 : (
open CWE CWE.Deserialization in DeserializationOfUntrustedData exampleModel () ⟨true, false⟩ ∧ ¬ ImproperControlOfDynamicallyManagedCodeResources confined (fun _ => True) ()
) :=
CWE.Deserialization.without_913

theorem case_502_without_915 : (
open CWE CWE.Deserialization in DeserializationOfUntrustedData exampleModel () ⟨true, false⟩ ∧ ¬ ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes confined fixedFields () ()
) :=
CWE.Deserialization.without_915

theorem case_502_915_without_decoding : (
open CWE CWE.Deserialization in ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes unapprovedWrite manualUpdate () () ∧ ¬ DeserializationOfUntrustedData {exampleModel with decode := fun _ _ => none} () ⟨true, false⟩
) :=
CWE.Deserialization.update_without_decode

end VulnologyTests.Proofs.Deserialization
