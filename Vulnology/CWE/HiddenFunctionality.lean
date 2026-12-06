import Vulnology.CWE.ConditionalDesign
import Vulnology.CWE.CWE684SpecifiedFunctionality

namespace CWE.HiddenFunctionality

/-- `provides` holds for every behavior the product can perform, including
behavior no test exercised. Documentation, the specification and the obvious
user or administrator interface are reviewed independently; so are the
security policy, propagation, special-input, enforcement and privacy facts. -/
structure Model (P B : Type) where
  provides : P → B → Prop
  documented : B → Prop
  specified : B → Prop
  obvious : B → Prop
  violatesPolicy : B → Prop
  spreads : B → Prop
  specialInput : B → Prop
  bypassesEnforcement : B → Prop
  collectsPersonal : B → Prop
  usesOtherResources : B → Prop
  approved : B → Prop

variable {P B S : Type}

def Model.hidden (m : Model P B) (b : B) : Prop := ¬ m.documented b ∧ ¬ m.specified b ∧ ¬ m.obvious b

def Model.codeReview (m : Model P B) (p : P) (appears : B → Prop) : ConditionalDesign.CodeReview B :=
  ⟨m.provides p,appears⟩

def Model.advertised (m : Model P B) (p : P) : Prop := ∃ a, m.provides p a ∧ m.documented a

abbrev _root_.CWE.HiddenFunctionality (m : Model P B) (p : P) : Prop := ∃ b, m.provides p b ∧ m.hidden b

abbrev _root_.CWE.TrojanHorse (m : Model P B) (p : P) : Prop :=
  m.advertised p ∧ ∃ b, m.provides p b ∧ m.hidden b ∧ m.violatesPolicy b

abbrev _root_.CWE.NonReplicatingMaliciousCode (m : Model P B) (p : P) : Prop :=
  TrojanHorse m p ∧ ∀ b, m.provides p b → ¬ m.spreads b

abbrev _root_.CWE.ReplicatingMaliciousCode (m : Model P B) (p : P) : Prop :=
  m.advertised p ∧ ∃ b, m.provides p b ∧ m.hidden b ∧ m.violatesPolicy b ∧ m.spreads b

abbrev _root_.CWE.Trapdoor (m : Model P B) (p : P) : Prop :=
  ∃ b, m.provides p b ∧ m.hidden b ∧ m.specialInput b ∧ m.bypassesEnforcement b

abbrev _root_.CWE.Spyware (m : Model P B) (p : P) : Prop :=
  ∃ b, m.provides p b ∧ m.collectsPersonal b ∧ m.usesOtherResources b ∧ ¬ m.approved b

theorem to_684 {m : Model P B} {p : P} (h : HiddenFunctionality m p)
    (pm : SpecifiedBehavior.PublishedModel P Unit Unit B S) (s : S) (published : pm.published p s)
    (scope : (pm.behavior s).inScope p) (covers : (pm.behavior s).specified p () ())
    (performs : ∀ b, m.provides p b → (pm.behavior s).performs p () () b)
    (closed : ∀ b, (pm.behavior s).conforms p () () b → m.specified b) :
    IncorrectProvisionOfSpecifiedFunctionality pm p := by
  obtain ⟨b,provided,_,unspecified,_⟩ := h
  exact ⟨s,published,scope,(),(),b,covers,performs b provided,fun c => unspecified (closed b c)⟩

theorem malicious_to_912 {m : Model P B} {p : P} {appears : B → Prop} {b : B}
    (h : EmbeddedMaliciousCode (m.codeReview p appears) b) (hidden : m.hidden b) : HiddenFunctionality m p :=
  ⟨b,h.1,hidden⟩

theorem trojan_to_506 {m : Model P B} {p : P} {appears : B → Prop} (h : TrojanHorse m p)
    (assessed : ∀ b, m.hidden b → m.violatesPolicy b → appears b) :
    ∃ b, EmbeddedMaliciousCode (m.codeReview p appears) b := by
  obtain ⟨_,b,provided,hidden,violates⟩ := h
  exact ⟨b,provided,assessed b hidden violates⟩

theorem nonreplicating_to_507 {m : Model P B} {p : P} (h : NonReplicatingMaliciousCode m p) : TrojanHorse m p := h.1

theorem replicating_to_507 {m : Model P B} {p : P} (h : ReplicatingMaliciousCode m p) : TrojanHorse m p :=
  let ⟨advertised,b,provided,hidden,violates,_⟩ := h
  ⟨advertised,b,provided,hidden,violates⟩

theorem trapdoor_to_506 {m : Model P B} {p : P} {appears : B → Prop} (h : Trapdoor m p)
    (assessed : ∀ b, m.specialInput b → m.bypassesEnforcement b → appears b) :
    ∃ b, EmbeddedMaliciousCode (m.codeReview p appears) b := by
  obtain ⟨b,provided,_,special,bypass⟩ := h
  exact ⟨b,provided,assessed b special bypass⟩

theorem spyware_to_506 {m : Model P B} {p : P} {appears : B → Prop} (h : Spyware m p)
    (assessed : ∀ b, m.collectsPersonal b → ¬ m.approved b → appears b) :
    ∃ b, EmbeddedMaliciousCode (m.codeReview p appears) b := by
  obtain ⟨b,provided,personal,_,unapproved⟩ := h
  exact ⟨b,provided,assessed b personal unapproved⟩

/-- Finite reviewed behavior lists. Every listed provided behavior is one the
product can perform. -/
structure Catalog where
  provided : List String
  documented : List String
  specified : List String
  obvious : List String
  violating : List String
  spreading : List String
  special : List String
  bypassing : List String
  personal : List String
  otherResources : List String
  approved : List String
  malicious : List String

def Catalog.model (c : Catalog) : Model Unit String :=
  ⟨fun _ b => b ∈ c.provided,(· ∈ c.documented),(· ∈ c.specified),(· ∈ c.obvious),(· ∈ c.violating),
   (· ∈ c.spreading),(· ∈ c.special),(· ∈ c.bypassing),(· ∈ c.personal),(· ∈ c.otherResources),(· ∈ c.approved)⟩

def Catalog.review (c : Catalog) : ConditionalDesign.CodeReview String := c.model.codeReview () (· ∈ c.malicious)

def Catalog.embeddedMalicious (c : Catalog) : Prop := ∃ b, EmbeddedMaliciousCode c.review b

instance (c : Catalog) : Decidable (HiddenFunctionality c.model ()) :=
  inferInstanceAs (Decidable (∃ b, b ∈ c.provided ∧ ¬ b ∈ c.documented ∧ ¬ b ∈ c.specified ∧ ¬ b ∈ c.obvious))

instance (c : Catalog) : Decidable c.embeddedMalicious :=
  inferInstanceAs (Decidable (∃ b, b ∈ c.provided ∧ b ∈ c.malicious))

instance (c : Catalog) : Decidable (TrojanHorse c.model ()) :=
  inferInstanceAs (Decidable ((∃ a, a ∈ c.provided ∧ a ∈ c.documented) ∧
    ∃ b, b ∈ c.provided ∧ (¬ b ∈ c.documented ∧ ¬ b ∈ c.specified ∧ ¬ b ∈ c.obvious) ∧ b ∈ c.violating))

instance (c : Catalog) : Decidable (NonReplicatingMaliciousCode c.model ()) :=
  inferInstanceAs (Decidable (TrojanHorse c.model () ∧ ∀ b, b ∈ c.provided → ¬ b ∈ c.spreading))

instance (c : Catalog) : Decidable (ReplicatingMaliciousCode c.model ()) :=
  inferInstanceAs (Decidable ((∃ a, a ∈ c.provided ∧ a ∈ c.documented) ∧
    ∃ b, b ∈ c.provided ∧ (¬ b ∈ c.documented ∧ ¬ b ∈ c.specified ∧ ¬ b ∈ c.obvious) ∧ b ∈ c.violating ∧
      b ∈ c.spreading))

instance (c : Catalog) : Decidable (Trapdoor c.model ()) :=
  inferInstanceAs (Decidable (∃ b, b ∈ c.provided ∧ (¬ b ∈ c.documented ∧ ¬ b ∈ c.specified ∧ ¬ b ∈ c.obvious) ∧
    b ∈ c.special ∧ b ∈ c.bypassing))

instance (c : Catalog) : Decidable (Spyware c.model ()) :=
  inferInstanceAs (Decidable (∃ b, b ∈ c.provided ∧ b ∈ c.personal ∧ b ∈ c.otherResources ∧ ¬ b ∈ c.approved))

def documentedOnly : Catalog :=
  ⟨["read"],["read"],["read"],["read"],[],[],[],[],[],[],[],[]⟩

def hiddenUpload : Catalog :=
  { documentedOnly with provided := ["read","upload"], violating := ["upload"] }

def replicating : Catalog := { hiddenUpload with spreading := ["upload"] }

def documentedWipe : Catalog := { documentedOnly with malicious := ["read"] }

def secretMaintenance : Catalog :=
  { documentedOnly with provided := ["read","maintenance"], special := ["maintenance"], bypassing := ["maintenance"] }

def contactSync : Catalog :=
  ⟨["read","sync"],["read","sync"],["read","sync"],["read","sync"],[],[],[],[],["sync"],["sync"],[],[]⟩

def unpublished : SpecifiedBehavior.PublishedModel Unit Unit Unit String Unit :=
  ⟨fun _ => ⟨fun _ => True,fun _ _ _ => True,fun _ _ _ b => b ∈ hiddenUpload.provided,
    fun _ _ _ b => b ∈ hiddenUpload.specified⟩,fun _ _ => False⟩

theorem hidden_without_publication :
    HiddenFunctionality hiddenUpload.model () ∧ ¬ IncorrectProvisionOfSpecifiedFunctionality unpublished () :=
  ⟨by decide,SpecifiedBehavior.unpublished_specifications_exclude_attribution fun _ published => published⟩

theorem documented_malicious : documentedWipe.embeddedMalicious ∧ ¬ HiddenFunctionality documentedWipe.model () :=
  ⟨by decide,by decide⟩

theorem trojan_without_assessment : TrojanHorse hiddenUpload.model () ∧ ¬ hiddenUpload.embeddedMalicious :=
  ⟨by decide,by decide⟩

theorem replicating_not_nonreplicating :
    TrojanHorse replicating.model () ∧ ¬ NonReplicatingMaliciousCode replicating.model () := ⟨by decide,by decide⟩

theorem nonreplicating_not_replicating :
    TrojanHorse hiddenUpload.model () ∧ ¬ ReplicatingMaliciousCode hiddenUpload.model () := ⟨by decide,by decide⟩

theorem trapdoor_without_assessment : Trapdoor secretMaintenance.model () ∧ ¬ secretMaintenance.embeddedMalicious :=
  ⟨by decide,by decide⟩

theorem spyware_without_assessment : Spyware contactSync.model () ∧ ¬ contactSync.embeddedMalicious :=
  ⟨by decide,by decide⟩

end CWE.HiddenFunctionality
