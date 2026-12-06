import Vulnology.CWE.InformationExposure

namespace CWE

/-- Observe a class declaration and its information content. An explicit
serialization refusal is distinct from the class lacking protocol eligibility. -/
structure ClassInformation (Event Class Info : Type) where
  content : InformationContent Event Class Info
  cloneable : Class → Prop
  serializable : Class → Prop
  explicitlyDeniesSerialization : Class → Option Bool

namespace ClassInformation

inductive Transfer where | cloning | serialization deriving DecidableEq

variable {E C I : Type}

def admits (m : ClassInformation E C I) (k : Transfer) (c : C) : Prop :=
  match k with
  | .cloning => m.cloneable c
  | .serialization => m.serializable c ∧ m.explicitlyDeniesSerialization c = some false

def containsSensitive (m : ClassInformation E C I) (e : E) (c : C) : Prop :=
  ∃ i, m.content.SensitiveAt e c i

def condition (m : ClassInformation E C I) (k : Transfer) (e : E) (c : C) : Prop :=
  m.admits k c ∧ m.containsSensitive e c

end ClassInformation

variable {E C I : Type}

def CloneableClassContainingSensitiveInformation (m : ClassInformation E C I) (e : E) (c : C) :=
  m.condition .cloning e c

def SerializableClassContainingSensitiveData (m : ClassInformation E C I) (e : E) (c : C) :=
  m.condition .serialization e c

theorem ClassInformation.public_contents {m : ClassInformation E C I} {e c}
    (publicOnly : ∀ i, m.content.contains c i → ¬ m.content.sensitive i) (k) : ¬ m.condition k e c := by
  rintro ⟨_,i,_,_,member,sensitive⟩
  exact publicOnly i member sensitive

theorem ClassInformation.refusal {m : ClassInformation E C I} {e c}
    (denied : m.explicitlyDeniesSerialization c = some true) : ¬ SerializableClassContainingSensitiveData m e c := by
  rintro ⟨⟨_,allowed⟩,_⟩
  rw [denied] at allowed
  cases allowed

end CWE
