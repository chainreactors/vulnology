import Vulnology.Mod.ReferenceResolution
import Vulnology.CWE.InputValidationProperties

namespace CWE

/-- One upstream occurrence, its name construction, and its identifier use are
different stages. A validation site denotes the effective admission decision
for its own stage and a separately approved criterion, when required. The resolver
may admit several feasible targets for the same name in this occurrence. -/
structure ResourceNaming (Occurrence Input Name Resource : Type) where
  reference : ReferenceResolution Occurrence Name Resource
  received : Occurrence → Input → Prop
  constructs : Occurrence → Input → Name → Prop
  retained : Occurrence → Name → Prop
  identifier : Occurrence → Input → Name → Prop
  nameRestriction : InputValidation (Occurrence × Name)
  inputRestriction : InputValidation (Occurrence × Input)

/-- The required check can be absent or incorrect. A correct denial also
fails as a restriction when the value still passes that same boundary. -/
def ResourceNaming.failedRestriction (v : InputValidation X) (x : X) (passed : Prop) : Prop :=
  ImproperInputValidation v x ∨ (v.Applies x ∧ v.site.check x = some false ∧ passed ∧ ¬ v.property x)

def ResourceNaming.nameFailure (m : ResourceNaming O I N R) (o : O) (i : I) (n : N) : Prop :=
  m.reference.inScope o ∧ m.received o i ∧ m.constructs o i n ∧
    failedRestriction m.nameRestriction (o,n) (m.retained o n)

def ImproperRestrictionOfResourceNames (m : ResourceNaming O I N R) (o : O) : Prop :=
  ∃ i n, m.nameFailure o i n

def ResourceNaming.identifierFailure (m : ResourceNaming O I N R) (o : O) (i : I) (n : N) : Prop :=
  m.reference.inScope o ∧ m.received o i ∧ m.identifier o i n ∧
    failedRestriction m.inputRestriction (o,i) (m.reference.supplied o n) ∧ m.reference.supplied o n ∧
    (∃ actual, m.reference.uses o n actual) ∧ ∃ possible, m.reference.resolves o n possible ∧ ¬ m.reference.intended o possible

def ImproperControlOfResourceIdentifiers (m : ResourceNaming O I N R) (o : O) : Prop :=
  ∃ i n, m.identifierFailure o i n

/-- The same constructed name reaches a real use as an identifier under a
deficient input restriction. Its feasible outside target may differ from the
observed target. A returned filename alone supplies neither premise. -/
theorem ResourceNaming.constructed_to_identifier {m : ResourceNaming O I N R} {o i n}
    (built : m.nameFailure o i n) (operand : m.identifier o i n)
    (input : failedRestriction m.inputRestriction (o,i) (m.reference.supplied o n)) (supplied : m.reference.supplied o n)
    (used : ∃ r, m.reference.uses o n r)
    (outside : ∃ r, m.reference.resolves o n r ∧ ¬ m.reference.intended o r) :
    ImproperRestrictionOfResourceNames m o ∧ ImproperControlOfResourceIdentifiers m o :=
  ⟨⟨i,n,built⟩, ⟨i,n,built.1,built.2.1,operand,input,supplied,used,outside⟩⟩

theorem ResourceNaming.unused {m : ResourceNaming O I N R} {o}
    (absent : ∀ n r, ¬ m.reference.uses o n r) : ¬ ImproperControlOfResourceIdentifiers m o := by
  rintro ⟨i,n,_,_,_,_,_,⟨r,used⟩,_⟩
  exact absent n r used

end CWE
