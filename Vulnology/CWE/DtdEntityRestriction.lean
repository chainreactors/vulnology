namespace CWE

/-- Each site fixes the XML consumer and its DTD policy. A plan can be a
declaration set, reference tree or a finite prefix even when processing
never terminates. The host fixes which nested definitions/references are
charged and the applicable bound for that same plan. -/
structure DtdAdmission (Site Plan : Type) where
  usesXML : Site → Prop
  permitsDTD : Site → Prop
  admits : Site → Plan → Prop
  nestedCount : Plan → Nat → Prop
  within : Site → Plan → Nat → Prop

def DtdAdmission.uncontrolled (m : DtdAdmission S P) (s : S) (p : P) (n : Nat) : Prop :=
  m.admits s p ∧ m.nestedCount p n ∧ 0 < n ∧ ¬ m.within s p n

def ImproperRestrictionOfRecursiveEntityReferences (m : DtdAdmission S P) (s : S) : Prop :=
  m.usesXML s ∧ m.permitsDTD s ∧ ∃ p n, m.uncontrolled s p n

theorem DtdAdmission.controlled {m : DtdAdmission S P} {s : S}
    (bounded : ∀ p n, m.admits s p → m.nestedCount p n → 0 < n → m.within s p n) :
    ¬ ImproperRestrictionOfRecursiveEntityReferences m s := by
  rintro ⟨_, _, p,n,admitted,count,pos,bad⟩
  exact bad (bounded p n admitted count pos)

theorem DtdAdmission.no_recursive_definitions {m : DtdAdmission S P} {s : S}
    (zero : ∀ p n, m.admits s p → m.nestedCount p n → n = 0) :
    ¬ ImproperRestrictionOfRecursiveEntityReferences m s := by
  apply controlled
  intro p n admitted count pos
  exact False.elim ((Nat.ne_of_gt pos) (zero p n admitted count))

end CWE
