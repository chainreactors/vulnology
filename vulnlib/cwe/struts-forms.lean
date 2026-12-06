namespace CWE.Struts

/-- One declaration in an effective module and locale. The site distinguishes two
forms with identical names, even when every field and rule is also identical. -/
structure Form (Site Key Field : Type) where
  site : Site
  name : Key
  fields : List Field
  checks : List Field
  deriving DecidableEq

/-- A particular ActionForm in its mapping context. Candidates are the forms
available for lookup after the deployment's resource and precedence rules. -/
structure Binding (Site Key Field : Type) where
  key : Key
  properties : List Field
  candidates : List (Form Site Key Field)

def Binding.matches {S K F : Type} (b : Binding S K F) (v : Form S K F) : Prop := v ∈ b.candidates ∧ v.name = b.key

end CWE.Struts
