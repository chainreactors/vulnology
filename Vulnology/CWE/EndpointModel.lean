namespace CWE

inductive EndpointRole where
  | intermediary | monitor
  deriving DecidableEq

/-- Endpoint facts and the product's model are independent relations. An aspect
may be a feature, behavior or state. `uses` means an actual model use by this
product, not merely a model available in a library or configuration table. -/
structure EndpointModel (Context : Type u) (Product : Type v) (Endpoint : Type w)
    (Model : Type x) (Aspect : Type y) where
  inScope : Context → Prop
  between : Context → Product → EndpointRole → Endpoint → Endpoint → Prop
  uses : Context → Product → Endpoint → Model → Prop
  exhibits : Context → Endpoint → Aspect → Prop
  represents : Context → Product → Endpoint → Model → Aspect → Prop

variable {Context : Type u} {Product : Type v} {Endpoint : Type w}
  {Model : Type x} {Aspect : Type y}

/-- The missing aspect belongs to the same endpoint whose model is used by
the intermediary or monitor. Two distinct endpoints are required; no endpoint
correctness or current downstream action is assumed. -/
def EndpointModel.Omission (m : EndpointModel Context Product Endpoint Model Aspect)
    (context : Context) (product : Product) (endpoint : Endpoint) (model : Model) (aspect : Aspect) : Prop :=
  ∃ role left right, left ≠ right ∧ m.between context product role left right ∧
    (endpoint = left ∨ endpoint = right) ∧ m.uses context product endpoint model ∧
    m.exhibits context endpoint aspect ∧ ¬ m.represents context product endpoint model aspect

/-- Potential consequences are a separate enrichment. The causal relation
binds an action to the same omitted aspect; a merely unrelated bad action does
not satisfy it. This does not add a consequence requirement to CWE-437 itself. -/
structure EndpointModelActions (Context : Type u) (Product : Type v) (Endpoint : Type w)
    (Model : Type x) (Aspect : Type y) (Action : Type z)
    extends EndpointModel Context Product Endpoint Model Aspect where
  omissionMayCause : Context → Product → Endpoint → Model → Aspect → Action → Prop
  correct : Context → Product → Endpoint → Action → Prop

end CWE
