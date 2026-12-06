namespace GalleryForm

inductive Color where | blue | green
  deriving DecidableEq, Repr

structure Choice where
  user : Nat
  session : Nat
  sequence : Nat
  color : Color
  deriving DecidableEq, Repr

structure Form where
  method : String
  path : String
  origins : List String
  choice : Choice

structure Session where
  user : Nat
  number : Nat
  allowed : List Color

inductive Failure where
  | route | origin (reason : BrowserOrigin.Failure) | noSession | differentPrincipal
  | notPermitted | noConfirmation | differentAction
  deriving DecidableEq, Repr

def approvedOrigin (origin : String) : Bool := origin == "https://forms.example"

def principal (q : Form) : Option Session → Except Failure Unit
  | none => .error .noSession
  | some session =>
    if q.choice.user ≠ session.user ∨ q.choice.session ≠ session.number then .error .differentPrincipal
    else if q.choice.color ∈ session.allowed then .ok () else .error .notPermitted

def admission (q : Form) (state : Option Session) : Except Failure Unit :=
  if q.method = "POST" ∧ q.path = "/color" then
    match BrowserOrigin.check approvedOrigin q.origins with
    | .error why => .error (.origin why)
    | .ok _ => principal q state
  else .error .route

/-- The confirmed action comes from the server's prior trusted interaction,
not from fields in the submitted form. All four coordinates must agree. -/
def confirmation (q : Form) : Option Choice → Except Failure Choice
  | none => .error .noConfirmation
  | some confirmed => if confirmed = q.choice then .ok q.choice else .error .differentAction

def submit (q : Form) (state : Option Session) (confirmed : Option Choice) : Except Failure Choice := do
  admission q state
  confirmation q confirmed

def normal : Form := ⟨"POST", "/color", ["https://forms.example"], ⟨3, 17, 2, .blue⟩⟩
def current : Session := ⟨3, 17, [.blue, .green]⟩

end GalleryForm
