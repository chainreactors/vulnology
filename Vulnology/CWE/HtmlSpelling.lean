import Vulnology.CWE.HtmlPageBoundary

namespace CWE.HTMLSpelling

inductive Mechanism where | doubled | internalInvalid | alternate
  deriving DecidableEq

inductive Identifier where | tag | scheme | otherIdentifier
  deriving DecidableEq

/-- Units are the input reader's characters or bytes. Evidence is local to
the significant token rather than a substring found elsewhere in the page. -/
inductive Detail where
  | pair (before : List Nat) (unit : Nat) (after : List Nat)
  | internal (identifier : Identifier) (before fragment after : List Nat) (invalidForIdentifier : Bool)
  | alternative (conventional : List Nat) (ordinaryReading actualReading : Option Nat)
  | ordinary
  deriving DecidableEq

structure Token where
  raw : List Nat
  detail : Detail

def Token.matches (t : Token) (kind : Mechanism) : Bool := match kind,t.detail with
  | .doubled,.pair before unit after => t.raw == before ++ [unit,unit] ++ after
  | .internalInvalid,.internal _ before middle after invalid =>
      invalid && !before.isEmpty && !middle.isEmpty && !after.isEmpty && t.raw == before ++ middle ++ after
  | .alternate,.alternative primary (some ordinary) (some actual) =>
      !primary.isEmpty && !t.raw.isEmpty && primary != t.raw && ordinary == actual
  | _,_ => false

structure Rendering (I W M U Occ : Type) where
  page : WebPageGeneration I W M U
  /-- The particular spelling at this site supplies script capability for this
  interpretation. A coincidental doubled letter in inert prose cannot bind it. -/
  controlsThrough : I → W → U → M → Occ → Prop
  token : Occ → Token

def Rendering.scope {I W M U O : Type} (g : Rendering I W M U O) (kind : Mechanism)
    (i : I) (w : W) (r : U) (m : M) : Prop :=
  ∃ site, g.controlsThrough i w r m site ∧ (g.token site).matches kind = true

abbrev Failure {I W M U O : Type} (g : Rendering I W M U O) (b : Mechanism) (i : I) :=
  ImproperNeutralizationDuringWebPageGeneration (g.page.restrictControl (g.scope b)) i

theorem to_79 {I W M U O : Type} {g : Rendering I W M U O} {kind i} (h : Failure g kind i) :
    ImproperNeutralizationDuringWebPageGeneration g.page i := WebPageGeneration.unrestrictedControl h

end CWE.HTMLSpelling

namespace CWE
variable {I W M U O : Type}

abbrev ImproperDoubledCharacterScriptNeutralization (g : HTMLSpelling.Rendering I W M U O) (i : I) :=
  HTMLSpelling.Failure g .doubled i
abbrev ImproperWebIdentifierCharacterNeutralization (g : HTMLSpelling.Rendering I W M U O) (i : I) :=
  HTMLSpelling.Failure g .internalInvalid i
abbrev ImproperAlternateScriptSyntaxNeutralization (g : HTMLSpelling.Rendering I W M U O) (i : I) :=
  HTMLSpelling.Failure g .alternate i

end CWE
