import Vulnology.CWE.ValidationSite

/-! Required input checks and the properties they actually inspect. Parsing,
resource resolution, type inference and reference requirements are supplied by
the host, and must describe this same input and validation occurrence. -/
namespace CWE

universe u v w

/-- A projection fixes which actual field is checked; `valid` supplies its
required properties, rather than relying on a quantity/consistency label. -/
structure ProjectedValidation (Input : Type u) (Value : Type v) where
  site : ValidationSite Input
  extract : Input → Value
  valid : Value → Prop

abbrev ProjectedValidation.validation (p : ProjectedValidation Input Value) :
    InputValidation Input where
  site := p.site
  property := fun input => p.valid (p.extract input)

structure IndexValidation (Input : Type u) (Resource : Type v) where
  site : ValidationSite Input
  target : Input → Resource
  position : Input → Int
  admissible : Resource → Int → Prop

abbrev IndexValidation.validation (p : IndexValidation Input Resource) :
    InputValidation Input where
  site := p.site
  property := fun input => p.admissible (p.target input) (p.position input)

structure SyntaxValidation (Input : Type u) (Syntax : Type v) where
  site : ValidationSite Input
  parse : Input → Option Syntax

abbrev SyntaxValidation.validation (p : SyntaxValidation Input Syntax) :
    InputValidation Input where
  site := p.site
  property := fun input => ∃ tree, p.parse input = some tree

structure TypeValidation (Input : Type u) (Tag : Type v) where
  site : ValidationSite Input
  infer : Input → Option Tag
  expected : Input → Tag → Prop

abbrev TypeValidation.validation (p : TypeValidation Input Tag) :
    InputValidation Input where
  site := p.site
  property := fun input => ∃ tag, p.infer input = some tag ∧ p.expected input tag

/-- Resolutions can be non-unique. All possible aliases must avoid unsafe
targets; comparing only the original spelling does not establish this. -/
structure EquivalenceValidation (Input : Type u) (Resource : Type v) where
  site : ValidationSite Input
  resolves : Input → Resource → Prop
  forbidden : Resource → Prop

abbrev EquivalenceValidation.validation (p : EquivalenceValidation Input Resource) :
    InputValidation Input where
  site := p.site
  property := fun input => ∀ resource, p.resolves input resource → ¬ p.forbidden resource

end CWE
