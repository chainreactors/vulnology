import Vulnology.CWE.CWE115InputMisinterpretation
import Vulnology.CWE.ParserDifferentialRuntime

namespace CWE.ParserInputInterpretation

open ParserDifferentialInput ParserDifferentialRuntime

/-- The host supplies an independent specification for this exact component,
parser revision and format. The parser identity may name a nonconforming
implementation; it does not establish agreement with `algorithm`. The approved
field selects security relevance, independently of the observed output. -/
structure Specification where
  component : Key
  parser : ParserKey
  format : Nat
  algorithm : Algorithm
  field : Nat
  deriving DecidableEq

def Bound (specification : Specification) (receipt : Receipt) : Prop :=
  specification.component = receipt.component ∧ specification.parser = receipt.parser ∧
    specification.format = receipt.format

instance (specification receipt) : Decidable (Bound specification receipt) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Ordinary ordering and unrelated fields may differ from the reference
parser. The independently approved security projection must agree. The receipt
is an actual interpretation only when its source binding has been established;
the model itself neither authenticates nor repairs a claimed parse receipt. -/
def model (receipt : Receipt) (specification : Specification) :
    InputInterpretation Unit Key (List Cell) Parsed where
  inScope _ := Bound specification receipt
  interprets _ product input meaning :=
    product = receipt.component ∧ input = receipt.input ∧ meaning = receipt.parsed
  intended _ product input meaning := product = specification.component ∧
    project specification.field meaning = project specification.field (parse specification.algorithm input)
  securityDifference _ _ _ actual expected :=
    project specification.field actual ≠ project specification.field expected

def Mismatch (receipt : Receipt) (specification : Specification) : Prop :=
  Bound specification receipt ∧ project specification.field receipt.parsed ≠
    project specification.field (parse specification.algorithm receipt.input)

instance (receipt specification) : Decidable (Mismatch receipt specification) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem misinterpretation_iff (receipt specification) :
    MisinterpretationOfInput (model receipt specification) () ↔ Mismatch receipt specification := by
  constructor
  · rintro ⟨bound, _, _, _, expected, ⟨rfl, rfl, rfl⟩, _, unintended, _⟩
    exact ⟨bound, fun same => unintended ⟨bound.1.symm, same⟩⟩
  · rintro ⟨bound, different⟩
    exact ⟨bound, receipt.component, receipt.input, receipt.parsed,
      parse specification.algorithm receipt.input, ⟨rfl, rfl, rfl⟩,
      ⟨bound.1.symm, rfl⟩, fun intended => different intended.2, different⟩

theorem matching_interpretation_excludes_115 (receipt specification)
    (agreement : project specification.field receipt.parsed =
      project specification.field (parse specification.algorithm receipt.input)) :
    ¬ MisinterpretationOfInput (model receipt specification) () := by
  rw [misinterpretation_iff]
  exact fun mismatch => mismatch.2 agreement

/-- No witness can be attributed to a different snapshot, component,
incarnation, parser revision or format. This is not a safety conclusion. -/
theorem unbound_specification_excludes_attribution (receipt specification)
    (unbound : ¬ Bound specification receipt) :
    ¬ MisinterpretationOfInput (model receipt specification) () := by
  rw [misinterpretation_iff]
  exact fun mismatch => unbound mismatch.1

theorem approved_algorithm_excludes_115 (component parser format input algorithm field) :
    ¬ MisinterpretationOfInput
      (model ⟨component, parser, format, input, parse algorithm input⟩
        ⟨component, parser, format, algorithm, field⟩) () :=
  matching_interpretation_excludes_115 _ _ rfl

end CWE.ParserInputInterpretation
