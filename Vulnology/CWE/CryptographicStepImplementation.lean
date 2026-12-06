import Vulnology.CWE.CryptographicSteps
import Vulnology.CWE.PrimitiveImplementation

namespace CWE.CryptographicSteps

def findings {S G P A I B : Type} [DecidableEq S] (m : CryptographicSteps S G)
    (subject : PrimitiveImplementation P A I) (standard : B) (obligations : List S) :
    List (PrimitiveImplementation.Finding P A I B) :=
  if ∃ s ∈ obligations, s ∉ m.implemented then [⟨subject,standard,.noncompliant⟩] else []

theorem to_primitive {S G P A I B : Type} [DecidableEq S] {m : CryptographicSteps S G}
    {u : PrimitiveImplementation.Use P A I B} {subject : PrimitiveImplementation P A I} {standard : B}
    (obligations : List S) (bad : MissingCryptographicStep m) (needed : u.need = some subject.primitive)
    (selected : u.selected = some subject) (applies : standard ∈ u.applicable)
    (mandated : ∀ s ∈ m.required, s ∈ obligations) :
    UseOfCryptographicPrimitiveWithRiskyImplementation u (m.findings subject standard obligations) := by
  obtain ⟨s, required, absent⟩ := bad.1
  have missing : ∃ s ∈ obligations, s ∉ m.implemented := ⟨s,mandated s required,absent⟩
  exact ⟨⟨subject,standard,.noncompliant⟩,by simp [findings, missing],needed,selected,applies⟩

theorem no_applicable_duty {S G P A I B : Type} [DecidableEq S] (m : CryptographicSteps S G)
    (subject : PrimitiveImplementation P A I) (standard : B) (u : PrimitiveImplementation.Use P A I B) :
    ¬ UseOfCryptographicPrimitiveWithRiskyImplementation u (m.findings subject standard []) := by
  simp [findings,UseOfCryptographicPrimitiveWithRiskyImplementation]

end CWE.CryptographicSteps
