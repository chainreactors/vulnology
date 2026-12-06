import Vulnology.CWE.CryptographicMethod
import Vulnology.CWE.PrimitiveImplementation

namespace CWE.CryptographicMethod

variable {P A I S Proto : Type}

def ofImplementation (u : PrimitiveImplementation.Use P A I S) : Use A Proto S :=
  ⟨u.selected.map (fun i => .algorithm i.algorithm), u.applicable⟩

theorem implementation (u : PrimitiveImplementation.Use P A I S)
    (findings : List (PrimitiveImplementation.Finding P A I S)) (reviews : List (Review A Proto S))
    (assessed : ∀ f ∈ findings, u.need = some f.subject.primitive → u.selected = some f.subject →
      f.standard ∈ u.applicable → Adverse reviews (.algorithm f.subject.algorithm) f.standard)
    (bad : UseOfCryptographicPrimitiveWithRiskyImplementation u findings) :
    UseOfBrokenOrRiskyCryptographicAlgorithm (ofImplementation u) reviews := by
  obtain ⟨f, found, needed, used, applies⟩ := bad
  apply of_review (subject := .algorithm f.subject.algorithm) (basis := f.standard)
  · simp [ofImplementation, used]
  · exact applies
  · exact assessed f found needed used applies

theorem excluded_build_acceptable_method :
    ∃ (u : PrimitiveImplementation.Use Unit Unit Unit Unit) (fs : List (PrimitiveImplementation.Finding Unit Unit Unit Unit))
      (reviews : List (Review Unit Unit Unit)), UseOfCryptographicPrimitiveWithRiskyImplementation u fs ∧
      ¬ UseOfBrokenOrRiskyCryptographicAlgorithm (ofImplementation u) reviews := by
  let subject : PrimitiveImplementation Unit Unit Unit := ⟨(), (), ()⟩
  let f : PrimitiveImplementation.Finding Unit Unit Unit Unit := ⟨subject, (), .disallowed⟩
  exact ⟨⟨some (), some subject, [()]⟩, [f], [⟨.algorithm (), (), .acceptable⟩],
    ⟨f, by simp, rfl, rfl, by simp⟩, clear (.algorithm ()) ()⟩

end CWE.CryptographicMethod
