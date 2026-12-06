import VulnologyTests.Assert
import VulnologyExamples.PublishedSpecificationExamples

namespace VulnologyTests.Rejections.PublishedSpecificationExamples

-- 684-reject-published-deviation-as-safe
expect_proof_error
example : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in assess ExpectedBehaviorExamples.report ExpectedBehaviorExamples.input (some (receipt "yes")) = .ok false
) :=
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in by set_option maxRecDepth 4096 in rfl

-- 684-reject-unpublished-deviation-as-witness
expect_proof_error
example : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in assess ExpectedBehaviorExamples.report ExpectedBehaviorExamples.input (some (receipt "no")) = .ok true
) :=
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in by set_option maxRecDepth 4096 in rfl

-- 684-reject-absent-publication-as-safe
expect_proof_error
example : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in assess ExpectedBehaviorExamples.report ExpectedBehaviorExamples.input none = .ok false
) :=
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in by set_option maxRecDepth 4096 in rfl

-- 684-reject-unknown-publication-as-safe
expect_proof_error
example : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in assess ExpectedBehaviorExamples.report ExpectedBehaviorExamples.input (some (receipt "unknown")) = .ok false
) :=
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in by set_option maxRecDepth 4096 in rfl

-- 684-reject-other-specification-as-safe
expect_proof_error
example : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in assess ExpectedBehaviorExamples.report ExpectedBehaviorExamples.input (some ⟨ExpectedBehaviorExamples.specification "blue", assertion "yes"⟩) = .ok false
) :=
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in by set_option maxRecDepth 4096 in rfl

end VulnologyTests.Rejections.PublishedSpecificationExamples
