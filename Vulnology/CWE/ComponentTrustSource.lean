import Vulnology.CWE.ComponentTrustReview
import Vulnology.CWE.ComponentReviewSource

namespace CWE.ComponentTrust

instance : ComponentReview.Assessment Review Error where
  check := Review.check
  test := Review.test
  meaning := Review.meaning
  correct := Review.correct

end CWE.ComponentTrust
