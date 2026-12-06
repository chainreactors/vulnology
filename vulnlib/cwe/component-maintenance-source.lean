namespace CWE.ComponentMaintenance

instance : ComponentReview.Assessment Review Error where
  check := Review.check
  test := Review.test
  meaning := Review.meaning
  correct := Review.correct

end CWE.ComponentMaintenance
