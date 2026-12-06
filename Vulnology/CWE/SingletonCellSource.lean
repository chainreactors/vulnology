import Vulnology.CWE.SingletonPublication
import Vulnology.CWE.PublishedCellSource

namespace CWE.PublishedCell

abbrev Layout.singleton (_ : Layout) :=
  UnsynchronizedSingletonCreation (SingletonCreation.publication (Nat × String) False)

def singletonRule : SourceInspection.Rule Report Review Error Layout where
  inspect := inspect
  meaning := Layout.singleton
  decideMeaning _ := .isFalse (SingletonCreation.publication_safe _ _).1

end CWE.PublishedCell
