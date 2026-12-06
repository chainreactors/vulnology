import Vulnology.CWE.SpecialElementModel
import Vulnology.CWE.CWE116OutputEncoding
import Vulnology.CWE.CWE78OsCommandInjection

/-! CWE-943, Class. Intended logic of a data-store query is changed by
unneutralized special elements. The query language need not be SQL. -/
namespace CWE

abbrev QueryInjection (q : QueryFlow Input Wire Meaning) (input : Input) : Prop :=
  InjectionInContext q.elements (fun input wire outcome => q.accessesDataStore input wire ∧
    q.interpretQuery (q.language input) wire outcome) input

end CWE
