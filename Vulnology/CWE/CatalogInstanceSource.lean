import Vulnology.Theories.Material
import Vulnology.CWE.LocalStaticCreation
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule

namespace CWE.CatalogInstance

structure Report where
  format : String
  sourceRevision : String
  entry : String
  options : List String
  compiler : String
  driver : String
  callers : Nat
  sameInstance : List Bool
  builds : List Nat
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  compiler : String
  driver : String
  lifetime : Option String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | wrongSource | wrongReport | wrongScope | differentClass | unknownLifetime
  | wrongCompiler | wrongDriver | wrongOptions | missingCallers | differentIdentity | differentBuilds
  deriving DecidableEq

def classBody : String := r#"class Catalog final {
    inline static unsigned builds = 0;
    Catalog() { ++builds; }
    ~Catalog() {}

public:
    Catalog(const Catalog&) = delete;
    Catalog& operator=(const Catalog&) = delete;

    static Catalog& instance() {
        static Catalog value;
        return value;
    }

    static unsigned constructions() { return builds; }
};
"#

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Unit := do
  if r.format != "witness-cpp-catalog-instance/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.sourceRevision != sr || a.scope.revision != sr then throw .wrongSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .wrongReport
  if r.entry != "Catalog::instance" || a.scope.callable != r.entry || a.scope.language != "cpp" then throw .wrongScope
  if source != classBody then throw .differentClass
  if a.lifetime != some "one linked class definition in one program execution" then throw .unknownLifetime
  if !SourceDigest.isSha256 r.compiler || r.compiler != a.compiler then throw .wrongCompiler
  if !SourceDigest.isSha256 r.driver || r.driver != a.driver then throw .wrongDriver
  if r.options != ["-std=c++17", "-fthreadsafe-statics", "-pthread"] then throw .wrongOptions
  if r.callers != 2 then throw .missingCallers
  if r.sameInstance != [true, true] then throw .differentIdentity
  if r.builds != [0, 1, 1] then throw .differentBuilds

def rule : SourceInspection.Rule Report Review Error Unit where
  inspect := inspect
  meaning _ := ImproperSingletonClassCreation LocalStaticCreation.creation LocalStaticCreation.initial
  decideMeaning _ := .isFalse LocalStaticCreation.safe

end CWE.CatalogInstance
