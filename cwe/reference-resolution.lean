/-! Names, their context-dependent resolutions and actual resource uses are
separate. A request fixes version, namespace, time and all resolution context;
the host must not mix targets from different resolution occurrences. -/
namespace CWE

universe u v w

structure ReferenceResolution (Request : Type u) (Name : Type v) (Resource : Type w) where
  inScope : Request → Prop
  supplied : Request → Name → Prop
  resolves : Request → Name → Resource → Prop
  intended : Request → Resource → Prop
  uses : Request → Name → Resource → Prop

end CWE
