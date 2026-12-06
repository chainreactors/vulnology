import Vulnology.CWE.AuthenticationModel

/-! Authentication selected by actor/resource names. The relational resolver
binds distinct usable spellings to the SAME actual entity under one context;
it need not be injective, total, a filesystem or a string normalizer. The
authentication reference is for that entity, not untrusted spelling alone. -/
namespace CWE

structure AuthenticationNames (Context : Type u) (Name : Type v) (Target : Type w)
    (Identity : Type x) (Evidence : Type y) where
  authentication : Authentication (Context × Name) Identity Evidence
  resolves : Context → Name → Target → Prop
  available : Context → Name → Prop
  nameBased : Context → Prop

end CWE
