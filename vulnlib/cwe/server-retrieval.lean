namespace CWE.ServerRetrieval

/-- The occurrence fixes the web role, upstream policy and route configuration.
The admitted destinations are those reachable under that same upstream contract. -/
structure Model (O S N D C : Type) where
  server : O → Prop
  received : O → S → N → Prop
  resolved : O → N → D → Prop
  retrieved : O → N → D → C → Prop
  admitted : O → S → D → Prop
  expected : O → D → Prop

def Model.fetched (m : Model O S N D C) (o : O) (n : N) (d : D) : Prop :=
  m.resolved o n d ∧ ∃ contents, m.retrieved o n d contents

def Model.ensures (m : Model O S N D C) (o : O) (s : S) (d : D) : Prop :=
  m.expected o d ∧ ∀ candidate, m.admitted o s candidate → m.expected o candidate

end CWE.ServerRetrieval

namespace CWE

def ServerSideRequestForgery (m : ServerRetrieval.Model O S N D C) (o : O) : Prop :=
  m.server o ∧ ∃ s n d, m.received o s n ∧ m.fetched o n d ∧ ¬ m.ensures o s d

namespace ServerRetrieval

theorem confined {m : Model O S N D C} {o}
    (actual : ∀ n d, m.fetched o n d → m.expected o d)
    (domain : ∀ s d, m.admitted o s d → m.expected o d) : ¬ ServerSideRequestForgery m o := by
  rintro ⟨_, s, n, d, _, fetched, insufficient⟩
  exact insufficient ⟨actual n d fetched, domain s⟩

theorem client {m : Model O S N D C} {o} (role : ¬ m.server o) : ¬ ServerSideRequestForgery m o :=
  fun bad => role bad.1

end ServerRetrieval
end CWE
