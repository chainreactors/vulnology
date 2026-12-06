namespace CWE

/-- The debug purpose, release configuration and activity describe the same site. -/
structure DebugSite (Location : Type) where
  location : Location
  debugging : Bool
  enabled : Bool
  active : Bool

/-- Inventory and observations belong to a single artifact edition. -/
structure DebugRelease (Location : Type) where
  released : Bool
  sites : List (DebugSite Location)

def DebugSite.live (site : DebugSite L) := site.debugging && (site.enabled || site.active)

def DebugRelease.locations (edition : DebugRelease L) : List L :=
  if edition.released then (edition.sites.filter DebugSite.live).map DebugSite.location else []

/-- CWE-489. An edition was released with at least one enabled or active debugging site. -/
abbrev ActiveDebugCode (edition : DebugRelease L) :=
  edition.locations.isEmpty = false

theorem DebugRelease.active_iff (edition : DebugRelease L) :
    ActiveDebugCode edition ↔ edition.released = true ∧ ∃ site ∈ edition.sites,
      site.debugging = true ∧ (site.enabled = true ∨ site.active = true) := by
  have activation (b c : Bool) : (b = false → c = true) ↔ b = true ∨ c = true := by cases b <;> simp
  cases edition with
  | mk released sites =>
    cases released
    · simp [ActiveDebugCode, DebugRelease.locations]
    · simp [ActiveDebugCode, DebugRelease.locations, DebugSite.live, List.isEmpty_iff,
        List.filter_eq_nil_iff, Classical.not_forall, activation]

end CWE
