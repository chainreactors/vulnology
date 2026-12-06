namespace BrowserOrigin

inductive Failure where
  | missing | multiple | opaque | notApproved
  deriving DecidableEq, Repr

/-- Input contains every Origin field in order. Approved values are canonical
serialized origins from the deployment, including scheme and any explicit port. -/
def check (approved : String → Bool) : List String → Except Failure String
  | [] => .error .missing
  | [value] => if value = "null" then .error .opaque
    else if approved value then .ok value else .error .notApproved
  | _ :: _ :: _ => .error .multiple

theorem accepts_iff (approved : String → Bool) (headers : List String) (origin : String) :
    check approved headers = .ok origin ↔ headers = [origin] ∧ origin ≠ "null" ∧ approved origin = true := by
  cases headers with
  | nil => simp [check]
  | cons first rest =>
    cases rest with
    | nil =>
      by_cases same : first = origin
      · subst origin
        by_cases nullOrigin : first = "null" <;> cases ok : approved first <;> simp_all [check]
      · by_cases nullOrigin : first = "null" <;> cases ok : approved first <;> simp_all [check]
    | cons second rest => simp [check]

end BrowserOrigin
