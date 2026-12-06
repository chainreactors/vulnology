import Vulnology.CWE.SearchOrder
import Vulnology.Theories.ObservedCall

namespace CWE.SearchOrder

def pair (order : Bool → List L) : SearchOrder Unit Bool L := ⟨fun _ c => some (order c)⟩

def supplier (external : Prop) (granted : Bool → Prop) : SearchPathAuthority Unit Unit Bool :=
  ⟨fun _ _ => external, fun _ _ => granted⟩

def target (critical : Prop) (result : Bool → Option (L × R)) (outside : L → R → Prop) :
    SearchTarget Unit Bool L R :=
  ⟨fun _ => critical, fun _ c l r => result c = some (l,r), fun _ => outside⟩

def externalHit (path : List L) (result : Option (L × R)) (outside : L → R → Prop) : Prop :=
  match result with
  | none => False
  | some (l,r) => l ∈ path ∧ outside l r

instance [DecidableEq L] (path : List L) (result : Option (L × R)) (outside : L → R → Prop)
    [∀ l r, Decidable (outside l r)] : Decidable (externalHit path result outside) :=
  match result with
  | none => isFalse id
  | some (l,r) => inferInstanceAs (Decidable (l ∈ path ∧ outside l r))

private theorem hit_iff (path : List L) (result : Option (L × R)) (outside : L → R → Prop) :
    externalHit path result outside ↔ ∃ l r, l ∈ path ∧ result = some (l,r) ∧ outside l r := by
  cases result with
  | none => simp [externalHit]
  | some item =>
    obtain ⟨l,r⟩ := item
    constructor
    · exact fun ⟨mem,out⟩ => ⟨l,r,mem,rfl,out⟩
    · rintro ⟨_,_,mem,eq,out⟩
      cases eq
      exact ⟨mem,out⟩

theorem pair_external (order : Bool → List L) (external critical : Prop) (granted : Bool → Prop)
    (result : Bool → Option (L × R)) (outside : L → R → Prop) :
    UntrustedSearchPath (pair order) (supplier external granted) (target critical result outside) () ↔
      critical ∧ external ∧ granted false ∧ granted true ∧ order false ≠ order true ∧
      (externalHit (order false) (result false) outside ∨ externalHit (order true) (result true) outside) := by
  constructor
  · rintro ⟨crit, _, x, y, path, l, r, ext, ⟨gx, gy, p, q, h₁, h₂, different⟩, used, mem, found, out⟩
    have hx : order x = p := Option.some.inj h₁
    have hy : order y = q := Option.some.inj h₂
    have hp : order y = path := Option.some.inj used
    subst p; subst q; subst path
    have hit := (hit_iff (order y) (result y) outside).mpr ⟨l,r,mem,found,out⟩
    cases x <;> cases y
    · exact (different rfl).elim
    · exact ⟨crit, ext, gx, gy, different, Or.inr hit⟩
    · exact ⟨crit, ext, gy, gx, Ne.symm different, Or.inl hit⟩
    · exact (different rfl).elim
  · rintro ⟨crit, ext, g0, g1, diff, h | h⟩
    · obtain ⟨l,r,mem,found,out⟩ := (hit_iff ..).mp h
      exact ⟨crit, (), true, false, _, l, r, ext, ⟨g1,g0,_,_,rfl,rfl,Ne.symm diff⟩,rfl,mem,found,out⟩
    · obtain ⟨l,r,mem,found,out⟩ := (hit_iff ..).mp h
      exact ⟨crit, (), false, true, _, l, r, ext, ⟨g0,g1,_,_,rfl,rfl,diff⟩,rfl,mem,found,out⟩

def elements (governed : List L → Prop) (control : L → Prop) (intended : L → Option Bool) :
    SearchElementAuthority Unit Unit L :=
  ⟨fun _ => governed, fun _ _ => control, fun _ _ => intended⟩

theorem pair_elements (order : Bool → List L) (governed : List L → Prop) (control : L → Prop)
    (intended : L → Option Bool) :
    UncontrolledSearchPathElement (pair order) (elements governed control intended) () ↔
      ∃ c : Bool, governed (order c) ∧ ∃ l ∈ order c, control l ∧ intended l = some false := by
  simp [UncontrolledSearchPathElement, pair, elements]

end CWE.SearchOrder
