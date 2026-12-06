import Vulnology.CWE.HashResistance
import Vulnology.CWE.OutputPredictability

namespace CWE.HashSalt

structure Use (Occurrence Scheme Resources Salt : Type) where
  hash : HashSecurity Occurrence Scheme Resources
  oneWay : Scheme → Prop
  /-- Complete additional salt input at this occurrence. An unknown source
  does not establish that the salt was absent. -/
  salt : Occurrence → Scheme → Option Salt

def Use.protected (m : Use O S R V) (o : O) (s : S) :=
  m.hash.used o s ∧ m.oneWay s ∧ m.hash.expected o .preimage

structure Origin (Occurrence Scheme Salt Law Reading : Type) where
  supplied : Occurrence → Scheme → Salt → Law → Prop
  limit : Occurrence → PredictionLimit Law Reading

end CWE.HashSalt

namespace CWE

def OneWayHashWithoutSalt (m : HashSalt.Use O S R V) (o : O) (s : S) :=
  m.protected o s ∧ m.salt o s = none

def OneWayHashWithPredictableSalt (m : HashSalt.Use O S R V) (a : HashSalt.Origin O S V L Q) (o : O) (s : S) :=
  m.protected o s ∧ ∃ v law, m.salt o s = some v ∧ a.supplied o s v law ∧ (a.limit o).shortfall law

namespace HashSalt

theorem distinct {m : Use O S R V} {a : Origin O S V L Q} {o s}
    (absent : OneWayHashWithoutSalt m o s) : ¬ OneWayHashWithPredictableSalt m a o s := by
  rintro ⟨_, v, law, hasSalt, _⟩
  exact Option.noConfusion (absent.2.symm.trans hasSalt)

/-- A sufficient predictability witness is a value accessible before selection
that agrees with every feasible selection in the same circumstances. -/
structure Forecast (Law Salt : Type) where
  before : Law → Option Salt
  feasible : Law → Salt → Prop

def Forecast.exactLimit (f : Forecast L V) : PredictionLimit L V where
  measured law v := f.before law = some v ∧ f.feasible law v ∧ ∀ other, f.feasible law other → other = v
  exceeds _ := True

structure Record where
  generated : Bool
  protectedInput : Bool
  salt : Option String

def Record.use (e : Record) : Use Unit Unit Unit String where
  hash := ⟨fun _ _ => e.generated = true, fun _ p => e.protectedInput = true ∧ p = .preimage,
    fun _ _ => False, fun _ _ _ _ => False⟩
  oneWay _ := True
  salt _ _ := e.salt

theorem Record.absent_iff (e : Record) :
    OneWayHashWithoutSalt e.use () () ↔ e.generated = true ∧ e.protectedInput = true ∧ e.salt = none := by
  simp [OneWayHashWithoutSalt, Use.protected, Record.use, and_assoc]

/-- The public literal itself is available before this closed source selects
it. Its value is fixed across all enrollments on that branch. -/
def literalOrigin : Origin Unit Unit String String String where
  supplied _ _ v law := law = v
  limit _ := (Forecast.mk (fun s : String => some s) (fun s v => v = s)).exactLimit

theorem Record.public_literal_iff (e : Record) :
    OneWayHashWithPredictableSalt e.use literalOrigin () () ↔
      e.generated = true ∧ e.protectedInput = true ∧ e.salt.isSome = true := by
  cases e with
  | mk g p salt =>
    cases salt <;> simp [OneWayHashWithPredictableSalt, Use.protected, Record.use, literalOrigin,
      Forecast.exactLimit, PredictionLimit.shortfall, and_assoc]

end HashSalt
end CWE
