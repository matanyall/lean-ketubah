import Ketubah.Contract

/-!
# Ketubah.Tanaim (optional module)

*Tanaim* ("conditions"): the engagement contract between the two families.
Historically signed at the engagement; today often signed just before the chuppah.
After signing, the two mothers break a plate.

It fixes:
* who is marrying whom, and (maybe) when;
* what the bride's side promises as a dowry;
* a penalty (*knas*) for the side that backs out, customarily half the dowry;
* two clauses that are always in it: neither spouse will hide property from the
  other, and they will control their property equally.

Main results:
* `Tanaim.toKetubah_keeps_dowry`: the dowry promised here is the dowry in the ketubah.
* `Tanaim.fulfilled_by_own_ketubah`: the ketubah built from the tanaim fulfills them.
* `Tanaim.gra`: breaking an engagement is worse than divorce.
-/

namespace Halacha

inductive Side
  | groomSide
  | brideSide
  deriving DecidableEq, Repr

structure Tanaim where
  /-- When the tanaim were signed. -/
  date : HebrewDate
  city : String
  /-- "The first party": usually the groom's father. -/
  groomSide : Person
  /-- "The second party": usually the bride's father. -/
  brideSide : Person
  groom : Person
  bride : Person
  /-- The wedding date. `none` = "at a good and lucky hour, when both sides agree". -/
  weddingDate : Option HebrewDate := none
  /-- Dowry promised by the bride's side, in zekukim. -/
  promisedDowry : Nat
  /-- *Kest*: years the bride's family will support the couple (classically, so the
  groom can learn Torah). -/
  kestYears : Nat := 0
  /-- Penalty, in zekukim, paid by whichever side backs out. -/
  knas : Nat
  witnesses : Person × Person
  kinyan : Bool
  /-- A custom, not a requirement. Counted anyway. -/
  platesBroken : Nat := 0

namespace Tanaim

/-- The two clauses every tanaim contains. -/
def standardClauses : List String :=
  [ "They will not hide or conceal any property from each other.",
    "They will both have equal control of their property." ]

/-- Customary knas: half the dowry (*chatzi nedunya*). -/
def customaryKnas (t : Tanaim) : Nat := t.promisedDowry / 2

def knasIsCustomary (t : Tanaim) : Bool := t.knas == t.customaryKnas

theorem customaryKnas_le_dowry (t : Tanaim) : t.customaryKnas ≤ t.promisedDowry :=
  Nat.div_le_self _ _

/-- Who pays the knas, given who (if anyone) backed out. -/
def knasOwedBy (t : Tanaim) : Option Side → Side → Nat
  | none,         _ => 0
  | some breaker, s => if breaker == s then t.knas else 0

theorem no_breakup_no_knas (t : Tanaim) (s : Side) : t.knasOwedBy none s = 0 := rfl

theorem innocent_side_pays_nothing (t : Tanaim) :
    t.knasOwedBy (some .groomSide) .brideSide = 0 := rfl

def isValid (c : Community) (t : Tanaim) : Bool :=
  t.groom.gender == Gender.male && t.bride.gender == Gender.female &&
  t.date.wellFormed &&
  t.date.weekday != Weekday.shabbat &&   -- no kinyan on Shabbat
  t.kinyan &&
  witnessesOk c t.witnesses [t.groom, t.bride, t.groomSide, t.brideSide]

/-- Did the mothers break a plate? Not needed for validity. Needed for the party. -/
def minhagFollowed (t : Tanaim) : Bool := Nat.ble 1 t.platesBroken

/-- Build the ketubah that carries out these tanaim. The groom matches the dowry,
as is customary. -/
def toKetubah (t : Tanaim) (date : HebrewDate) (status : BrideStatus)
    (witnesses : Person × Person) : Ketubah where
  date := date
  city := t.city
  groom := t.groom
  bride := t.bride
  brideStatus := status
  nedunya := t.promisedDowry
  tosefetNedunya := t.promisedDowry
  witnesses := witnesses
  kinyanSudar := true

theorem toKetubah_keeps_dowry (t : Tanaim) (d : HebrewDate) (s : BrideStatus)
    (w : Person × Person) : (t.toKetubah d s w).nedunya = t.promisedDowry := rfl

theorem toKetubah_same_couple (t : Tanaim) (d : HebrewDate) (s : BrideStatus)
    (w : Person × Person) :
    (t.toKetubah d s w).groom = t.groom ∧ (t.toKetubah d s w).bride = t.bride :=
  ⟨rfl, rfl⟩

theorem toKetubah_customary_tosefet (t : Tanaim) (d : HebrewDate) (s : BrideStatus)
    (w : Person × Person) : (t.toKetubah d s w).tosefetIsCustomary = true := by
  simp [Ketubah.tosefetIsCustomary, toKetubah]

/-- A ketubah fulfills the tanaim if it is the same couple, the dowry is at least what
was promised, and (if a date was set) the wedding happened on that date. -/
def fulfilledBy (t : Tanaim) (k : Ketubah) : Bool :=
  k.groom == t.groom && k.bride == t.bride &&
  decide (t.promisedDowry ≤ k.nedunya) &&
  (match t.weddingDate with
   | none   => true
   | some d => d.sameDay k.date)

/-- If you hold the wedding on the agreed date (or none was agreed), the ketubah built
from the tanaim fulfills them. -/
theorem fulfilled_by_own_ketubah (t : Tanaim) (d : HebrewDate) (s : BrideStatus)
    (w : Person × Person) (hd : ∀ wd, t.weddingDate = some wd → wd.sameDay d = true) :
    t.fulfilledBy (t.toKetubah d s w) = true := by
  unfold fulfilledBy
  cases hw : t.weddingDate with
  | none => simp [toKetubah]
  | some wd => simp [toKetubah, hd wd hw]

/-! ## How serious is breaking tanaim?

Attributed to the Vilna Gaon: better to marry and divorce than to break an
engagement. Hence the plate: like it, a broken engagement can't be fully repaired. -/

inductive Breakup
  | divorce
  | brokenTanaim
  deriving DecidableEq, Repr

def Breakup.severity : Breakup → Nat
  | .divorce      => 1
  | .brokenTanaim => 2

theorem gra : Breakup.divorce.severity < Breakup.brokenTanaim.severity := by decide

end Tanaim

end Halacha
