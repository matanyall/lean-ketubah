/-!
# Ketubah.Basic

People, money and the parts of the Hebrew calendar a ketubah needs.
-/

namespace Halacha

/-! ## Money

All amounts are plain `Nat`s:
* the main sum (*ikar*) and the groom's extra (*tosefet ketubah*) are in **zuzim**
  (silver coins of the Mishnah);
* the dowry and the groom's matching addition are in **zekukim**, as in the Ashkenazi
  text. What a zakuk is worth is debated by the poskim, so the zuz-per-zakuk rate is
  always passed in as a parameter. Pick your posek.
-/

/-! ## People -/

inductive Gender
  | male
  | female
  deriving DecidableEq, Repr

structure Person where
  /-- Used to tell people apart. Two `Person`s are the same person iff the ids match. -/
  id : Nat
  name : String
  /-- The father's name, as written in the document: "X ben Y" / "X bat Y". -/
  fatherName : String
  gender : Gender
  isJewish : Bool := true
  /-- The Hebrew name, as written in the Aramaic text (e.g. "יוסף"). -/
  hebrewName : String := ""
  /-- The father's Hebrew name (e.g. "דוד"). -/
  hebrewFatherName : String := ""
  deriving Repr

/-- Same person = same id. (We never compare names: two Moshe ben Avrahams are a
classic problem for the beit din, not for the type checker.) -/
instance : BEq Person := ⟨fun a b => a.id == b.id⟩

@[simp] theorem Person.beq_self (p : Person) : (p == p) = true := by
  show (p.id == p.id) = true
  simp

def Person.fullName (p : Person) : String :=
  match p.gender with
  | .male   => p.name ++ " son of " ++ p.fatherName
  | .female => p.name ++ " daughter of " ++ p.fatherName

/-! ## The bride's status

The main ketubah sum depends on it (Mishnah Ketubot 1:2). -/

inductive BrideStatus
  /-- Never married. Aramaic: *betulta*. -/
  | betulah
  /-- Widow. `fromErusin = true` means widowed after betrothal but before the chuppah. -/
  | almanah (fromErusin : Bool)
  /-- Divorcee. `fromErusin = true` means divorced after betrothal but before the chuppah. -/
  | gerushah (fromErusin : Bool)
  /-- Convert, with her age (in whole years) when she converted. -/
  | giyoret (ageAtConversion : Nat)
  deriving DecidableEq, Repr

/-- The *ikar ketubah*: 200 zuz for a betulah, a *maneh* (100 zuz) otherwise.
A widow or divorcee "from erusin" still gets 200 (Mishnah Ketubot 1:2).
A convert who converted before age three (and a day; we round) also gets 200. -/
def BrideStatus.ikar : BrideStatus → Nat
  | .betulah        => 200
  | .almanah true   => 200
  | .almanah false  => 100
  | .gerushah true  => 200
  | .gerushah false => 100
  | .giyoret age    => if age < 3 then 200 else 100

/-- How the text refers to her ("this ___ Rivka"). -/
def BrideStatus.title : BrideStatus → String
  | .betulah     => "virgin bride (betulta)"
  | .almanah _   => "widow (armalta)"
  | .gerushah _  => "divorcee (metarakhta)"
  | .giyoret _   => "convert (giyorta)"

theorem BrideStatus.betulah_gets_200 : BrideStatus.betulah.ikar = 200 := rfl

/-- Every bride gets at least a maneh and at most 200 zuz (before any additions). -/
theorem BrideStatus.ikar_bounds : ∀ s : BrideStatus, 100 ≤ s.ikar ∧ s.ikar ≤ 200
  | .betulah        => by decide
  | .almanah true   => by decide
  | .almanah false  => by decide
  | .gerushah true  => by decide
  | .gerushah false => by decide
  | .giyoret age    => by
      show 100 ≤ (if age < 3 then 200 else 100) ∧ (if age < 3 then 200 else 100) ≤ 200
      split <;> decide

/-! ## Hebrew calendar (just enough) -/

inductive HebrewMonth
  | tishrei | cheshvan | kislev | tevet | shevat
  | adar | adarI | adarII
  | nisan | iyar | sivan | tammuz | av | elul
  deriving DecidableEq, Repr

def HebrewMonth.name : HebrewMonth → String
  | .tishrei => "Tishrei" | .cheshvan => "Marcheshvan" | .kislev => "Kislev"
  | .tevet => "Tevet" | .shevat => "Shevat" | .adar => "Adar"
  | .adarI => "Adar I" | .adarII => "Adar II" | .nisan => "Nisan"
  | .iyar => "Iyar" | .sivan => "Sivan" | .tammuz => "Tammuz"
  | .av => "Av" | .elul => "Elul"

inductive Weekday
  | rishon | sheni | shlishi | revii | chamishi | shishi | shabbat
  deriving DecidableEq, Repr

/-- The ketubah says "on the Nth day of the week". -/
def Weekday.ordinal : Weekday → String
  | .rishon => "first" | .sheni => "second" | .shlishi => "third"
  | .revii => "fourth" | .chamishi => "fifth" | .shishi => "sixth"
  | .shabbat => "seventh"

/-- A Hebrew date. The weekday is written by hand, like on a real ketubah:
we trust the sofer. (Computing it from the molad is left for v2.) -/
structure HebrewDate where
  day : Nat
  month : HebrewMonth
  /-- Years since the creation of the world. -/
  year : Nat
  weekday : Weekday
  dayValid : 1 ≤ day ∧ day ≤ 30 := by decide

def HebrewDate.sameDay (a b : HebrewDate) : Bool :=
  a.day == b.day && a.month == b.month && a.year == b.year

/-- Leap years (with Adar I and Adar II) are years 3, 6, 8, 11, 14, 17 and 19 of the
19-year cycle. -/
def isLeapYear (year : Nat) : Bool := (7 * year + 1) % 19 < 7

/-- A leap year has Adar I and Adar II; any other year has plain Adar. -/
def HebrewDate.monthExists (d : HebrewDate) : Bool :=
  match d.month with
  | .adar            => !isLeapYear d.year
  | .adarI | .adarII => isLeapYear d.year
  | _                => true

/-- Iyar, Tammuz, Elul, Tevet and (the second) Adar always have 29 days.
(Cheshvan and Kislev vary by year; we allow the 30th.) -/
def HebrewDate.dayExists (d : HebrewDate) : Bool :=
  d.day < 30 ||
  !(d.month == .iyar || d.month == .tammuz || d.month == .elul || d.month == .tevet ||
    d.month == .adar || d.month == .adarII)

/-- The date can appear on a calendar at all. -/
def HebrewDate.wellFormed (d : HebrewDate) : Bool := d.monthExists && d.dayExists

/-- The month after this one, for "the 30th of Nisan, which is Rosh Chodesh Iyar". -/
def HebrewMonth.next (leap : Bool) : HebrewMonth → HebrewMonth
  | .tishrei => .cheshvan | .cheshvan => .kislev | .kislev => .tevet
  | .tevet => .shevat | .shevat => if leap then .adarI else .adar
  | .adar => .nisan | .adarI => .adarII | .adarII => .nisan
  | .nisan => .iyar | .iyar => .sivan | .sivan => .tammuz
  | .tammuz => .av | .av => .elul | .elul => .tishrei

/-- The 30th of a month is also the first day of Rosh Chodesh of the next. -/
def HebrewDate.roshChodeshOf (d : HebrewDate) : Option HebrewMonth :=
  if d.day = 30 then some (d.month.next (isLeapYear d.year)) else none

/-- "10th", "21st", ... -/
def ordinalSuffix (n : Nat) : String :=
  toString n ++
    if n % 100 / 10 = 1 then "th"
    else match n % 10 with
      | 1 => "st" | 2 => "nd" | 3 => "rd" | _ => "th"

private def inRange (lo hi n : Nat) : Bool := Nat.ble lo n && Nat.ble n hi

/-- Days with no weddings (diaspora calendar):
* Shabbat and Yom Tov: no kinyanim, no writing.
* Chol HaMoed: *ein me'arvin simcha b'simcha*, don't mix two celebrations.
* Fast days, and the Three Weeks (17 Tammuz to 9 Av, Ashkenazi custom).

Sefirat HaOmer is left as an exercise for your local rabbi, since every
community has a different answer. -/
def HebrewDate.isForbiddenForWedding (d : HebrewDate) : Bool :=
  d.weekday == Weekday.shabbat ||
  (match d.month with
   | .tishrei => inRange 1 3 d.day || d.day == 10 || inRange 15 23 d.day
   | .tevet   => d.day == 10
   | .nisan   => inRange 15 22 d.day
   | .sivan   => inRange 6 7 d.day
   | .tammuz  => inRange 17 30 d.day
   | .av      => inRange 1 9 d.day
   | _        => false)

theorem HebrewDate.no_weddings_on_shabbat (d : HebrewDate) (h : d.weekday = .shabbat) :
    d.isForbiddenForWedding = true := by
  simp [HebrewDate.isForbiddenForWedding, h]

/-! ## The community

Who counts as a kosher witness and who is related to whom are facts about the
world, not about the document, so they are passed in. -/

structure Community where
  /-- Relatives may not testify together, or about each other. -/
  related : Person → Person → Bool
  /-- Adult, observant, Jewish, male, not a professional dice player, etc. -/
  kosherWitness : Person → Bool

/-- Two witnesses are fine for a document between `parties` if they are two different
kosher witnesses, not related to each other, not parties, and not related to any party. -/
def witnessesOk (c : Community) (ws : Person × Person) (parties : List Person) : Bool :=
  let w1 := ws.1
  let w2 := ws.2
  !(w1 == w2) && c.kosherWitness w1 && c.kosherWitness w2 && !(c.related w1 w2) &&
  parties.all (fun p => !(w1 == p) && !(w2 == p) && !(c.related w1 p) && !(c.related w2 p))

end Halacha
