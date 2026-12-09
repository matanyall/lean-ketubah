import Examples.Wedding

/-!
# Edge cases

The example wedding (`Examples/Wedding.lean`) is the easy case: a first-time bride on
an ordinary Tuesday. This file checks the cases that come up in practice: widows,
divorcees and converts, leap years and Rosh Chodesh, days with no weddings, bad
witnesses, the money when the marriage ends, and tanaim that go wrong.

Everything here is checked when you run `lake build`. Weekdays are the real ones for
5787 (2026-27).
-/

open Halacha

namespace Example

/-- Does the text contain this phrase? -/
def mentions (text phrase : String) : Bool := (text.splitOn phrase).length > 1

/-! ## Who the bride is

The *ikar* depends on her status (Mishnah Ketubot 1:2), and so does the text:
*betulta*, *armalta*, *metarakhta* or *giyorta*. -/

def withStatus (s : BrideStatus) : Ketubah := { ourKetubah with brideStatus := s }

def widow           := withStatus (.almanah false)
def widowFromErusin := withStatus (.almanah true)
def divorcee        := withStatus (.gerushah false)
def divorceeFromErusin := withStatus (.gerushah true)

-- A widow or divorcee gets a maneh (100 zuz)...
example : widow.ikar = 100 := by decide
example : divorcee.ikar = 100 := by decide
-- ...unless the marriage ended after betrothal, before the chuppah: then 200.
example : widowFromErusin.ikar = 200 := by decide
example : divorceeFromErusin.ikar = 200 := by decide

-- A convert who converted before age three gets 200; at three or older, 100.
example : (withStatus (.giyoret 2)).ikar = 200 := by decide
example : (withStatus (.giyoret 3)).ikar = 100 := by decide
example : (withStatus (.giyoret 30)).ikar = 100 := by decide

-- All of them are still valid ketubot.
example : widow.isValid shul = true := by decide
example : (withStatus (.giyoret 30)).isValid shul = true := by decide

-- The text changes with her: "this widow", a maneh, due by rabbinic law.
#guard mentions widow.renderAramaic "להדא ארמלתא רבקה בת שמואל"
#guard mentions widow.renderAramaic "כסף זוזי מאה דחזי ליכי מדרבנן"
#guard !mentions widow.renderAramaic "מהר בתוליכי"
#guard mentions widow.render "100 silver zuz, which is due to you by rabbinic law"
#guard mentions divorcee.renderAramaic "מתרכתא"
#guard mentions (withStatus (.giyoret 30)).renderAramaic "גיורתא"
-- From erusin: 200, but still not "the bride-price of your maidenhood".
#guard mentions widowFromErusin.renderAramaic "כסף זוזי מאתן דחזי ליכי מדרבנן"

/-! ## The money -/

-- At 1 zuz per zakuk the widow's ketubah is 100 + 100 + 100 = 300.
example : widow.total 1 = 300 := by decide
-- The zakuk's value is a parameter; pick your posek. At 5 zuz per zakuk:
example : ourKetubah.total 5 = 200 + 5 * 200 := by decide

-- He may add his own *tosefet ketubah*. It counts, and the text says so.
def generousGroom : Ketubah := { ourKetubah with tosefetKetubah := 1000 }
example : generousGroom.total 1 = 1400 := by decide
#guard mentions generousGroom.render "and a further 1000 zuz"
#guard mentions generousGroom.renderAramaic "ועוד הוסיף לה אלף זוזי כסף"

-- No dowry at all: she still gets the ikar.
def noDowry : Ketubah := { ourKetubah with nedunya := 0, tosefetNedunya := 0 }
example : noDowry.total 1 = 200 := by decide
example : 100 ≤ noDowry.payoutToWife 1 .get .fine := Ketubah.get_pays_at_least_maneh 1 _

-- When the marriage ends:
example : ourKetubah.payoutToWife 1 .deathOfHusband .fine = 400 := by decide
example : ourKetubah.payoutToWife 1 .deathOfWife .fine = 0 := by decide        -- he inherits her
example : ourKetubah.payoutToWife 1 .get .overetAlDat = 100 := by decide      -- only her dowry back
example : widow.payoutToWife 1 .get .moredet = 100 := by decide

/-! ## Lost ketubah

A *ketubah d'irkesa* replaces a lost one: same deal, and it says what it is. -/

def replacement : Ketubah := ourKetubah.dIrkesa
example : replacement.total 1 = ourKetubah.total 1 := rfl
example : replacement.isValid shul = true := by decide
#guard mentions replacement.renderAramaic "כתובה דאירכסא"
#guard mentions replacement.render "KETUBAH D'IRKESA"

/-! ## The calendar

5787 is a leap year, with Adar I and Adar II. 5786 is not. -/

example : isLeapYear 5787 = true := by decide
example : isLeapYear 5786 = false := by decide

def onDate (d : HebrewDate) : Ketubah := { ourKetubah with date := d }

-- 20 Adar II 5787, a Monday: fine.
example : (onDate { day := 20, month := .adarII, year := 5787, weekday := .sheni }).isValid shul
    = true := by decide
#guard mentions (onDate { day := 20, month := .adarII, year := 5787, weekday := .sheni }).renderAramaic
  "בעשרים יום לחדש אדר שני"
-- Plain "Adar" in a leap year is ambiguous: not valid.
example : (onDate { day := 20, month := .adar, year := 5787, weekday := .sheni }).isValid shul
    = false := by decide
-- And there is no Adar II in 5786.
example : (onDate { day := 20, month := .adarII, year := 5786, weekday := .sheni }).isValid shul
    = false := by decide

-- Iyar always has 29 days. There is no 30 Iyar.
example : (onDate { day := 30, month := .iyar, year := 5787, weekday := .shabbat }).isValid shul
    = false := by decide

-- 30 Nisan 5787, a Friday, is also Rosh Chodesh Iyar, and the text says so.
def roshChodesh : Ketubah :=
  onDate { day := 30, month := .nisan, year := 5787, weekday := .shishi }
example : roshChodesh.isValid shul = true := by decide
#guard mentions roshChodesh.renderAramaic "ביום שלשים לחדש ניסן שהוא ראש חדש אייר"
#guard mentions roshChodesh.render "the 30th day of the month of Nisan, which is Rosh Chodesh Iyar"
-- 30 Shevat in a leap year is Rosh Chodesh Adar I, not Adar.
#guard mentions (onDate { day := 30, month := .shevat, year := 5787, weekday := .rishon }).renderAramaic
  "שהוא ראש חדש אדר ראשון"

/-! ## Days with no weddings -/

def noWeddingOn (d : HebrewDate) : Bool := !(onDate d).isValid shul

example : noWeddingOn { day := 10, month := .tishrei, year := 5787, weekday := .sheni } := by
  decide  -- Yom Kippur
example : noWeddingOn { day := 18, month := .tishrei, year := 5787, weekday := .shlishi } := by
  decide  -- Chol HaMoed Sukkot
example : noWeddingOn { day := 10, month := .tevet, year := 5787, weekday := .rishon } := by
  decide  -- the fast of 10 Tevet
example : noWeddingOn { day := 6, month := .sivan, year := 5787, weekday := .shishi } := by
  decide  -- Shavuot
example : noWeddingOn { day := 17, month := .tammuz, year := 5787, weekday := .chamishi } := by
  decide  -- 17 Tammuz, start of the Three Weeks

-- Tu B'Av (15 Av), a Wednesday: the Three Weeks are over, and it's a traditional
-- day for weddings.
def tuBAv : HebrewDate := { day := 15, month := .av, year := 5787, weekday := .revii }
example : (onDate tuBAv).isValid shul = true := by decide

/-! ## Witnesses -/

def withWitnesses (w : Person × Person) : Ketubah := { ourKetubah with witnesses := w }

def hannah : Person where
  id := 8; gender := .female
  name := "Hannah"; fatherName := "Moshe"
  hebrewName := "חנה"; hebrewFatherName := "משה"

def michael : Person where
  id := 9; gender := .male; isJewish := false
  name := "Michael"; fatherName := "Thomas"

-- One person can't be both witnesses.
example : (withWitnesses (natan, natan)).isValid shul = false := by decide
-- The bride's father is related to the bride.
example : (withWitnesses (shmuel, natan)).isValid shul = false := by decide
-- In this community, witnesses must be Jewish men.
example : (withWitnesses (hannah, natan)).isValid shul = false := by decide
example : (withWitnesses (michael, natan)).isValid shul = false := by decide
-- Nor can the groom sign as a witness to his own ketubah.
example : (withWitnesses (yosef, natan)).isValid shul = false := by decide

-- And with no kinyan, there is no deal.
example : ({ ourKetubah with kinyanSudar := false } : Ketubah).isValid shul = false := by decide

/-! ## Tanaim that go wrong -/

-- If the bride's side backs out, they pay the knas, and the groom's side pays nothing.
example : ourTanaim.knasOwedBy (some .brideSide) .brideSide = 50 := by decide
example : ourTanaim.knasOwedBy (some .brideSide) .groomSide = 0 := by decide

-- A knas other than half the dowry is allowed, just not customary.
def steepKnas : Tanaim := { ourTanaim with knas := 80 }
example : steepKnas.isValid shul = true := by decide
example : steepKnas.knasIsCustomary = false := by decide

-- No plate broken: the tanaim are valid, the minhag is not kept.
def noPlate : Tanaim := { ourTanaim with platesBroken := 0 }
example : noPlate.isValid shul = true := by decide
example : noPlate.minhagFollowed = false := by decide

-- No kinyan on Shabbat: 15 Shevat 5787 is a Shabbat.
example : ({ ourTanaim with
    date := { day := 15, month := .shevat, year := 5787, weekday := .shabbat } } : Tanaim).isValid
    shul = false := by decide

-- The ketubah doesn't fulfill the tanaim if the wedding is on another day...
example : ourTanaim.fulfilledBy (onDate tuBAv) = false := by decide
-- ...or the dowry is less than promised...
example : ourTanaim.fulfilledBy { ourKetubah with nedunya := 50 } = false := by decide
-- ...or it's not the same couple.
example : ourTanaim.fulfilledBy { ourKetubah with groom := shimon } = false := by decide

-- With no date set ("at a good and lucky hour"), any date will do.
def openEnded : Tanaim := { ourTanaim with weddingDate := none }
example : openEnded.fulfilledBy (onDate tuBAv) = true := by decide

end Example
