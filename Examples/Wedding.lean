import Ketubah
import Ketubah.Tanaim  -- the optional module

/-!
# Example: a (fictional) wedding

Tanaim signed Sunday 16 Shevat 5787 (24 Jan 2027).
Wedding Tuesday 10 Sivan 5787 (15 Jun 2027). Tuesday: the day God said "it is good" twice.
-/

open Halacha

namespace Example

def yosef : Person where
  id := 1; gender := .male
  name := "Yosef"; fatherName := "David"
  hebrewName := "יוסף"; hebrewFatherName := "דוד"

def rivka : Person where
  id := 2; gender := .female
  name := "Rivka"; fatherName := "Shmuel"
  hebrewName := "רבקה"; hebrewFatherName := "שמואל"

def david : Person where
  id := 3; gender := .male
  name := "David"; fatherName := "Aharon"
  hebrewName := "דוד"; hebrewFatherName := "אהרן"

def shmuel : Person where
  id := 4; gender := .male
  name := "Shmuel"; fatherName := "Eliezer"
  hebrewName := "שמואל"; hebrewFatherName := "אליעזר"

def reuven : Person where
  id := 5; gender := .male
  name := "Reuven"; fatherName := "Yaakov"
  hebrewName := "ראובן"; hebrewFatherName := "יעקב"

def shimon : Person where
  id := 6; gender := .male
  name := "Shimon"; fatherName := "Yaakov"
  hebrewName := "שמעון"; hebrewFatherName := "יעקב"

def natan : Person where
  id := 7; gender := .male
  name := "Natan"; fatherName := "Baruch"
  hebrewName := "נתן"; hebrewFatherName := "ברוך"


/-- Who is related to whom, by id. -/
def kinship : List (Nat × Nat) :=
  [(1, 3),   -- Yosef and his father David
   (2, 4),   -- Rivka and her father Shmuel
   (5, 6)]   -- Reuven and Shimon are brothers

def shul : Community where
  related a b := kinship.any fun (x, y) => (x == a.id && y == b.id) || (x == b.id && y == a.id)
  kosherWitness p := p.gender == Gender.male && p.isJewish

def tanaimDate  : HebrewDate := { day := 16, month := .shevat, year := 5787, weekday := .rishon }
def weddingDate : HebrewDate := { day := 10, month := .sivan,  year := 5787, weekday := .shlishi }

/-! ## The tanaim -/

def ourTanaim : Tanaim where
  date := tanaimDate
  city := "Teaneck"
  groomSide := david
  brideSide := shmuel
  groom := yosef
  bride := rivka
  weddingDate := some weddingDate
  promisedDowry := 100
  knas := 50
  witnesses := (reuven, natan)
  kinyan := true
  platesBroken := 2   -- one per mother

example : ourTanaim.isValid shul = true := by decide
example : ourTanaim.knasIsCustomary = true := by decide
example : ourTanaim.minhagFollowed = true := by decide

-- If the groom's side backs out, they owe 50 zekukim; the bride's side owes nothing.
example : ourTanaim.knasOwedBy (some .groomSide) .groomSide = 50 := by decide
example : ourTanaim.knasOwedBy (some .groomSide) .brideSide = 0 := by decide

/-! ## The ketubah, built from the tanaim -/

def ourKetubah : Ketubah :=
  { ourTanaim.toKetubah weddingDate .betulah (reuven, natan) with
    river := some "Hackensack"
    cityHebrew := "טינעק"
    riverHebrew := some "האקענסאק" }

example : ourKetubah.isValid shul = true := by decide
example : ourTanaim.fulfilledBy ourKetubah = true := by decide

-- At 1 zuz per zakuk: 200 (ikar) + 100 (dowry) + 100 (his addition) = 400.
example : ourKetubah.total 1 = 400 := by decide
example : ourKetubah.payoutToWife 1 .get .fine = 400 := by decide
example : ourKetubah.payoutToWife 1 .get .moredet = 100 := by decide

/-! ## Things that do not work -/

-- Brothers can't both be witnesses.
def brothersAsWitnesses : Ketubah := { ourKetubah with witnesses := (reuven, shimon) }
example : brothersAsWitnesses.isValid shul = false := by decide

-- The groom's father can't be a witness.
def fatherAsWitness : Ketubah := { ourKetubah with witnesses := (david, natan) }
example : fatherAsWitness.isValid shul = false := by decide

-- No weddings on Shabbat (14 Sivan 5787 is a Saturday).
def onShabbat : Ketubah :=
  { ourKetubah with date := { day := 14, month := .sivan, year := 5787, weekday := .shabbat } }
example : onShabbat.isValid shul = false := by decide

-- No weddings on Tisha B'Av.
def onTishaBAv : Ketubah :=
  { ourKetubah with date := { day := 9, month := .av, year := 5787, weekday := .chamishi } }
example : onTishaBAv.isValid shul = false := by decide

-- Lost it? Write a ketubah d'irkesa. Same money.
example : ourKetubah.dIrkesa.total 1 = ourKetubah.total 1 := rfl

/-! ## The text

Numbers are written in words, with the right gender: years are feminine. -/

example : Hebrew.numberWords .fem 5787 = "חמשת אלפים ושבע מאות ושמונים ושבע" := by decide
example : Hebrew.numberWords .masc 200 = "מאתים" := by decide
example : Hebrew.dayOfMonth 10 = "בעשרה ימים לחדש" := by decide
example : Hebrew.dayOfMonth 16 = "בששה עשר יום לחדש" := by decide

/-! ## Print it -/

#eval IO.println ourKetubah.renderAramaic
#eval IO.println ourKetubah.render

end Example
