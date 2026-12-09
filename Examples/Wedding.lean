import Ketubah
import Ketubah.Tanaim  -- the optional module

/-!
# Example: a (fictional) wedding

Tanaim signed Sunday 16 Shevat 5787 (24 Jan 2027).
Wedding Tuesday 10 Sivan 5787 (15 Jun 2027). Tuesday: the day God said "it is good" twice.
-/

open Halacha

namespace Example

def yosef   : Person := { id := 1, name := "Yosef",   fatherName := "David",   gender := .male }
def rivka   : Person := { id := 2, name := "Rivka",   fatherName := "Shmuel",  gender := .female }
def david   : Person := { id := 3, name := "David",   fatherName := "Aharon",  gender := .male }
def shmuel  : Person := { id := 4, name := "Shmuel",  fatherName := "Eliezer", gender := .male }
def reuven  : Person := { id := 5, name := "Reuven",  fatherName := "Yaakov",  gender := .male }
def shimon  : Person := { id := 6, name := "Shimon",  fatherName := "Yaakov",  gender := .male }
def natan   : Person := { id := 7, name := "Natan",   fatherName := "Baruch",  gender := .male }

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
    river := some "Hackensack" }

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

/-! ## Print it -/

#eval IO.println (ourKetubah.render 1)

end Example
