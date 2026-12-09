import Ketubah.Basic

/-!
# Ketubah.Hebrew

What it takes to write the ketubah in its own language: numbers in words, the date
formula, month and weekday names, and how people are named in the document.

A ketubah never uses digits. The year 5787 is written
"חמשת אלפים ושבע מאות ושמונים ושבע", and the 10th of the month is "עשרה ימים".
-/

namespace Halacha

namespace Hebrew

/-- Hebrew numbers agree in gender with what they count. Years (*shanah*) are
feminine; days, zuzim and zekukim are masculine. -/
inductive Gender
  | masc
  | fem
  deriving DecidableEq, Repr

private def units : Gender → Nat → String
  | .masc, 1 => "אחד"   | .masc, 2 => "שנים"  | .masc, 3 => "שלשה"
  | .masc, 4 => "ארבעה" | .masc, 5 => "חמשה"  | .masc, 6 => "ששה"
  | .masc, 7 => "שבעה"  | .masc, 8 => "שמונה" | .masc, 9 => "תשעה"
  | .fem, 1 => "אחת"    | .fem, 2 => "שתים"   | .fem, 3 => "שלש"
  | .fem, 4 => "ארבע"   | .fem, 5 => "חמש"    | .fem, 6 => "שש"
  | .fem, 7 => "שבע"    | .fem, 8 => "שמונה"  | .fem, 9 => "תשע"
  | _, _ => ""

private def teens : Gender → Nat → String
  | .masc, 0 => "עשרה"
  | .fem,  0 => "עשר"
  | .masc, u => units .masc u ++ " עשר"
  | .fem,  u => units .fem u ++ " עשרה"

private def tens : Nat → String
  | 2 => "עשרים" | 3 => "שלשים" | 4 => "ארבעים" | 5 => "חמשים"
  | 6 => "ששים"  | 7 => "שבעים" | 8 => "שמונים" | 9 => "תשעים"
  | _ => ""

private def hundreds : Nat → String
  | 1 => "מאה"       | 2 => "מאתים"      | 3 => "שלש מאות"
  | 4 => "ארבע מאות" | 5 => "חמש מאות"   | 6 => "שש מאות"
  | 7 => "שבע מאות"  | 8 => "שמונה מאות" | 9 => "תשע מאות"
  | _ => ""

private def thousands : Nat → String
  | 1 => "אלף"        | 2 => "אלפים"      | 3 => "שלשת אלפים"
  | 4 => "ארבעת אלפים" | 5 => "חמשת אלפים" | 6 => "ששת אלפים"
  | 7 => "שבעת אלפים" | 8 => "שמונת אלפים" | 9 => "תשעת אלפים"
  | _ => ""

/-- A number from 1 to 9999 in words, each part after the first joined with *vav*.
Anything else falls back to digits. -/
def numberWords (g : Gender) (n : Nat) : String :=
  if n = 0 ∨ 9999 < n then toString n else
  let th := n / 1000
  let h := n % 1000 / 100
  let t := n % 100 / 10
  let u := n % 10
  let low : List String :=
    if t = 1 then [teens g u]
    else [tens t, units g u]
  let parts := ([thousands th, hundreds h] ++ low).filter (· ≠ "")
  match parts with
  | [] => toString n
  | p :: ps => ps.foldl (fun acc s => acc ++ " ו" ++ s) p

/-- "On the Nth day of the month": "בעשרה ימים לחדש", "בעשרים יום לחדש".
Days two to ten take the plural *yamim*; from eleven on, the singular *yom*.
The 30th is "ביום שלשים לחדש" (and is followed by "which is Rosh Chodesh ..."). -/
def dayOfMonth : Nat → String
  | 1 => "באחד לחדש"
  | 2 => "בשני ימים לחדש"
  | 30 => "ביום שלשים לחדש"
  | d => if d ≤ 10 then "ב" ++ numberWords .masc d ++ " ימים לחדש"
         else "ב" ++ numberWords .masc d ++ " יום לחדש"

end Hebrew

def HebrewMonth.hebrewName : HebrewMonth → String
  | .tishrei => "תשרי" | .cheshvan => "מרחשון" | .kislev => "כסלו"
  | .tevet => "טבת" | .shevat => "שבט" | .adar => "אדר"
  | .adarI => "אדר ראשון" | .adarII => "אדר שני" | .nisan => "ניסן"
  | .iyar => "אייר" | .sivan => "סיון" | .tammuz => "תמוז"
  | .av => "מנחם אב" | .elul => "אלול"

/-- "בשלישי בשבת": on the third day of the week. -/
def Weekday.aramaic : Weekday → String
  | .rishon => "באחד בשבת" | .sheni => "בשני בשבת" | .shlishi => "בשלישי בשבת"
  | .revii => "ברביעי בשבת" | .chamishi => "בחמישי בשבת" | .shishi => "בששי בשבת"
  | .shabbat => "בשבת"

/-- The date line, up to the place: "בשלישי בשבת בעשרה ימים לחדש סיון שנת חמשת
אלפים ושבע מאות ושמונים ושבע לבריאת העולם". -/
def HebrewDate.aramaic (d : HebrewDate) : String :=
  d.weekday.aramaic ++ " " ++ Hebrew.dayOfMonth d.day ++ " " ++ d.month.hebrewName ++
    (match d.roshChodeshOf with
     | some m => " שהוא ראש חדש " ++ m.hebrewName
     | none   => "") ++
    " שנת " ++ Hebrew.numberWords .fem d.year ++ " לבריאת העולם"

/-- Her Hebrew name if given, else the English one. -/
def Person.hebName (p : Person) : String :=
  if p.hebrewName = "" then p.name else p.hebrewName

def Person.hebFatherName (p : Person) : String :=
  if p.hebrewFatherName = "" then p.fatherName else p.hebrewFatherName

/-- "X בר Y" / "X בת Y", as in the body of the ketubah. -/
def Person.aramaicName (p : Person) : String :=
  match p.gender with
  | .male   => p.hebName ++ " בר " ++ p.hebFatherName
  | .female => p.hebName ++ " בת " ++ p.hebFatherName

/-- "X בן Y", as witnesses sign. -/
def Person.hebrewSignature (p : Person) : String :=
  match p.gender with
  | .male   => p.hebName ++ " בן " ++ p.hebFatherName
  | .female => p.hebName ++ " בת " ++ p.hebFatherName

/-- How the text refers to her: "בתולתא", "ארמלתא", ... -/
def BrideStatus.aramaicTitle : BrideStatus → String
  | .betulah    => "בתולתא"
  | .almanah _  => "ארמלתא"
  | .gerushah _ => "מתרכתא"
  | .giyoret _  => "גיורתא"

end Halacha
