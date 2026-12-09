import Ketubah.Contract

/-!
# Ketubah.Nusach

A *nusach* is the wording of the ketubah. Communities differ, and these days many
couples write their own. This file keeps two things apart:

* **the deal**: who, when, how much, the lien, the kinyan. That is the `Ketubah`
  structure, and every theorem in `Ketubah.Contract` is about it;
* **the words**: a `Nusach`, which turns each legal clause into text.

A `Nusach` must give wording for every `Clause`. Leave one out and Lean rejects the
definition ("missing cases"), so no text can quietly drop the lien or the kinyan.
On top of the clauses a nusach may add `extras`: vows, poetry, a Lieberman clause.
They are printed, but they are not part of the deal.

Built in:
* `Nusach.ashkenazi`: the standard Ashkenazi text, in Aramaic.
* `Nusach.ashkenaziEnglish`: an English rendering of the same text.

See `Templates/AlternateText.lean` to write your own.
-/

namespace Halacha

/-- The parts of a ketubah that carry legal weight, in the order they appear. -/
inductive Clause
  /-- The date and the place. -/
  | date
  /-- "Be my wife...": his obligations and the *ikar*. -/
  | proposal
  /-- She agreed and became his wife. -/
  | acceptance
  /-- The dowry (*nedunya*) and his matching addition (*tosefet*). -/
  | dowry
  /-- *Achrayut*: all his property is security, even the cloak on his shoulders. -/
  | lien
  /-- As binding as every ketubah; not an *asmachta*, not a mere form. -/
  | stringency
  /-- The *kinyan*, and "everything is valid and confirmed". -/
  | kinyan
  /-- The two witnesses' signatures. -/
  | witnesses
  deriving DecidableEq, Repr

/-- Every clause except the signatures, in order. -/
def Clause.body : List Clause :=
  [.date, .proposal, .acceptance, .dowry, .lien, .stringency, .kinyan]

structure Nusach where
  name : String
  /-- The title line. -/
  header : Ketubah → String
  /-- The words for each legal clause. Must cover all of them. -/
  clause : Clause → Ketubah → String
  /-- Anything else the couple wants written, printed after the legal clauses and
  before the signatures. Not part of the deal. -/
  extras : Ketubah → List String := fun _ => []

namespace Nusach

/-- The document, paragraph by paragraph: title, legal clauses, extras, signatures. -/
def paragraphs (n : Nusach) (k : Ketubah) : List String :=
  [n.header k] ++ Clause.body.map (n.clause · k) ++ n.extras k ++ [n.clause .witnesses k]

def render (n : Nusach) (k : Ketubah) : String :=
  String.intercalate "\n\n" (n.paragraphs k)

/-- Whatever the text, every legal clause is written in it. -/
theorem every_clause_is_written (n : Nusach) (k : Ketubah) (c : Clause) :
    n.clause c k ∈ n.paragraphs k := by
  cases c <;> simp [paragraphs, Clause.body]

/-- And whatever the extras, they come after the legal clauses, never instead of them. -/
theorem extras_do_not_replace_clauses (n : Nusach) (extras : Ketubah → List String)
    (k : Ketubah) (c : Clause) :
    ({ n with extras } : Nusach).clause c k ∈ ({ n with extras } : Nusach).paragraphs k :=
  every_clause_is_written _ k c

/-! ## The standard Ashkenazi text, in English -/

private def amount (n : Nat) : String := toString n

/-- "in Teaneck, which is on the river Hackensack" -/
def placeEn (k : Ketubah) : String :=
  match k.river with
  | some r => k.city ++ ", which is on the river " ++ r
  | none   => k.city

/-- "the 10th day of the month of Sivan", "the 30th day of the month of Nisan, which
is Rosh Chodesh Iyar" -/
def dayOfMonthEn (d : HebrewDate) : String :=
  "the " ++ ordinalSuffix d.day ++ " day of the month of " ++ d.month.name ++
    match d.roshChodeshOf with
    | some m => ", which is Rosh Chodesh " ++ m.name
    | none   => ""

/-- A betulah's 200 is "the bride-price of your maidenhood", due "by Torah law"
(*mid'oraita*); everyone else's is due by rabbinic law. -/
def ikarEn (k : Ketubah) : String :=
  match k.brideStatus with
  | .betulah => "the bride-price of your maidenhood, " ++ amount k.ikar ++
      " silver zuz, which is due to you by Torah law"
  | _ => amount k.ikar ++ " silver zuz, which is due to you by rabbinic law"

def ashkenaziEnglish : Nusach where
  name := "Standard Ashkenazi (English rendering)"
  header k := if k.isReplacement then "KETUBAH D'IRKESA (replacing a lost ketubah)"
              else "KETUBAH"
  clause c k := match c with
    | .date =>
      "On the " ++ k.date.weekday.ordinal ++ " day of the week, " ++ dayOfMonthEn k.date ++
        ", in the year " ++ toString k.date.year ++
        " since the creation of the world, as we count it here in " ++ placeEn k ++ ":"
    | .proposal =>
      "the groom " ++ k.groom.fullName ++ " said to this " ++ k.brideStatus.title ++ ", " ++
        k.bride.fullName ++ ": \"Be my wife according to the law of Moses and Israel. " ++
        "I will work for you, honor, feed and support you, as Jewish husbands do, who " ++
        "work for, honor, feed and support their wives faithfully. I give you " ++
        ikarEn k ++ ", and your food, clothing and needs, and I will live with you as " ++
        "husband and wife, as is the way of the world.\""
    | .acceptance =>
      "And " ++ k.bride.fullName ++ ", this " ++ k.brideStatus.title ++
        ", agreed and became his wife."
    | .dowry =>
      "The dowry she brought from her father's house, in silver, gold, jewelry, " ++
        "clothing, household items and bedding, the groom accepted as " ++
        amount k.nedunya ++ " silver zekukim, and the groom chose to add from his own " ++
        "another " ++ amount k.tosefetNedunya ++ " silver zekukim, for a total of " ++
        amount (k.nedunya + k.tosefetNedunya) ++ " zekukim of pure silver" ++
        (if k.tosefetKetubah = 0 then "." else
          ", and a further " ++ amount k.tosefetKetubah ++ " zuz.")
    | .lien =>
      "And thus said the groom: \"The responsibility for this ketubah, this dowry and " ++
        "this addition, I take on myself and my heirs after me, to be paid from all my " ++
        "best property under the heavens, which I have now or will acquire: land and " ++
        "movables alike. All of it is a guarantee to pay this ketubah, this dowry and " ++
        "this addition, even from the cloak on my shoulders, during my life and after " ++
        "my life, from this day and forever.\""
    | .stringency =>
      "The groom took on himself the full weight of this ketubah, as is done for all " ++
        "ketubot of the daughters of Israel by the decree of our Sages, not as an " ++
        "asmachta and not as a mere form of documents."
    | .kinyan =>
      "And we made a kinyan from " ++ k.groom.fullName ++ ", the groom, to " ++
        k.bride.fullName ++ ", this " ++ k.brideStatus.title ++ ", on everything " ++
        "written above, with an object fit for acquiring. " ++
        "And everything is valid and confirmed."
    | .witnesses =>
      "Witness: " ++ k.witnesses.1.fullName ++ "\nWitness: " ++ k.witnesses.2.fullName

/-! ## The standard Ashkenazi text, in Aramaic (unvocalized) -/

/-- "בטינעק דיתבא על נהר האקענסאק" -/
def placeAramaic (k : Ketubah) : String :=
  let city := if k.cityHebrew = "" then k.city else k.cityHebrew
  match k.riverHebrew with
  | some r => city ++ " דיתבא על נהר " ++ r
  | none   => city

def ikarAramaic (k : Ketubah) : String :=
  match k.brideStatus with
  | .betulah => "מהר בתוליכי כסף זוזי מאתן דחזי ליכי מדאורייתא"
  | _ => "כסף זוזי " ++ (if k.ikar = 200 then "מאתן" else "מאה") ++ " דחזי ליכי מדרבנן"

def ashkenazi : Nusach where
  name := "Standard Ashkenazi (Aramaic)"
  header k := if k.isReplacement then "כתובה דאירכסא" else "כתובה"
  clause c k := match c with
    | .date =>
      k.date.aramaic ++ " למנין שאנו מונין כאן ב" ++ placeAramaic k
    | .proposal =>
      "איך " ++ k.groom.aramaicName ++ " חתנא אמר לה להדא " ++ k.brideStatus.aramaicTitle ++
        " " ++ k.bride.aramaicName ++
        " הוי לי לאנתו כדת משה וישראל ואנא אפלח ואוקיר ואיזון ואפרנס יתיכי ליכי" ++
        " כהלכות גוברין יהודאין דפלחין ומוקרין וזנין ומפרנסין לנשיהון בקושטא" ++
        " ויהיבנא ליכי " ++ ikarAramaic k ++
        " ומזוניכי וכסותיכי וסיפוקיכי ומיעל לותיכי כאורח כל ארעא"
    | .acceptance =>
      "וצביאת מרת " ++ k.bride.hebName ++ " " ++ k.brideStatus.aramaicTitle ++
        " דא והות ליה לאנתו"
    | .dowry =>
      let num := Hebrew.numberWords .masc
      let g := k.groom.hebName
      "ודין נדוניא דהנעלת ליה מבי אבוה בין בכסף בין בזהב בין בתכשיטין במאני דלבושא" ++
        " בשמושי דירה ובשמושא דערסא הכל קבל עליו " ++ g ++ " חתן דנן ב" ++
        num k.nedunya ++ " זקוקים כסף צרוף וצבי " ++ g ++
        " חתן דנן והוסיף לה מן דיליה עוד " ++ num k.tosefetNedunya ++
        " זקוקים כסף צרוף אחרים כנגדן סך הכל " ++ num (k.nedunya + k.tosefetNedunya) ++
        " זקוקים כסף צרוף" ++
        (if k.tosefetKetubah = 0 then "" else
          " ועוד הוסיף לה " ++ num k.tosefetKetubah ++ " זוזי כסף")
    | .lien =>
      "וכך אמר " ++ k.groom.hebName ++ " חתן דנן אחריות שטר כתובתא דא נדוניא דין" ++
        " ותוספתא דא קבלית עלי ועל ירתי בתראי להתפרע מכל שפר ארג נכסין וקנינין דאית לי" ++
        " תחות כל שמיא דקנאי ודעתיד אנא למקנא נכסין דאית להון אחריות ודלית להון אחריות" ++
        " כלהון יהון אחראין וערבאין לפרוע מנהון שטר כתובתא דא נדוניא דין ותוספתא דא" ++
        " מנאי ואפילו מן גלימא דעל כתפאי בחיי ובתר חיי מן יומא דנן ולעלם"
    | .stringency =>
      "ואחריות וחומר שטר כתובתא דא נדוניא דין ותוספתא דא קבל עליו " ++ k.groom.hebName ++
        " חתן דנן כחומר כל שטרי כתובות ותוספתות דנהגין בבנת ישראל העשויין כתיקון" ++
        " חכמינו זכרונם לברכה דלא כאסמכתא ודלא כטופסי דשטרי"
    | .kinyan =>
      "וקנינא מן " ++ k.groom.aramaicName ++ " חתן דנן למרת " ++ k.bride.aramaicName ++
        " " ++ k.brideStatus.aramaicTitle ++ " דא על כל מה דכתוב ומפורש לעיל" ++
        " במנא דכשר למקנא ביה והכל שריר וקים"
    | .witnesses =>
      k.witnesses.1.hebrewSignature ++ " עד\n" ++ k.witnesses.2.hebrewSignature ++ " עד"

end Nusach

/-- The ketubah in English (standard Ashkenazi text). -/
def Ketubah.render (k : Ketubah) : String := Nusach.ashkenaziEnglish.render k

/-- The ketubah in the original Aramaic (standard Ashkenazi text). -/
def Ketubah.renderAramaic (k : Ketubah) : String := Nusach.ashkenazi.render k

end Halacha
