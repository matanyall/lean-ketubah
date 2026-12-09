import Ketubah.Hebrew

/-!
# Ketubah.Contract

The ketubah: the marriage contract, following the standard Aramaic text.

Main results:
* `Ketubah.even_the_cloak`: the lien reaches all his property, even the cloak on his shoulders.
* `Ketubah.not_even_one_hour`: no ketubah, no living together.
* `Ketubah.tnaei_beit_din_unconditional`: the court's conditions apply to every ketubah,
  written or not.
* `Ketubah.forfeiture_never_helps`: bad conduct can only lower her payout.
* `Ketubah.dIrkesa_same_amount`: a replacement ketubah is worth exactly the same.
-/

namespace Halacha

/-- What the groom promises in the text: "I will work for you, honor, feed and support
you, as Jewish husbands do...", plus food, clothing, needs and conjugal rights. -/
inductive HusbandObligation
  | pelach   -- "I will work for you"
  | okir     -- "I will honor you"
  | ezun     -- "I will feed you"
  | afarnes  -- "I will support you"
  | mezonot  -- your food
  | kesut    -- your clothing
  | sipukim  -- your needs
  | onah     -- "and to go in to you, as is the way of the world"
  deriving DecidableEq, Repr

def HusbandObligation.all : List HusbandObligation :=
  [.pelach, .okir, .ezun, .afarnes, .mezonot, .kesut, .sipukim, .onah]

/-- *Tnaei beit din*: conditions the rabbis attached to every marriage
(Mishnah Ketubot 4:7-12). They bind him even if the scribe forgot to write them. -/
inductive TnaiBeitDin
  | refuah             -- he pays for her medical care
  | pidyonShvuyah      -- he ransoms her if she is taken captive
  | kevurah            -- he pays for her burial
  | mezonotAlmanah     -- as a widow she is fed from his estate
  | dirahAlmanah       -- as a widow she may keep living in his house
  | bnanNukvan         -- daughters are supported from his estate until betrothed
  | ketubatBninDikrin  -- her sons inherit her ketubah, on top of their normal share
  deriving DecidableEq, Repr

def TnaiBeitDin.all : List TnaiBeitDin :=
  [.refuah, .pidyonShvuyah, .kevurah, .mezonotAlmanah, .dirahAlmanah,
   .bnanNukvan, .ketubatBninDikrin]

/-- Kinds of property the ketubah has a lien on. -/
inductive PropertyKind
  /-- *nechasin d'it lehon acharayut*: land ("property with a guarantee"). -/
  | land
  /-- *d'leit lehon acharayut*: movables. -/
  | movables
  /-- *d'ana atid lemiknei*: things he will buy later. -/
  | futureAcquisitions
  /-- *afilu min glima d'al katfai*: "even the cloak on my shoulders". -/
  | cloakOnHisShoulders
  deriving DecidableEq, Repr

structure Ketubah where
  date : HebrewDate
  city : String
  /-- Many ketubot name the river the city sits on, to identify the place. -/
  river : Option String := none
  /-- The city as written in the Aramaic text (e.g. "טינעק"). Defaults to `city`. -/
  cityHebrew : String := ""
  /-- The river as written in the Aramaic text. -/
  riverHebrew : Option String := none
  groom : Person
  bride : Person
  brideStatus : BrideStatus
  /-- *Nedunya*: the dowry she brings "from her father's house", in zekukim. -/
  nedunya : Nat
  /-- *Tosefet nedunya*: what the groom adds to match it. Customarily equal to the dowry. -/
  tosefetNedunya : Nat
  /-- *Tosefet ketubah*: any extra the groom chooses to add, in zuzim. -/
  tosefetKetubah : Nat := 0
  witnesses : Person × Person
  /-- The *kinyan sudar*: the groom took hold of an object from the rabbi/witnesses. -/
  kinyanSudar : Bool
  /-- A *ketubah d'irkesa*: written to replace a lost one. -/
  isReplacement : Bool := false

namespace Ketubah

/-- The base amount, set by her status. -/
def ikar (k : Ketubah) : Nat := k.brideStatus.ikar

/-- The full amount owed, in zuzim. `rate` = zuzim per zakuk. -/
def total (rate : Nat) (k : Ketubah) : Nat :=
  k.ikar + k.tosefetKetubah + rate * (k.nedunya + k.tosefetNedunya)

/-- What she gets back if she loses the ketubah itself: what she brought in. -/
def dowryReturn (rate : Nat) (k : Ketubah) : Nat :=
  rate * k.nedunya

/-- The groom matched the dowry, as is customary. -/
def tosefetIsCustomary (k : Ketubah) : Bool := k.tosefetNedunya == k.nedunya

/-- Which property the ketubah can be collected from. All of it. -/
def liableProperty (_ : Ketubah) : PropertyKind → Bool := fun _ => true

/-- "...even from the cloak on my shoulders, in my life and after my life." -/
theorem even_the_cloak (k : Ketubah) : k.liableProperty .cloakOnHisShoulders = true := rfl

/-- "...not as an *asmachta* and not as a mere form of documents."
An asmachta is a promise made without real intent to pay, which a court will not
enforce. The ketubah is never one. -/
def isAsmachta (_ : Ketubah) : Bool := false

theorem not_an_asmachta (k : Ketubah) : k.isAsmachta = false := rfl

/-- The court's conditions do not depend on what was written. -/
def tnaeiBeitDin (_ : Ketubah) : List TnaiBeitDin := TnaiBeitDin.all

theorem tnaei_beit_din_unconditional (k₁ k₂ : Ketubah) :
    k₁.tnaeiBeitDin = k₂.tnaeiBeitDin := rfl

/-- His obligations also do not depend on the amounts. -/
def obligations (_ : Ketubah) : List HusbandObligation := HusbandObligation.all

/-- Is the document kosher? -/
def isValid (c : Community) (k : Ketubah) : Bool :=
  k.groom.gender == Gender.male && k.bride.gender == Gender.female &&
  k.groom.isJewish && k.bride.isJewish &&
  !k.date.isForbiddenForWedding &&
  k.kinyanSudar &&
  witnessesOk c k.witnesses [k.groom, k.bride]

theorem valid_not_on_shabbat {c : Community} {k : Ketubah} (hv : k.isValid c = true) :
    k.date.weekday ≠ .shabbat := by
  intro h
  have hf := HebrewDate.no_weddings_on_shabbat k.date h
  simp [isValid, hf] at hv

/-! ## Living together

Rabbi Meir (Ketubot 57a), followed in practice: a man may not live with his wife
for even one hour without a ketubah. -/

def mayLiveTogether (k : Option Ketubah) : Bool := k.isSome

theorem not_even_one_hour : mayLiveTogether none = false := rfl

/-- If the ketubah is lost, write a replacement (*ketubah d'irkesa*) right away. -/
def dIrkesa (k : Ketubah) : Ketubah := { k with isReplacement := true }

theorem dIrkesa_same_amount (rate : Nat) (k : Ketubah) :
    k.dIrkesa.total rate = k.total rate := rfl

theorem lost_ketubah_fixed (k : Ketubah) : mayLiveTogether (some k.dIrkesa) = true := rfl

/-! ## When the marriage ends -/

inductive EndOfMarriage
  | get             -- divorce, by a get
  | deathOfHusband
  | deathOfWife
  deriving DecidableEq, Repr

/-- Her conduct during the marriage (heavily simplified; each case is a sugya). -/
inductive Conduct
  | fine
  /-- *Overet al dat*: knowingly breaks Jewish law or custom (Mishnah Ketubot 7:6). -/
  | overetAlDat
  /-- *Moredet*: the "rebellious wife" (Ketubot 63a-64a). -/
  | moredet
  deriving DecidableEq, Repr

/-- What she (or, after his death, she from his estate) collects.
* She dies first: nothing to her. He inherits her; her sons get the ketubah
  later through *ketubat bnin dikrin*.
* Otherwise she gets the full ketubah, or only what she brought in if she forfeited. -/
def payoutToWife (rate : Nat) (k : Ketubah) : EndOfMarriage → Conduct → Nat
  | .deathOfWife,    _     => 0
  | .get,            .fine => k.total rate
  | .deathOfHusband, .fine => k.total rate
  | .get,            _     => k.dowryReturn rate
  | .deathOfHusband, _     => k.dowryReturn rate

theorem dowryReturn_le_total (rate : Nat) (k : Ketubah) :
    k.dowryReturn rate ≤ k.total rate := by
  unfold dowryReturn total
  rw [Nat.mul_add]
  generalize rate * k.nedunya = a
  generalize rate * k.tosefetNedunya = b
  omega

/-- On a divorce with no forfeiture she always gets at least the ikar. -/
theorem get_pays_at_least_ikar (rate : Nat) (k : Ketubah) :
    k.ikar ≤ k.payoutToWife rate .get .fine := by
  show k.ikar ≤ k.ikar + k.tosefetKetubah + rate * (k.nedunya + k.tosefetNedunya)
  generalize rate * (k.nedunya + k.tosefetNedunya) = a
  omega

/-- ...which means at least 100 zuz, whoever she is. -/
theorem get_pays_at_least_maneh (rate : Nat) (k : Ketubah) :
    100 ≤ k.payoutToWife rate .get .fine :=
  Nat.le_trans (BrideStatus.ikar_bounds k.brideStatus).1 (get_pays_at_least_ikar rate k)

theorem forfeiture_never_helps (rate : Nat) (k : Ketubah) (e : EndOfMarriage) (c : Conduct) :
    k.payoutToWife rate e c ≤ k.payoutToWife rate e .fine := by
  cases e <;> cases c <;>
    first
    | exact Nat.le_refl _
    | exact dowryReturn_le_total rate k

/-! ## The text

Both renderings follow the standard Ashkenazi text (see the README for the source).
The text states the dowry total in zekukim only; the ikar is stated separately, and
the combined value in zuz (`Ketubah.total`) is ours, not the document's. -/

private def amountWords (n : Nat) : String := toString n

/-- The ikar clause. A betulah's 200 is "the bride-price of your maidenhood", due
"by Torah law" (*mid'oraita*); everyone else's is due by rabbinic law. -/
private def ikarClauseEn (k : Ketubah) : String :=
  match k.brideStatus with
  | .betulah => "the bride-price of your maidenhood, " ++ amountWords k.ikar ++
      " silver zuz, which is due to you by Torah law"
  | _ => amountWords k.ikar ++ " silver zuz, which is due to you by rabbinic law"

/-- Render the ketubah in English, following the traditional Aramaic text. -/
def render (k : Ketubah) : String :=
  let g := k.groom.fullName
  let b := k.bride.fullName
  let t := k.brideStatus.title
  let place := match k.river with
    | some r => k.city ++ ", which is on the river " ++ r
    | none   => k.city
  let header := if k.isReplacement then "KETUBAH D'IRKESA (replacing a lost ketubah)" else "KETUBAH"
  String.intercalate "\n\n" [
    header,
    "On the " ++ k.date.weekday.ordinal ++ " day of the week, the " ++ toString k.date.day ++
      " day of the month of " ++ k.date.month.name ++ ", in the year " ++ toString k.date.year ++
      " since the creation of the world, as we count it here in " ++ place ++ ":",
    "the groom " ++ g ++ " said to this " ++ t ++ ", " ++ b ++ ": \"Be my wife according " ++
      "to the law of Moses and Israel. I will work for you, honor, feed and support you, " ++
      "as Jewish husbands do, who work for, honor, feed and support their wives faithfully. " ++
      "I give you " ++ ikarClauseEn k ++ ", and your food, " ++
      "clothing and needs, and I will live with you as husband and wife, " ++
      "as is the way of the world.\"",
    "And " ++ b ++ ", this " ++ t ++ ", agreed and became his wife.",
    "The dowry she brought from her father's house, in silver, gold, jewelry, clothing, " ++
      "household items and bedding, the groom accepted as " ++ amountWords k.nedunya ++
      " silver zekukim, and the groom chose to add from his own another " ++
      amountWords k.tosefetNedunya ++ " silver zekukim, " ++
      "for a total of " ++ amountWords (k.nedunya + k.tosefetNedunya) ++
      " zekukim of pure silver" ++
      (if k.tosefetKetubah = 0 then "." else
        ", and a further " ++ amountWords k.tosefetKetubah ++ " zuz."),
    "And thus said the groom: \"The responsibility for this ketubah, this dowry and this " ++
      "addition, I take on myself and my heirs after me, to be paid from all my best property " ++
      "under the heavens, which I have now or will acquire: land and movables alike. " ++
      "All of it is a guarantee to pay this ketubah, this dowry and this addition, " ++
      "even from the cloak on my shoulders, during my life and after my life, " ++
      "from this day and forever.\"",
    "The groom took on himself the full weight of this ketubah, as is done for all ketubot " ++
      "of the daughters of Israel by the decree of our Sages, not as an asmachta " ++
      "and not as a mere form of documents.",
    "And we made a kinyan from " ++ g ++ ", the groom, to " ++ b ++ ", this " ++ t ++
      ", on everything written above, with an object fit for acquiring. " ++
      "And everything is valid and confirmed.",
    "Witness: " ++ k.witnesses.1.fullName ++ "\nWitness: " ++ k.witnesses.2.fullName
  ]

/-- Render the ketubah in the original Aramaic (standard Ashkenazi text, unvocalized).
Names come from `hebrewName` / `hebrewFatherName`, the place from `cityHebrew` /
`riverHebrew`; each falls back to the English if not given. -/
def renderAramaic (k : Ketubah) : String :=
  let g := k.groom.hebName
  let gFull := k.groom.aramaicName
  let b := k.bride.hebName
  let bFull := k.bride.aramaicName
  let t := k.brideStatus.aramaicTitle
  let num := Hebrew.numberWords .masc
  let city := if k.cityHebrew = "" then k.city else k.cityHebrew
  let place := match k.riverHebrew with
    | some r => city ++ " דיתבא על נהר " ++ r
    | none   => city
  let ikar := match k.brideStatus with
    | .betulah => "מהר בתוליכי כסף זוזי מאתן דחזי ליכי מדאורייתא"
    | _ => "כסף זוזי " ++ (if k.ikar = 200 then "מאתן" else "מאה") ++ " דחזי ליכי מדרבנן"
  let header := if k.isReplacement then "כתובה דאירכסא" else "כתובה"
  String.intercalate "\n\n" [
    header,
    k.date.aramaic ++ " למנין שאנו מונין כאן ב" ++ place ++
      " איך " ++ gFull ++ " חתנא אמר לה להדא " ++ t ++ " " ++ bFull ++
      " הוי לי לאנתו כדת משה וישראל ואנא אפלח ואוקיר ואיזון ואפרנס יתיכי ליכי" ++
      " כהלכות גוברין יהודאין דפלחין ומוקרין וזנין ומפרנסין לנשיהון בקושטא" ++
      " ויהיבנא ליכי " ++ ikar ++
      " ומזוניכי וכסותיכי וסיפוקיכי ומיעל לותיכי כאורח כל ארעא" ++
      " וצביאת מרת " ++ b ++ " " ++ t ++ " דא והות ליה לאנתו",
    "ודין נדוניא דהנעלת ליה מבי אבוה בין בכסף בין בזהב בין בתכשיטין במאני דלבושא" ++
      " בשמושי דירה ובשמושא דערסא הכל קבל עליו " ++ g ++ " חתן דנן ב" ++ num k.nedunya ++
      " זקוקים כסף צרוף וצבי " ++ g ++ " חתן דנן והוסיף לה מן דיליה עוד " ++
      num k.tosefetNedunya ++ " זקוקים כסף צרוף אחרים כנגדן סך הכל " ++
      num (k.nedunya + k.tosefetNedunya) ++ " זקוקים כסף צרוף" ++
      (if k.tosefetKetubah = 0 then "" else
        " ועוד הוסיף לה " ++ num k.tosefetKetubah ++ " זוזי כסף"),
    "וכך אמר " ++ g ++ " חתן דנן אחריות שטר כתובתא דא נדוניא דין ותוספתא דא" ++
      " קבלית עלי ועל ירתי בתראי להתפרע מכל שפר ארג נכסין וקנינין דאית לי תחות כל שמיא" ++
      " דקנאי ודעתיד אנא למקנא נכסין דאית להון אחריות ודלית להון אחריות כלהון יהון" ++
      " אחראין וערבאין לפרוע מנהון שטר כתובתא דא נדוניא דין ותוספתא דא מנאי" ++
      " ואפילו מן גלימא דעל כתפאי בחיי ובתר חיי מן יומא דנן ולעלם",
    "ואחריות וחומר שטר כתובתא דא נדוניא דין ותוספתא דא קבל עליו " ++ g ++ " חתן דנן" ++
      " כחומר כל שטרי כתובות ותוספתות דנהגין בבנת ישראל העשויין כתיקון חכמינו זכרונם" ++
      " לברכה דלא כאסמכתא ודלא כטופסי דשטרי",
    "וקנינא מן " ++ gFull ++ " חתן דנן למרת " ++ bFull ++ " " ++ t ++ " דא" ++
      " על כל מה דכתוב ומפורש לעיל במנא דכשר למקנא ביה",
    "והכל שריר וקים",
    k.witnesses.1.hebrewSignature ++ " עד\n" ++ k.witnesses.2.hebrewSignature ++ " עד"
  ]

end Ketubah

end Halacha
