import Ketubah

/-!
# Template: your own ketubah text

Many couples today want different words: a modern English text, added vows, an
egalitarian frame, a Lieberman clause. This template shows how, in three steps.
Copy this file, fill in the `TODO`s, and run

    lake env lean Templates/AlternateText.lean

(or add it to `lakefile.toml` and use `lake build`).

**What you can change, and what you can't.** A `Nusach` is only the *words*. The
deal itself (the amounts, the lien, the kinyan, who may sign) is the `Ketubah`
structure, and every theorem in `Ketubah/Contract.lean` is about that. So:

* you choose how each clause is worded, and you can add anything you like as `extras`;
* you can't leave a legal clause out. If your text has no wording for, say, the lien,
  Lean stops with `Missing cases: Clause.lien`.

Whether your words still make a kosher ketubah is a question for your mesader
kiddushin, not for Lean. Lean only checks that nothing was dropped.
-/

open Halacha

namespace MyKetubah

/-! ## Step 1: the couple, the witnesses, the date

TODO: replace the placeholders. Ploni and Plonit are the traditional "so-and-so". -/

def groom : Person where
  id := 1; gender := .male
  name := "Ploni"; fatherName := "Avraham"
  hebrewName := "פלוני"; hebrewFatherName := "אברהם"

def bride : Person where
  id := 2; gender := .female
  name := "Plonit"; fatherName := "Yitzchak"
  hebrewName := "פלונית"; hebrewFatherName := "יצחק"

def witness1 : Person where
  id := 3; gender := .male
  name := "Eldad"; fatherName := "Yishai"
  hebrewName := "אלדד"; hebrewFatherName := "ישי"

def witness2 : Person where
  id := 4; gender := .male
  name := "Medad"; fatherName := "Yonah"
  hebrewName := "מידד"; hebrewFatherName := "יונה"

/-- TODO: list everyone related to whom, by id (parents, siblings, in-laws...).
Witnesses may not be related to each other or to the couple. -/
def relatives : List (Nat × Nat) := []

def community : Community where
  related a b := relatives.any fun (x, y) => (x == a.id && y == b.id) || (x == b.id && y == a.id)
  kosherWitness p := p.gender == Gender.male && p.isJewish

def ketubah : Ketubah where
  -- TODO: the date. Write the weekday as it really is; Lean trusts you, like the sofer.
  date := { day := 15, month := .av, year := 5787, weekday := .revii }  -- Tu B'Av
  city := "Jerusalem"
  cityHebrew := "ירושלים"
  groom := groom
  bride := bride
  brideStatus := .betulah
  nedunya := 100
  tosefetNedunya := 100
  witnesses := (witness1, witness2)
  kinyanSudar := true

-- If this line fails, something above is wrong: a relative as a witness, a date with
-- no weddings, a month that doesn't exist that year...
example : ketubah.isValid community = true := by decide

/-! ## Step 2 (the easy way): keep the traditional text, add your own

Take a built-in nusach and add `extras`. They're printed after the legal clauses
and before the signatures. -/

/-- In the spirit of the Conservative movement's Lieberman clause: both agree to go to
a beit din if the marriage ends, so neither can be left an *agunah*.
TODO: if you want this, use the official wording your rabbi gives you. -/
def liebermanStyleClause (k : Ketubah) : String :=
  k.groom.fullName ++ " and " ++ k.bride.fullName ++ " agree that if either of them " ++
    "ever seeks to end this marriage, both will appear, when either asks, before a " ++
    "beit din they recognize, and will follow its guidance, so that each of them can " ++
    "go on to live according to Jewish law."

def traditionalPlus : Nusach :=
  { Nusach.ashkenaziEnglish with
    name := "Ashkenazi (English) with a Lieberman-style clause"
    extras := fun k => [liebermanStyleClause k] }

/-! ## Step 3 (your own words): write every clause yourself

TODO: rewrite any of these. Each `| .clause =>` line must stay; Lean will tell you
if one is missing. `k` is the ketubah from step 1, so use `k.groom.fullName`,
`k.ikar`, `k.date`, and so on, instead of typing names and numbers by hand. -/

def modern : Nusach where
  name := "Modern English"
  header _ := "KETUBAH"
  clause c k := match c with
    | .date =>
      "On the " ++ k.date.weekday.ordinal ++ " day of the week, " ++
        Nusach.dayOfMonthEn k.date ++ ", in the year " ++ toString k.date.year ++
        ", here in " ++ Nusach.placeEn k ++ ":"
    | .proposal =>
      k.groom.fullName ++ " said to " ++ k.bride.fullName ++ ": \"Be my wife according " ++
        "to the law of Moses and Israel. I will cherish you, honor you, provide for you " ++
        "and support you, as Jewish husbands have faithfully done in every generation. " ++
        "I set aside for you " ++ toString k.ikar ++ " silver zuz, as is your due, and I " ++
        "will provide your food, your clothing and your needs, and love you as husband " ++
        "and wife.\""
    | .acceptance =>
      k.bride.fullName ++ " said yes, and became his wife."
    | .dowry =>
      "She brings to their home " ++ toString k.nedunya ++ " zekukim of silver, and " ++
        k.groom.name ++ " adds " ++ toString k.tosefetNedunya ++ " of his own: " ++
        toString (k.nedunya + k.tosefetNedunya) ++ " in all."
    | .lien =>
      k.groom.name ++ " guarantees all of this with everything he owns and everything " ++
        "he will own, down to the coat on his back, in his lifetime and after it."
    | .stringency =>
      "This is a real and binding promise, as strong as every ketubah written for the " ++
        "daughters of Israel, and not a mere formality."
    | .kinyan =>
      k.groom.name ++ " confirmed all of this with a kinyan, taking hold of an object " ++
        "before the witnesses. Everything here is valid and binding."
    | .witnesses =>
      "Witness: " ++ k.witnesses.1.fullName ++ "\nWitness: " ++ k.witnesses.2.fullName
  extras k :=
    [ -- TODO: your own words, or delete this.
      k.groom.name ++ " and " ++ k.bride.name ++ " promise each other to build a home of " ++
        "kindness, learning and peace, open to guests, and a faithful house in Israel.",
      liebermanStyleClause k ]

-- Whatever you wrote, every legal clause is in it:
example (c : Clause) : modern.clause c ketubah ∈ modern.paragraphs ketubah :=
  Nusach.every_clause_is_written modern ketubah c

/-! ## Print it

The Aramaic is the legal original; print it alongside your text. -/

#eval IO.println (modern.render ketubah)

end MyKetubah
