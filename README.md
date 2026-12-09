# ketubah-lean

The Jewish marriage contract (ketubah), formalized in Lean 4. With an optional
module for the tanaim (engagement conditions).

```
Ketubah/Basic.lean      people, money, bride status, Hebrew dates, witnesses
Ketubah/Hebrew.lean     numbers in words, the date formula, names in the Aramaic text
Ketubah/Contract.lean   the ketubah: amounts, obligations, lien, payout, the text
Ketubah/Tanaim.lean     OPTIONAL: the tanaim (import Ketubah.Tanaim to use it)
Examples/Wedding.lean   a fictional couple, with tanaim, ketubah, and things that fail
```

`import Ketubah` gives you only the ketubah. Add `import Ketubah.Tanaim` for the tanaim.

## What is proved

Ketubah:
- `BrideStatus.ikar_bounds`: every bride gets between 100 and 200 zuz base (Mishnah Ketubot 1:2).
- `Ketubah.even_the_cloak`: the lien reaches all his property, "even the cloak on my shoulders".
- `Ketubah.not_an_asmachta`: it is a real obligation, not an empty promise.
- `Ketubah.tnaei_beit_din_unconditional`: the court's conditions (medical care, ransom, burial,
  widow's support, ...) are the same in every ketubah, written or not.
- `Ketubah.valid_not_on_shabbat`: a valid ketubah is never dated Shabbat.
- `Ketubah.not_even_one_hour`: no ketubah, no living together (R. Meir, Ketubot 57a).
- `Ketubah.dIrkesa_same_amount`: a replacement for a lost ketubah is worth the same.
- `Ketubah.get_pays_at_least_maneh`: a divorce always pays at least 100 zuz.
- `Ketubah.forfeiture_never_helps`: bad conduct can only lower what she collects.

Tanaim:
- `Tanaim.customaryKnas_le_dowry`: the customary penalty (half the dowry) is at most the dowry.
- `Tanaim.no_breakup_no_knas`, `Tanaim.innocent_side_pays_nothing`.
- `Tanaim.toKetubah_keeps_dowry`: the dowry promised is the dowry in the ketubah.
- `Tanaim.fulfilled_by_own_ketubah`: marry on the agreed date and the tanaim are fulfilled.
- `Tanaim.gra`: breaking an engagement is worse than divorce (attributed to the Vilna Gaon).

The example file checks a real-looking wedding by `decide`, shows that brothers as
witnesses, the groom's father as a witness, Shabbat and Tisha B'Av all fail, and
prints the full ketubah text in Aramaic and English.

There is no `sorry` anywhere. The theorems use only Lean's standard axioms
(`propext`, `Quot.sound`, `Classical.choice`); several use none at all. CI checks
every proof on each push.

## Which ketubah text

There is no single ketubah text. This project follows the **standard Ashkenazi
(Orthodox) text**, the one most Orthodox ketubot in the US and Israel are written
from. Our reference copy is the Kehot text on Chabad.org, which gives the Aramaic with
an English translation:

> [Ketubah Text](https://www.chabad.org/library/article_cdo/aid/532557/jewish/Ketubah.htm),
> Kehot Publication Society, via Chabad.org

Read the two side by side: `Ketubah.renderAramaic` produces the Aramaic and
`Ketubah.render` an English rendering, both in `Ketubah/Contract.lean`. You can tell
this text by its fixed sums: a dowry of 100 *zekukim* of pure silver, matched by the
groom with another 100, "a total of 200 zekukim", on top of the 200 zuz *ikar*.

Where our output depends on the bride's status (widow, divorcee, convert), it uses the
usual substitutions: *armalta* / *metarakhta* / *giyorta* in place of *betulta*, a
*maneh* (100 zuz) in place of 200, and "by rabbinic law" in place of "by Torah law".
Real communities differ in these details; check with your mesader kiddushin.

Other texts you may meet, **not** modeled here:
- **Sephardi / Edot HaMizrach** texts: different structure, amounts in real currency,
  often extra clauses (e.g. not taking a second wife). Each community (Moroccan,
  Syrian, Yemenite, ...) has its own nusach.
- **Conservative / Masorti**: the Ashkenazi text plus the *Lieberman clause*, in which
  both sides agree to go to a beit din if the marriage ends.
- **Reform, egalitarian and humanist** texts: rewritten from scratch; usually not
  legal documents in the halachic sense.
- The **halachic prenup** (e.g. the RCA / Beth Din of America agreement) is a separate
  document signed alongside the ketubah, not part of its text.

## Install and run

On macOS or Linux:

```
git clone https://github.com/SoferAi/lean-ketubah.git
cd lean-ketubah
./run.sh
```

It installs Lean if needed (it asks first), builds everything, checks every proof,
and prints the example ketubah.

Already have Lean? Then:

```
lake build                  # check all proofs
lake exe ketubah            # print the example ketubah, Aramaic then English
lake exe ketubah aramaic    # Aramaic only
lake exe ketubah english    # English only
```

On Windows: install elan (https://github.com/leanprover/elan), then run the two
`lake` commands above in the project folder.

The Lean version is pinned in `lean-toolchain` (currently `v4.36.0`). elan reads that
file and installs exactly that version, so everyone, CI included, checks the proofs
with the same Lean. To upgrade, change the version there and run `lake build`.

No dependencies: no Mathlib, just Lean core. A clean build takes a few seconds once
Lean is downloaded.

## Simplifications

Plenty. Weekdays are written by hand (we trust the sofer). Sefirah customs are not
modeled. The Aramaic is unvocalized, and Rosh Chodesh dates ("which is Rosh Chodesh
...") are not written out. The groom's extra *tosefet ketubah* in zuz is not part
of the Ashkenazi text; we print it only when it is non-zero. "Kosher witness" and "related" are inputs, not definitions. The value of a
zakuk is a parameter. Forfeiture is one rule, not three chapters of Talmud.
This is a joke with proofs, not a psak. Ask your rabbi.

## License

Apache License 2.0, see `LICENSE`. Same license as Lean and Mathlib.
The traditional ketubah and tanaim texts are centuries old and in the public domain;
the license covers this code and this English rendering.
