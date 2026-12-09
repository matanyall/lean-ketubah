import Examples.Wedding
import Templates.AlternateText

/-- `lake exe ketubah` prints the example ketubah in Aramaic and in English.
`lake exe ketubah aramaic` or `lake exe ketubah english` prints just one, and
`lake exe ketubah alternate` prints the template's modern text. -/
def main (args : List String) : IO Unit :=
  let k := Example.ourKetubah
  match args with
  | ["aramaic"]   => IO.println k.renderAramaic
  | ["english"]   => IO.println k.render
  | ["alternate"] => IO.println (MyKetubah.modern.render MyKetubah.ketubah)
  | _ => IO.println (k.renderAramaic ++ "\n\n" ++ "─".pushn '─' 39 ++ "\n\n" ++ k.render)
