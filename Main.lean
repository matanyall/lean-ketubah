import Examples.Wedding

/-- `lake exe ketubah` prints the example ketubah. -/
def main : IO Unit :=
  IO.println (Example.ourKetubah.render 1)
