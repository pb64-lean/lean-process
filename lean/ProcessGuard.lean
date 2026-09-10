module

public import ProcessGuard.App

public section

/-! The entrypoint for the process guard executable. -/

def main (arguments : List String) : IO UInt32 :=
  ProcessGuard.run arguments
