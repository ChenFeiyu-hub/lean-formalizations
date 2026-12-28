import Reversals.Survey
import Reversals.Values

/-! # Optional runtime recomputation

The decision procedure is connected to the paper by Runtime.correct.
Running the executable does not add a declaration to the proof library.
-/

open Reversals Reversals.Examples

/-- Keep the degree as a runtime argument. Otherwise the compiler can
lift the entire census to a closed value initialized before main, even
on the default path that checks only the three small tables. -/
@[noinline] private def emitCensus (degree : Nat) : IO UInt32 := do
  IO.eprintln s!"Computing all triples in degree {degree} and checking the adjacent comparisons."
  (← IO.getStderr).flush
  let rows := Runtime.input degree
  unless Runtime.checkCells rows && Runtime.checkChanges rows do
    IO.eprintln "FAILED in the cell counts or the adjacent scan"
    return 1
  for (t,value) in rows do
    IO.println s!"{t.i},{t.j},{t.l},{value}"
  return 0

def main (args : List String) : IO UInt32 := do
  if args == ["--census"] then
    return ← emitCensus 211
  let short := [(25,rows25),(41,rows41),(59,rows59)]
  let all := short ++ [(211,rows211),(639,rows639)]
  let choices ← match args with
    | [] => pure short
    | ["--all"] => pure all
    | [arg] => pure (all.filter fun p => toString p.1 == arg)
    | _ => pure []
  if choices.isEmpty then
    IO.eprintln "Use lake exe recheck [--all | --census | 25 | 41 | 59 | 211 | 639]"
    return 2
  for (n,rows) in choices do
    let start ← IO.monoMsNow
    IO.println s!"Recomputing degree {n}, {rows.length} rows"
    (← IO.getStdout).flush
    unless Runtime.check n rows do
      IO.eprintln s!"FAILED in degree {n}"
      return 1
    let stop ← IO.monoMsNow
    IO.println s!"Degree {n} OK in {stop-start} ms"
    (← IO.getStdout).flush
  IO.println "Runtime comparison completed. See Audit.lean for the proof audit."
  return 0
