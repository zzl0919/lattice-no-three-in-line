import Lean.Elab.Tactic.BVDecide.Frontend.LRAT

namespace Grid.SlabUpper.Cert61

open Lean Elab Term Std.Sat Std.Tactic.BVDecide

/-- DIMACS variables are one-based, whereas Lean's CNF variables are zero-based. -/
def parseDIMACS (text : String) : CNF Nat :=
  ((text.splitOn "\n").drop 1).filterMap fun line =>
    if line.trim.isEmpty then none else
    some (((line.trim.splitOn " ").map String.toInt!).filterMap fun lit =>
      if lit = 0 then none else some (lit.natAbs-1, decide (lit > 0)))

elab "readSlabLRAT " filename:str : term => do
  let here : System.FilePath := ← getFileName
  let txt ← Lean.Elab.Tactic.BVDecide.Frontend.LratCert.ofFile
    (here.parent.getD "." / filename.getString) true
  return mkStrLit txt

def checked (cert : String) (cnf : CNF Nat) : Bool :=
  match LRAT.parseLRATProof cert.toUTF8 with
  | .ok data => LRAT.check data cnf
  | .error _ => false

theorem checked_sound (cert : String) (cnf : CNF Nat) (ok : checked cert cnf = true) :
    cnf.Unsat := by
  unfold checked at ok
  cases h : LRAT.parseLRATProof cert.toUTF8 with
  | error _ => simp [h] at ok
  | ok data =>
    simp [h] at ok
    exact LRAT.check_sound data cnf ok

end Grid.SlabUpper.Cert61
