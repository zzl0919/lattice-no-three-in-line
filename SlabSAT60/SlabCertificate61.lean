import SlabLRAT61
import SlabRules61

namespace Grid.SlabUpper.Cert61

def readRule (line : String) : Rule61 :=
  match line.trim.splitOn " " with
  | ["n",a,b,c] => .neg a.toNat! b.toNat! c.toNat!
  | ["p",s,z,r,i] => .row2 (s == "1") z.toNat! r.toNat! i.toNat!
  | ["q",s,z,r] => .row1 (s == "1") z.toNat! r.toNat!
  | "d" :: s :: z :: flags => .deficit (s == "1") z.toNat! (flags.map String.toNat!)
  | _ => .neg 0 0 0

def readRules (text : String) : List Rule61 := (text.splitOn "\n").map readRule

def ExcludedProfile (h : Profile) : Prop :=
  ∀ ps : List Point, ps.Nodup → (∀ p ∈ ps, inBox 8 8 4 p = true) → Clear ps → profile ps ≠ h

theorem excluded_of_certificate (h : Profile) (rules : List Rule61) (f : Std.Sat.CNF Nat)
    (valid : rules.all (Rule61.valid h) = true) (agree : rules.map (Rule61.clause h) = f)
    (unsat : f.Unsat) : ExcludedProfile h := by
  apply excluded_by_unsat h rules valid
  rwa [agree]

end Grid.SlabUpper.Cert61
