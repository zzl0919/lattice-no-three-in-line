/- A 94-point configuration in the 8³ integer grid. Lean 4.19.0 with Std.
   The points are the published configuration of Aleksei Kudriashov (2026),
   arXiv:2609.25133, ancillary file n8_94_c08_ord4_strata.txt.
   Recheck with: lean -j1 Cube8Lower94.lean
   Each suffix is checked separately to limit the size of each kernel reduction. -/
import Std

namespace Grid

structure Point where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

/-- The three entries of (b-a) × (c-a) vanish simultaneously. -/
def collinear (a b c : Point) : Bool :=
  (b.x - a.x) * (c.y - a.y) == (b.y - a.y) * (c.x - a.x) &&
  (b.x - a.x) * (c.z - a.z) == (b.z - a.z) * (c.x - a.x) &&
  (b.y - a.y) * (c.z - a.z) == (b.z - a.z) * (c.y - a.y)

def inCube (n : Nat) (p : Point) : Bool :=
  0 ≤ p.x && p.x < (n : Int) && 0 ≤ p.y && p.y < (n : Int) &&
  0 ≤ p.z && p.z < (n : Int)

/-- A list enumerating k distinct points, all in the cube, with no collinear triple.
The three-element sublists enumerate every unordered triple once. -/
def HasConfiguration (n k : Nat) : Prop :=
  ∃ ps : List Point, ps.length = k ∧ ps.Nodup ∧
    (∀ p ∈ ps, inCube n p = true) ∧
    (∀ a b c, [a, b, c].Sublist ps → collinear a b c = false)


-- Two integer linear forms. Any collinear triple has the same projected slope
-- from its first point, even after multiplying and taking the floor.
def den (a b : Point) : Int :=
  (b.x-a.x) + 512*(b.y-a.y) + 262144*(b.z-a.z)

def num (a b : Point) : Int :=
  (b.x-a.x) + 1024*(b.y-a.y) + 1048576*(b.z-a.z)

def key (a b : Point) : Int := (281474976710656 * num a b) / den a b

theorem projection {a b c : Point} (h : collinear a b c = true) :
    num a b * den a c = num a c * den a b := by
  simp only [collinear, Bool.and_eq_true, beq_iff_eq] at h
  unfold num den
  generalize b.x - a.x = bx at *
  generalize b.y - a.y = by' at *
  generalize b.z - a.z = bz at *
  generalize c.x - a.x = cx at *
  generalize c.y - a.y = cy at *
  generalize c.z - a.z = cz at *
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm,
    Int.mul_comm] at *
  simp only [← Int.mul_assoc] at *
  omega

theorem same_key {a b c : Point} (hb : 0 < den a b) (hc : 0 < den a c)
    (h : collinear a b c = true) : key a b = key a c := by
  have hp := projection h
  unfold key
  rw [← Int.mul_ediv_mul_of_pos_left (281474976710656 * num a b) (den a b) hc,
      ← Int.mul_ediv_mul_of_pos_left (281474976710656 * num a c) (den a c) hb,
      Int.mul_assoc, hp, ← Int.mul_assoc, Int.mul_comm (den a b) (den a c)]

def ascending : List Int → Bool
  | [] | [_] => true
  | x :: y :: xs => decide (x < y) && ascending (y :: xs)

theorem ascending_pairwise {l : List Int} (ok : ascending l = true) :
    l.Pairwise (· < ·) := by
  induction l using ascending.induct with
  | case1 => simp
  | case2 => simp
  | case3 x y xs ih =>
    simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hy := ih ok.2
    exact List.pairwise_cons.mpr ⟨by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ok.1
      · exact Int.lt_trans ok.1 (List.rel_of_pairwise_cons hy hz'), hy⟩

inductive Tree where
  | tip
  | node (left : Tree) (value : Int) (right : Tree)

def put (v : Int) : Tree → Tree
  | .tip => .node .tip v .tip
  | .node l w r =>
    if v < w then .node (put v l) w r else .node l w (put v r)

def flatten : Tree → List Int
  | .tip => []
  | .node l w r => flatten l ++ w :: flatten r

theorem put_perm (v : Int) (t : Tree) :
    (flatten (put v t)).Perm (v :: flatten t) := by
  induction t with
  | tip => exact List.Perm.refl _
  | node l w r hl hr =>
    simp only [put]
    split
    · exact hl.append_right _
    · exact ((hr.cons w).append_left _).trans
        (((List.Perm.swap _ _ _).append_left _).trans
          List.perm_middle)

def tree : List Int → Tree
  | [] => .tip
  | x :: xs => put x (tree xs)

theorem tree_perm (xs : List Int) : (flatten (tree xs)).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (put_perm _ _).trans (ih.cons x)

def byAngle (a : Point) (xs : List Point) : Bool :=
  xs.all (fun b => decide (0 < den a b)) &&
    ascending (flatten (tree (xs.map (key a))))

theorem byAngle_spec {a b c : Point} {xs : List Point}
    (ok : byAngle a xs = true) (sub : [b, c].Sublist xs) :
    collinear a b c = false := by
  simp only [byAngle, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have sortND := (ascending_pairwise ok.2).imp (fun h => Int.ne_of_lt h)
  have nd : (xs.map (key a)).Nodup := (tree_perm _).nodup sortND
  have distinct := List.Nodup.sublist (sub.map (key a)) nd
  have hn : key a b ≠ key a c := by simpa [List.Nodup] using distinct
  cases e : collinear a b c with
  | false => rfl
  | true =>
    exact False.elim (hn (same_key (ok.1 _ (sub.subset (by simp)))
      (ok.1 _ (sub.subset (by simp))) e))

def angles : List Point → Bool
  | [] => true
  | a :: xs => byAngle a xs && angles xs

theorem angles_spec {a b c : Point} {xs : List Point}
    (ok : angles xs = true) (sub : [a,b,c].Sublist xs) :
    collinear a b c = false := by
  induction xs with
  | nil => cases sub
  | cons v vs ih =>
    simp only [angles, Bool.and_eq_true] at ok
    cases sub with
    | cons _ rest => exact ih ok.2 rest
    | cons₂ _ rest => exact byAngle_spec ok.1 rest

theorem angles_nodup {xs : List Point} (ok : angles xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    simp only [angles, byAngle, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    refine List.nodup_cons.mpr ⟨?_, ih ok.2⟩
    intro h
    simpa [den] using ok.1.1 a h


set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def s94 : List Point := []
private theorem ok94 : angles s94 = true := rfl

private def s93 := (⟨7,6,7⟩ : Point) :: s94
private theorem ok93 : angles s93 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok94⟩

private def s92 := (⟨3,6,7⟩ : Point) :: s93
private theorem ok92 : angles s92 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok93⟩

private def s91 := (⟨4,5,7⟩ : Point) :: s92
private theorem ok91 : angles s91 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok92⟩

private def s90 := (⟨0,5,7⟩ : Point) :: s91
private theorem ok90 : angles s90 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok91⟩

private def s89 := (⟨6,4,7⟩ : Point) :: s90
private theorem ok89 : angles s89 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok90⟩

private def s88 := (⟨4,4,7⟩ : Point) :: s89
private theorem ok88 : angles s88 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok89⟩

private def s87 := (⟨7,3,7⟩ : Point) :: s88
private theorem ok87 : angles s87 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok88⟩

private def s86 := (⟨1,3,7⟩ : Point) :: s87
private theorem ok86 : angles s86 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok87⟩

private def s85 := (⟨2,2,7⟩ : Point) :: s86
private theorem ok85 : angles s85 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok86⟩

private def s84 := (⟨0,2,7⟩ : Point) :: s85
private theorem ok84 : angles s84 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok85⟩

private def s83 := (⟨6,1,7⟩ : Point) :: s84
private theorem ok83 : angles s83 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok84⟩

private def s82 := (⟨5,1,7⟩ : Point) :: s83
private theorem ok82 : angles s82 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok83⟩

private def s81 := (⟨5,0,7⟩ : Point) :: s82
private theorem ok81 : angles s81 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok82⟩

private def s80 := (⟨1,0,7⟩ : Point) :: s81
private theorem ok80 : angles s80 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok81⟩

private def s79 := (⟨0,7,6⟩ : Point) :: s80
private theorem ok79 : angles s79 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok80⟩

private def s78 := (⟨5,6,6⟩ : Point) :: s79
private theorem ok78 : angles s78 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok79⟩

private def s77 := (⟨3,6,6⟩ : Point) :: s78
private theorem ok77 : angles s77 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok78⟩

private def s76 := (⟨4,5,6⟩ : Point) :: s77
private theorem ok76 : angles s76 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok77⟩

private def s75 := (⟨3,5,6⟩ : Point) :: s76
private theorem ok75 : angles s75 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok76⟩

private def s74 := (⟨7,4,6⟩ : Point) :: s75
private theorem ok74 : angles s74 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok75⟩

private def s73 := (⟨0,4,6⟩ : Point) :: s74
private theorem ok73 : angles s73 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok74⟩

private def s72 := (⟨5,2,6⟩ : Point) :: s73
private theorem ok72 : angles s72 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok73⟩

private def s71 := (⟨2,2,6⟩ : Point) :: s72
private theorem ok71 : angles s71 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok72⟩

private def s70 := (⟨7,1,6⟩ : Point) :: s71
private theorem ok70 : angles s70 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok71⟩

private def s69 := (⟨2,1,6⟩ : Point) :: s70
private theorem ok69 : angles s69 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok70⟩

private def s68 := (⟨4,7,5⟩ : Point) :: s69
private theorem ok68 : angles s68 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok69⟩

private def s67 := (⟨3,7,5⟩ : Point) :: s68
private theorem ok67 : angles s67 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok68⟩

private def s66 := (⟨6,6,5⟩ : Point) :: s67
private theorem ok66 : angles s66 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok67⟩

private def s65 := (⟨1,6,5⟩ : Point) :: s66
private theorem ok65 : angles s65 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok66⟩

private def s64 := (⟨1,5,5⟩ : Point) :: s65
private theorem ok64 : angles s64 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok65⟩

private def s63 := (⟨0,5,5⟩ : Point) :: s64
private theorem ok63 : angles s63 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok64⟩

private def s62 := (⟨6,2,5⟩ : Point) :: s63
private theorem ok62 : angles s62 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok63⟩

private def s61 := (⟨7,1,5⟩ : Point) :: s62
private theorem ok61 : angles s61 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok62⟩

private def s60 := (⟨5,1,5⟩ : Point) :: s61
private theorem ok60 : angles s60 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok61⟩

private def s59 := (⟨7,0,5⟩ : Point) :: s60
private theorem ok59 : angles s59 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok60⟩

private def s58 := (⟨5,0,5⟩ : Point) :: s59
private theorem ok58 : angles s58 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok59⟩

private def s57 := (⟨5,7,4⟩ : Point) :: s58
private theorem ok57 : angles s57 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok58⟩

private def s56 := (⟨3,7,4⟩ : Point) :: s57
private theorem ok56 : angles s56 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok57⟩

private def s55 := (⟨7,5,4⟩ : Point) :: s56
private theorem ok55 : angles s55 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok56⟩

private def s54 := (⟨6,5,4⟩ : Point) :: s55
private theorem ok54 : angles s54 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok55⟩

private def s53 := (⟨7,4,4⟩ : Point) :: s54
private theorem ok53 : angles s53 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok54⟩

private def s52 := (⟨4,4,4⟩ : Point) :: s53
private theorem ok52 : angles s52 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok53⟩

private def s51 := (⟨1,2,4⟩ : Point) :: s52
private theorem ok51 : angles s51 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok52⟩

private def s50 := (⟨1,1,4⟩ : Point) :: s51
private theorem ok50 : angles s50 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok51⟩

private def s49 := (⟨0,1,4⟩ : Point) :: s50
private theorem ok49 : angles s49 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok50⟩

private def s48 := (⟨3,0,4⟩ : Point) :: s49
private theorem ok48 : angles s48 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok49⟩

private def s47 := (⟨2,0,4⟩ : Point) :: s48
private theorem ok47 : angles s47 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok48⟩

private def s46 := (⟨5,7,3⟩ : Point) :: s47
private theorem ok46 : angles s46 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok47⟩

private def s45 := (⟨4,7,3⟩ : Point) :: s46
private theorem ok45 : angles s45 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok46⟩

private def s44 := (⟨7,6,3⟩ : Point) :: s45
private theorem ok44 : angles s44 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok45⟩

private def s43 := (⟨6,6,3⟩ : Point) :: s44
private theorem ok43 : angles s43 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok44⟩

private def s42 := (⟨6,5,3⟩ : Point) :: s43
private theorem ok42 : angles s42 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok43⟩

private def s41 := (⟨3,3,3⟩ : Point) :: s42
private theorem ok41 : angles s41 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok42⟩

private def s40 := (⟨0,3,3⟩ : Point) :: s41
private theorem ok40 : angles s40 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok41⟩

private def s39 := (⟨1,2,3⟩ : Point) :: s40
private theorem ok39 : angles s39 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok40⟩

private def s38 := (⟨0,2,3⟩ : Point) :: s39
private theorem ok38 : angles s38 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok39⟩

private def s37 := (⟨4,0,3⟩ : Point) :: s38
private theorem ok37 : angles s37 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok38⟩

private def s36 := (⟨2,0,3⟩ : Point) :: s37
private theorem ok36 : angles s36 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok37⟩

private def s35 := (⟨2,7,2⟩ : Point) :: s36
private theorem ok35 : angles s35 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok36⟩

private def s34 := (⟨0,7,2⟩ : Point) :: s35
private theorem ok34 : angles s34 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok35⟩

private def s33 := (⟨2,6,2⟩ : Point) :: s34
private theorem ok33 : angles s33 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok34⟩

private def s32 := (⟨0,6,2⟩ : Point) :: s33
private theorem ok32 : angles s32 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok33⟩

private def s31 := (⟨1,5,2⟩ : Point) :: s32
private theorem ok31 : angles s31 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok32⟩

private def s30 := (⟨7,2,2⟩ : Point) :: s31
private theorem ok30 : angles s30 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok31⟩

private def s29 := (⟨6,2,2⟩ : Point) :: s30
private theorem ok29 : angles s29 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok30⟩

private def s28 := (⟨6,1,2⟩ : Point) :: s29
private theorem ok28 : angles s28 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok29⟩

private def s27 := (⟨1,1,2⟩ : Point) :: s28
private theorem ok27 : angles s27 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok28⟩

private def s26 := (⟨4,0,2⟩ : Point) :: s27
private theorem ok26 : angles s26 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok27⟩

private def s25 := (⟨3,0,2⟩ : Point) :: s26
private theorem ok25 : angles s25 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok26⟩

private def s24 := (⟨5,6,1⟩ : Point) :: s25
private theorem ok24 : angles s24 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok25⟩

private def s23 := (⟨0,6,1⟩ : Point) :: s24
private theorem ok23 : angles s23 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok24⟩

private def s22 := (⟨5,5,1⟩ : Point) :: s23
private theorem ok22 : angles s22 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok23⟩

private def s21 := (⟨2,5,1⟩ : Point) :: s22
private theorem ok21 : angles s21 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok22⟩

private def s20 := (⟨7,3,1⟩ : Point) :: s21
private theorem ok20 : angles s20 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok21⟩

private def s19 := (⟨0,3,1⟩ : Point) :: s20
private theorem ok19 : angles s19 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok20⟩

private def s18 := (⟨4,2,1⟩ : Point) :: s19
private theorem ok18 : angles s18 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok19⟩

private def s17 := (⟨3,2,1⟩ : Point) :: s18
private theorem ok17 : angles s17 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok18⟩

private def s16 := (⟨4,1,1⟩ : Point) :: s17
private theorem ok16 : angles s16 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok17⟩

private def s15 := (⟨2,1,1⟩ : Point) :: s16
private theorem ok15 : angles s15 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok16⟩

private def s14 := (⟨7,0,1⟩ : Point) :: s15
private theorem ok14 : angles s14 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok15⟩

private def s13 := (⟨6,7,0⟩ : Point) :: s14
private theorem ok13 : angles s13 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok14⟩

private def s12 := (⟨2,7,0⟩ : Point) :: s13
private theorem ok12 : angles s12 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok13⟩

private def s11 := (⟨2,6,0⟩ : Point) :: s12
private theorem ok11 : angles s11 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok12⟩

private def s10 := (⟨1,6,0⟩ : Point) :: s11
private theorem ok10 : angles s10 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok11⟩

private def s9 := (⟨7,5,0⟩ : Point) :: s10
private theorem ok9 : angles s9 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok10⟩

private def s8 := (⟨5,5,0⟩ : Point) :: s9
private theorem ok8 : angles s8 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok9⟩

private def s7 := (⟨6,4,0⟩ : Point) :: s8
private theorem ok7 : angles s7 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok8⟩

private def s6 := (⟨0,4,0⟩ : Point) :: s7
private theorem ok6 : angles s6 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok7⟩

private def s5 := (⟨3,3,0⟩ : Point) :: s6
private theorem ok5 : angles s5 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok6⟩

private def s4 := (⟨1,3,0⟩ : Point) :: s5
private theorem ok4 : angles s4 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok5⟩

private def s3 := (⟨7,2,0⟩ : Point) :: s4
private theorem ok3 : angles s3 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok4⟩

private def s2 := (⟨3,2,0⟩ : Point) :: s3
private theorem ok2 : angles s2 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok3⟩

private def s1 := (⟨4,1,0⟩ : Point) :: s2
private theorem ok1 : angles s1 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok2⟩

private def s0 := (⟨0,1,0⟩ : Point) :: s1
private theorem ok0 : angles s0 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok1⟩

theorem cube8_has_94 : HasConfiguration 8 94 := by
  refine ⟨s0, rfl, angles_nodup ok0, List.all_eq_true.mp ?_, fun _ _ _ s => angles_spec ok0 s⟩
  decide +kernel

#print axioms cube8_has_94

end Grid
