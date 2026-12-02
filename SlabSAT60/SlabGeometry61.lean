import SATRules

namespace Grid.SlabUpper

def profileSize (h : Profile) : Nat → Nat
  | 0 => h.1
  | 1 => h.2.1
  | 2 => h.2.2.1
  | 3 => h.2.2.2
  | _ => 0

theorem profileSize_count (ps : List Point) (h : Profile) (hh : profile ps = h)
    (z : Nat) (hz : z < 4) : profileSize h z = countAt ps Point.z z := by
  subst h
  have : z=0 ∨ z=1 ∨ z=2 ∨ z=3 := by omega
  rcases this with e|e|e|e <;> subst z <;> rfl

theorem row_sub (ps : List Point) (s : Bool) (z r : Nat) : (row ps s z r).Sublist ps :=
  List.filter_sublist.trans (List.filter_sublist (p:=fun p : Point => p.z == (z:Int)))

theorem row_length_cap (ps : List Point) (clear : Clear ps) (s : Bool) (z r : Nat) :
    (row ps s z r).length ≤ 2 := by
  let rr := row ps s z r
  have contained : ∀ p ∈ rr, axis s p = (r:Int) ∧ p.z = (z:Int) := by
    intro p hp
    have h := List.mem_filter.mp hp
    have hh := List.mem_filter.mp h.1
    exact ⟨beq_iff_eq.mp h.2,beq_iff_eq.mp hh.2⟩
  have sub := row_sub ps s z r
  change rr.Sublist ps at sub
  change rr.length ≤ 2
  cases eqn : rr with
  | nil => simp
  | cons a as =>
    cases as with
    | nil => simp
    | cons b bs =>
      cases bs with
      | nil => simp
      | cons c rest =>
        rw [eqn] at contained sub
        have aa := contained a (by simp)
        have bb := contained b (by simp)
        have cc := contained c (by simp)
        have hs : [a,b,c].Sublist (a::b::c::rest) := by simp
        have bad := clear a b c (hs.trans sub)
        cases s <;> simp [axis] at aa bb cc <;>
          simp [collinear,aa.1,aa.2,bb.1,bb.2,cc.1,cc.2] at bad

private theorem sumSnoc (xs : List Nat) (u : Nat) : (xs ++ [u]).sum = xs.sum + u := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

private theorem sum_range_counts (xs : List Point) (v : Point → Int) (n : Nat) :
    ((List.range n).map (countAt xs v)).sum = counts xs v n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,counts,ih,sumSnoc]

theorem row_sum (ps : List Point) (box : ∀ p ∈ ps, inBox 8 8 4 p = true) (side : Bool) (z : Nat) :
    ((List.range 8).map (fun r => (row ps side z r).length)).sum = countAt ps Point.z z := by
  let lay := atHeight ps z
  have sub : lay.Sublist ps := List.filter_sublist
  have split := count_sum lay (axis side) 8 (by
    intro p hp
    have b := box p (sub.subset hp)
    simp [inBox] at b
    cases side <;> simp [axis] <;> omega)
  exact (sum_range_counts lay (axis side) 8).trans split

theorem full_layer_row (ps : List Point) (box : ∀ p ∈ ps, inBox 8 8 4 p = true)
    (clear : Clear ps) (s : Bool) (z r : Nat) (hr : r < 8)
    (h : countAt ps Point.z z = 16) : (row ps s z r).length = 2 := by
  let lay := atHeight ps z
  apply counts_exact lay (axis s) 8 2 _ _ r hr
  · calc counts lay (axis s) 8 = _ := (sum_range_counts lay (axis s) 8).symm
         _ = 16 := (row_sum ps box s z).trans h
  · exact fun r _ => row_length_cap ps clear s z r

theorem decoded_cell (s : Bool) {z r j : Nat} (hr : r<8) (hj : j<8) :
    decode (cell s z r j) = xyPoint s z r j := by
  cases s <;> simp [decode,cell,xyPoint] <;> omega

theorem cell_lt_256 (s : Bool) {z r j : Nat} (hz : z<4) (hr : r<8) (hj : j<8) :
    cell s z r j < 256 := by cases s <;> simp [cell] <;> omega

theorem identify_in_row (ps : List Point) (box : ∀ p ∈ ps, inBox 8 8 4 p = true)
    (s : Bool) (z r : Nat) (p : Point) (hp : p ∈ row ps s z r) :
    ∃ j, j < 8 ∧ p = xyPoint s z r j := by
  have h := List.mem_filter.mp hp
  have hh := List.mem_filter.mp h.1
  have hb := box p hh.1
  have hr := beq_iff_eq.mp h.2
  have hz := beq_iff_eq.mp hh.2
  cases p with
  | mk x y w =>
    cases s
    · refine ⟨x.toNat, ?_, ?_⟩ <;> simp [axis,xyPoint,inBox] at * <;> omega
    · refine ⟨y.toNat, ?_, ?_⟩ <;> simp [axis,xyPoint,inBox] at * <;> omega

theorem exists_row_except (ps : List Point) (nd : ps.Nodup) (s : Bool) (z r skipped : Nat)
    (len : 2 ≤ (row ps s z r).length) : ∃ p ∈ row ps s z r, p ≠ xyPoint s z r skipped := by
  have nd' := nd.sublist (row_sub ps s z r)
  generalize row ps s z r = l at len nd' ⊢
  cases l with
  | nil => simp at len
  | cons a tail =>
    cases tail with
    | nil => simp at len
    | cons b rest =>
      by_cases ha : a=xyPoint s z r skipped
      · refine ⟨b,by simp,?_⟩
        have hn : a≠b := List.rel_of_pairwise_cons nd' (by simp)
        exact fun h => hn (ha.trans h.symm)
      · exact ⟨a,by simp,ha⟩

end Grid.SlabUpper
