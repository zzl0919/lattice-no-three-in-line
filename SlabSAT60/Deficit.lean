import Std

namespace Grid.SlabUpper

/-- Flag 2*i records row i below size two. Flag 2*i+1 records an empty row. -/
def rowMarker (a : Nat → Nat) (flag : Nat) : Bool :=
  if flag % 2 = 0 then decide (a (flag/2) < 2) else decide (a (flag/2) < 1)

private def marksForRow (a : Nat → Nat) (i : Nat) : List Nat :=
  (if a i < 2 then [2*i] else []) ++ (if a i < 1 then [2*i+1] else [])

private def allMarks (a : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n+1 => allMarks a n ++ marksForRow a n

private theorem sum_snoc (xs : List Nat) (y : Nat) : (xs ++ [y]).sum = xs.sum + y := by
  induction xs with
  | nil => simp
  | cons a t ih => simp [ih,Nat.add_assoc]

private theorem marks_count (a : Nat → Nat) (n : Nat) (cap : ∀ i < n, a i ≤ 2) :
    (allMarks a n).length + ((List.range n).map a).sum = 2*n := by
  induction n with
  | zero => simp [allMarks]
  | succ n ih =>
    have prev := ih (fun i hi => cap i (by omega))
    have localCap := cap n (Nat.lt_succ_self _)
    have localCount : (marksForRow a n).length + a n = 2 := by
      by_cases e : a n = 0
      · simp [marksForRow,e]
      · by_cases o : a n = 1
        · simp [marksForRow,o]
        · have t : a n = 2 := by omega
          simp [marksForRow,t]
    simp only [allMarks, List.range_succ, List.map_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.length_append, sum_snoc]
    omega

private theorem mark_in_all {a : Nat → Nat} {i n f : Nat} (hi : i < n)
    (hm : f ∈ marksForRow a i) : f ∈ allMarks a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i=n
    · subst i
      exact List.mem_append_right _ hm
    · exact List.mem_append_left _ (ih (by omega))

private theorem active_mem {a : Nat → Nat} {f : Nat} (h : f < 16)
    (active : rowMarker a f = true) : f ∈ allMarks a 8 := by
  have iBound : f/2 < 8 := by omega
  by_cases even : f%2=0
  · have one : a (f/2) < 2 := by simpa [rowMarker,even] using active
    have loc : 2*(f/2) = f := by omega
    apply mark_in_all (i := f/2) iBound
    simp [marksForRow,one,loc]
  · have zero : a (f/2) < 1 := by simpa [rowMarker,even] using active
    have loc : 2*(f/2)+1 = f := by omega
    apply mark_in_all (i := f/2) iBound
    apply List.mem_append_right
    simp [zero,loc]

private theorem length_le_members (xs ys : List Nat) (nd : xs.Nodup)
    (sub : ∀ i ∈ xs, i ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have rest := List.nodup_cons.mp nd
    have xm := sub x (by simp)
    have le := ih (ys.erase x) rest.2 (by
      intro j hj
      have ne : j ≠ x := fun e => rest.1 (e ▸ hj)
      exact (List.mem_erase_of_ne ne).mpr (sub j (by simp [hj])))
    have pos : 0 < ys.length := by
      cases ys <;> simp_all
    rw [List.length_erase_of_mem xm] at le
    simp only [List.length_cons]
    omega

/-- Any set of distinct deficiency markers which are all true has at most
the deficit of the horizontal slice as its cardinality. -/
theorem rowMarker_count (a : Nat → Nat) (h : Nat) (cap : ∀ i < 8, a i ≤ 2)
    (sum : ((List.range 8).map a).sum = h)
    (ids : List Nat) (nd : ids.Nodup) (small : ∀ i ∈ ids, i < 16)
    (active : ∀ i ∈ ids, rowMarker a i = true) : ids.length ≤ 16-h := by
  have le := length_le_members ids (allMarks a 8) nd
    (fun i hi => active_mem (small i hi) (active i hi))
  have exactCount := marks_count a 8 cap
  omega

/-- A negative SAT clause using more distinct row markers than the slice
deficit always has a true literal. -/
theorem rowMarker_clause (a : Nat → Nat) (h : Nat) (cap : ∀ i < 8, a i ≤ 2)
    (sum : ((List.range 8).map a).sum = h)
    (ids : List Nat) (nd : ids.Nodup) (small : ∀ i ∈ ids, i < 16)
    (large : 16-h < ids.length) : ∃ i ∈ ids, rowMarker a i = false := by
  apply Classical.byContradiction
  intro none
  have active (i : Nat) (hi : i ∈ ids) : rowMarker a i = true := by
    cases e : rowMarker a i with
    | false => exact False.elim (none ⟨i,hi,e⟩)
    | true => rfl
  have impossible := rowMarker_count a h cap sum ids nd small active
  omega

#print axioms rowMarker_clause

end Grid.SlabUpper
