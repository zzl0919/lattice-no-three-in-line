import Slab60

/-! Kernel proofs for the 8 × 8 × 4 slab. The ten finite exclusions are named
explicitly in CasesExcluded; this file proves their geometric reduction. -/
namespace Grid.SlabUpper

abbrev Clear (ps : List Point) : Prop :=
  ∀ a b c, [a,b,c].Sublist ps → collinear a b c = false

def atHeight (ps : List Point) (z : Int) : List Point :=
  ps.filter fun p => p.z == z

def countAt (xs : List α) (v : α → Int) (n : Nat) : Nat :=
  (xs.filter fun p => v p == (n : Int)).length

def counts (xs : List α) (v : α → Int) : Nat → Nat
  | 0 => 0
  | n+1 => counts xs v n + countAt xs v n

private theorem split (xs : List α) (v : α → Int) (n : Nat) :
    (xs.filter (fun p => decide (v p < (n : Int)+1))).length =
    (xs.filter (fun p => decide (v p < (n : Int)))).length + countAt xs v n := by
  induction xs with
  | nil => simp [countAt]
  | cons a as ih =>
    by_cases h : v a < (n : Int)
    · have h₁ : v a < (n : Int)+1 := by omega
      have h₂ : v a ≠ (n : Int) := by omega
      simp [List.filter_cons, countAt, h, h₁, h₂] at *
      omega
    · by_cases e : v a = (n : Int)
      · have es : (n:Int) < (n:Int)+1 := by omega
        simp [List.filter_cons, countAt, e, es] at *
        omega
      · have h₁ : ¬ v a < (n : Int)+1 := by omega
        simpa [List.filter_cons, countAt, h, e, h₁] using ih

private theorem count_partition (xs : List α) (v : α → Int)
    (nonneg : ∀ x ∈ xs, 0 ≤ v x) (bound : Nat) :
    counts xs v bound = (xs.filter (fun p => decide (v p < (bound : Int)))).length := by
  induction bound with
  | zero =>
    have : xs.filter (fun p => decide (v p < 0)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp [Int.not_lt.mpr (nonneg x hx)]
    simp [counts,this]
  | succ n ih =>
    simpa [counts, ih, Int.natCast_succ] using (split xs v n).symm

theorem count_sum (xs : List α) (v : α → Int) (bound : Nat)
    (h : ∀ x ∈ xs, 0 ≤ v x ∧ v x < (bound : Int)) :
    counts xs v bound = xs.length := by
  rw [count_partition xs v (fun x hx => (h x hx).1) bound]
  exact congrArg List.length (List.filter_eq_self.mpr (fun x hx => by simp [(h x hx).2]))

theorem count_le (xs : List α) (v : α → Int) (bound cap : Nat)
    (lim : ∀ n < bound, countAt xs v n ≤ cap) : counts xs v bound ≤ bound * cap := by
  induction bound with
  | zero => simp [counts]
  | succ n ih =>
    have t := ih (fun j hj => lim j (by omega))
    have s := lim n (Nat.lt_succ_self n)
    simp only [counts, Nat.succ_mul]
    omega

private theorem row_bound (xs : List Point) (clear : Clear xs) (y z : Int)
    (row : ∀ p ∈ xs, p.y = y ∧ p.z = z) : xs.length ≤ 2 := by
  match xs with
  | [] | [_] | [_,_] => simp
  | a::b::c::rest =>
    have aa := row a (by simp)
    have bb := row b (by simp)
    have cc := row c (by simp)
    have bad := clear a b c (by simp)
    simp [collinear,aa.1,aa.2,bb.1,bb.2,cc.1,cc.2] at bad

theorem layer_bound (ps : List Point) (clear : Clear ps)
    (box : ∀ p ∈ ps, inBox 8 8 4 p = true) (z : Int) :
    (atHeight ps z).length ≤ 16 := by
  let layer := atHeight ps z
  have sub : layer.Sublist ps := List.filter_sublist
  have yBounds : ∀ p ∈ layer, 0 ≤ p.y ∧ p.y < (8:Nat) := by
    intro p hp
    have hg := box p (sub.subset hp)
    simp [inBox] at hg
    omega
  have partition := count_sum layer Point.y 8 yBounds
  have bnd := count_le layer Point.y 8 2 (by
    intro n hn
    let rr := layer.filter fun p => p.y == (n:Int)
    have rrSub : rr.Sublist layer := List.filter_sublist
    apply row_bound rr (fun a b c h => clear a b c ((h.trans rrSub).trans sub)) (n:Int) z
    intro p hp
    have hy := List.mem_filter.mp hp
    have hz := List.mem_filter.mp hy.1
    exact ⟨beq_iff_eq.mp hy.2,beq_iff_eq.mp hz.2⟩)
  simpa [partition] using bnd

theorem box_upper_64 {k : Nat} (h : HasConfiguration 8 8 4 k) : k ≤ 64 := by
  obtain ⟨ps, hk, _, box, clear⟩ := h
  have p := count_sum ps Point.z 4 (by
    intro x hx
    have b := box x hx
    simp [inBox] at b
    omega)
  have b := count_le ps Point.z 4 16 (fun z _ => layer_bound ps clear box z)
  omega

/-- Cross-layer projection checked without division. -/
theorem cross_layer_iff (a b c : Point) (height : b.z ≠ a.z) :
    collinear a b c = true ↔
      (b.x-a.x)*(c.z-a.z) = (b.z-a.z)*(c.x-a.x) ∧
      (b.y-a.y)*(c.z-a.z) = (b.z-a.z)*(c.y-a.y) := by
  simp only [collinear, Bool.and_eq_true, beq_iff_eq]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · rintro ⟨hx,hy⟩
    refine ⟨⟨?_,hx⟩,hy⟩
    apply Int.eq_of_mul_eq_mul_right (a := b.z-a.z) (by omega)
    calc
      _ = (b.x-a.x)*((b.z-a.z)*(c.y-a.y)) := by ac_rfl
      _ = (b.x-a.x)*((b.y-a.y)*(c.z-a.z)) := by rw [hy]
      _ = (b.y-a.y)*((b.x-a.x)*(c.z-a.z)) := by ac_rfl
      _ = (b.y-a.y)*((b.z-a.z)*(c.x-a.x)) := by rw [hx]
      _ = _ := by ac_rfl

theorem reduce_to_sixty_one {k : Nat} (hk : 61 ≤ k)
    (h : HasConfiguration 8 8 4 k) : HasConfiguration 8 8 4 61 := by
  obtain ⟨ps, len, nd, box, clear⟩ := h
  have sub := List.take_sublist 61 ps
  exact ⟨ps.take 61, by simp [len,Nat.min_eq_left hk], nd.sublist sub,
    fun p hp => box p (sub.subset hp), fun a b c hs => clear a b c (hs.trans sub)⟩

abbrev Profile := Nat × Nat × Nat × Nat

def profile (ps : List Point) : Profile :=
  (countAt ps Point.z 0, countAt ps Point.z 1,
   countAt ps Point.z 2, countAt ps Point.z 3)

def reflected (p : Profile) : Profile := (p.2.2.2,p.2.2.1,p.2.1,p.1)

def cases61 : List Profile :=
  [(13,16,16,16), (14,15,16,16), (14,16,15,16), (14,16,16,15),
   (15,14,16,16), (15,15,15,16), (15,15,16,15), (15,16,14,16),
   (16,13,16,16), (16,14,15,16)]

private theorem profile_arithmetic (a b c d : Nat)
    (ha : a ≤ 16) (hb : b ≤ 16) (hc : c ≤ 16) (hd : d ≤ 16)
    (sum : a+b+c+d = 61) :
    (a,b,c,d) ∈ cases61 ∨ reflected (a,b,c,d) ∈ cases61 := by
  have check : ∀ a b c d : Fin 4, 13+a.val + (13+b.val) + (13+c.val) + (13+d.val) = 61 →
      (13+a.val,13+b.val,13+c.val,13+d.val) ∈ cases61 ∨
      reflected (13+a.val,13+b.val,13+c.val,13+d.val) ∈ cases61 := by decide +kernel
  have repr (u : Nat) (lo : 13 ≤ u) : 13 + (u-13) = u := by omega
  have t := check ⟨a-13, by omega⟩ ⟨b-13, by omega⟩ ⟨c-13, by omega⟩ ⟨d-13, by omega⟩
  simpa [repr _ (show 13≤a by omega), repr _ (show 13≤b by omega),
    repr _ (show 13≤c by omega), repr _ (show 13≤d by omega),sum] using t

theorem configuration_profile (ps : List Point) (len : ps.length = 61)
    (box : ∀ p ∈ ps, inBox 8 8 4 p = true) (clear : Clear ps) :
    profile ps ∈ cases61 ∨ reflected (profile ps) ∈ cases61 := by
  have sum := count_sum ps Point.z 4 (by
    intro p hp
    have h := box p hp
    simp [inBox] at h
    omega)
  apply profile_arithmetic <;> try exact layer_bound ps clear box _
  simpa [counts,len] using sum

def flipHeight (p : Point) : Point := ⟨p.x,p.y,3-p.z⟩

@[simp] theorem flip_twice (p : Point) : flipHeight (flipHeight p) = p := by
  cases p
  simp [flipHeight]
  omega

theorem flip_collinear (a b c : Point) :
    collinear (flipHeight a) (flipHeight b) (flipHeight c) = collinear a b c := by
  have hb : 3-b.z-(3-a.z) = -(b.z-a.z) := by omega
  have hc : 3-c.z-(3-a.z) = -(c.z-a.z) := by omega
  have neg_eq (x y : Int) : (-x == -y) = (x == y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    omega
  simp [collinear,flipHeight,hb,hc,Int.mul_neg,Int.neg_mul,neg_eq]

theorem flip_clear (ps : List Point) (clear : Clear ps) : Clear (ps.map flipHeight) := by
  intro a b c h
  have back := h.map flipHeight
  have eqn : ((ps.map flipHeight).map flipHeight) = ps := by
    simp [List.map_map,Function.comp_def]
  rw [eqn] at back
  simpa [flip_collinear] using clear (flipHeight a) (flipHeight b) (flipHeight c) back

private theorem flip_nodup (ps : List Point) (nd : ps.Nodup) :
    (ps.map flipHeight).Nodup := by
  apply List.pairwise_map.mpr
  apply nd.imp
  intro a b hab eqn
  exact hab (by simpa using congrArg flipHeight eqn)

private theorem flip_box (p : Point) (h : inBox 8 8 4 p = true) :
    inBox 8 8 4 (flipHeight p) = true := by
  simp [inBox,flipHeight] at *
  omega

private theorem flip_count (ps : List Point) (i j : Nat) (ij : i+j=3) :
    countAt (ps.map flipHeight) Point.z i = countAt ps Point.z j := by
  unfold countAt
  rw [List.filter_map, List.length_map]
  congr 2
  funext p
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp_def,flipHeight]
  omega

theorem flip_profile (ps : List Point) : profile (ps.map flipHeight) = reflected (profile ps) := by
  simp only [profile,reflected,flip_count ps 0 3 (by decide),flip_count ps 1 2 (by decide),
    flip_count ps 2 1 (by decide),flip_count ps 3 0 (by decide)]

/-- Precisely the ten canonical cases for the remaining finite geometric search. -/
def CasesExcluded : Prop :=
  ∀ ps : List Point, ps.Nodup → (∀ p ∈ ps, inBox 8 8 4 p = true) → Clear ps →
    profile ps ∉ cases61

theorem upper_of_cases_excluded (excluded : CasesExcluded)
    {k : Nat} (h : HasConfiguration 8 8 4 k) : k ≤ 60 := by
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨ps,len,nd,box,clear⟩ := reduce_to_sixty_one (by omega) h
  rcases configuration_profile ps len box clear with h | h
  · exact excluded ps nd box clear h
  · apply excluded (ps.map flipHeight) (flip_nodup ps nd) _ (flip_clear ps clear)
    · rwa [flip_profile]
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact flip_box q (box q hq)

#print axioms box_upper_64
#print axioms configuration_profile
#print axioms cross_layer_iff
#print axioms upper_of_cases_excluded

end Grid.SlabUpper

