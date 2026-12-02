import Progression

/- Geometric part of the target-117 search. Coordinates are ordinary integers,
   represented by their indices in 0,...,7; a point set is enumerated as a list.
   Collinearity is the vanishing of the three integer cross-product components. -/
namespace CubeReduction

structure Point where
  x : Fin 8
  y : Fin 8
  z : Fin 8
  deriving DecidableEq

inductive Axis | x | y | z deriving DecidableEq

def coord : Axis → Point → Fin 8
  | .x, p => p.x
  | .y, p => p.y
  | .z, p => p.z

def next : Axis → Axis | .x => .y | .y => .z | .z => .x

def collinear (a b c : Point) : Prop :=
  let dx := (b.x.val : Int) - a.x.val
  let dy := (b.y.val : Int) - a.y.val
  let dz := (b.z.val : Int) - a.z.val
  let ex := (c.x.val : Int) - a.x.val
  let ey := (c.y.val : Int) - a.y.val
  let ez := (c.z.val : Int) - a.z.val
  dx * ey = dy * ex ∧ dx * ez = dz * ex ∧ dy * ez = dz * ey

def NoThree (s : List Point) : Prop :=
  ∀ a b c, [a,b,c].Sublist s → ¬ collinear a b c

def plane (s : List Point) (a : Axis) (i : Fin 8) : List Point :=
  s.filter (fun p => decide (coord a p = i))

def sizeAt (s : List Point) (a : Axis) (i : Fin 8) : Nat := (plane s a i).length

private theorem axial (a : Axis) (u v w : Point)
    (h₁ : coord a v = coord a u) (h₂ : coord a w = coord a u)
    (h₃ : coord (next a) v = coord (next a) u)
    (h₄ : coord (next a) w = coord (next a) u) : collinear u v w := by
  cases a <;> simp [coord, next] at * <;> simp [collinear, h₁, h₂, h₃, h₄]

private theorem line_le_two (s : List Point) (h : NoThree s) (a : Axis) (i j : Fin 8) :
    sizeAt (plane s a i) (next a) j ≤ 2 := by
  let t := plane (plane s a i) (next a) j
  have sub : t.Sublist s := List.filter_sublist.trans List.filter_sublist
  have fixed : ∀ p ∈ t, coord a p = i ∧ coord (next a) p = j := by
    intro p hp
    exact ⟨of_decide_eq_true ((List.mem_filter.mp (List.mem_filter.mp hp).1).2),
      of_decide_eq_true (List.mem_filter.mp hp).2⟩
  change t.length ≤ 2
  cases h₁ : t with
  | nil => decide
  | cons u rest =>
    cases h₂ : rest with
    | nil => simp
    | cons v tail =>
      cases h₃ : tail with
      | nil => simp
      | cons w xs =>
        rw [h₁, h₂, h₃] at sub fixed
        have hu := fixed u (by simp)
        have hv := fixed v (by simp)
        have hw := fixed w (by simp)
        have first : [u,v,w].Sublist (u::v::w::xs) :=
          (((List.nil_sublist xs).cons₂ w).cons₂ v).cons₂ u
        exact False.elim (h u v w (first.trans sub)
          (axial a u v w (hv.1.trans hu.1.symm) (hw.1.trans hu.1.symm)
            (hv.2.trans hu.2.symm) (hw.2.trans hu.2.symm)))

private theorem partition (s : List Point) (a : Axis) :
    s.length = sizeAt s a 0 + sizeAt s a 1 + sizeAt s a 2 + sizeAt s a 3 +
      sizeAt s a 4 + sizeAt s a 5 + sizeAt s a 6 + sizeAt s a 7 := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    have cases8 : coord a p = 0 ∨ coord a p = 1 ∨ coord a p = 2 ∨ coord a p = 3 ∨
        coord a p = 4 ∨ coord a p = 5 ∨ coord a p = 6 ∨ coord a p = 7 := by omega
    simp only [sizeAt, plane] at ih ⊢
    rcases cases8 with h|h|h|h|h|h|h|h <;>
      simp [List.filter_cons, h] <;> omega

theorem plane_le_sixteen (s : List Point) (valid : NoThree s) (a : Axis) (i : Fin 8) :
    sizeAt s a i ≤ 16 := by
  have hp := partition (plane s a i) (next a)
  have H := line_le_two s valid a i
  have h0 := H 0; have h1 := H 1; have h2 := H 2; have h3 := H 3
  have h4 := H 4; have h5 := H 5; have h6 := H 6; have h7 := H 7
  change (plane s a i).length ≤ 16
  omega

theorem cube_le_128 (s : List Point) (valid : NoThree s) : s.length ≤ 128 := by
  have hp := partition s .z
  have H := plane_le_sixteen s valid .z
  have h0 := H 0; have h1 := H 1; have h2 := H 2; have h3 := H 3
  have h4 := H 4; have h5 := H 5; have h6 := H 6; have h7 := H 7
  omega

def Full (s : List Point) (a : Axis) : Prop := ∃ i, sizeAt s a i = 16

def ThreeHigh (s : List Point) (a : Axis) : Prop :=
  ∃ i j k : Fin 8, i < j ∧ j < k ∧ i.val + k.val = 2*j.val ∧
    sizeAt s a i = 15 ∧ sizeAt s a j = 15 ∧ sizeAt s a k = 15

theorem cube117_dichotomy (s : List Point) (valid : NoThree s) (large : 117 ≤ s.length) :
    (∀ a, Full s a) ∨
    (∃ a, (∀ i, sizeAt s a i ≤ 15) ∧ ThreeHigh s a) := by
  classical
  by_cases H : ∀ a, Full s a
  · exact Or.inl H
  · have ⟨a, ha⟩ := Classical.not_forall.mp H
    have small (i : Fin 8) : sizeAt s a i ≤ 15 := by
      have hi := plane_le_sixteen s valid a i
      have ne : sizeAt s a i ≠ 16 := fun he => ha ⟨i, he⟩
      omega
    refine Or.inr ⟨a, small, ?_⟩
    rw [partition s a] at large
    have HH := highPlanesContainProgression _ _ _ _ _ _ _ _
      (small 0) (small 1) (small 2) (small 3) (small 4) (small 5) (small 6) (small 7) large
    rcases HH with h|h|h|h|h|h|h|h|h|h|h|h
    all_goals first
      | exact ⟨0,1,2,by decide,by decide,by decide,h⟩
      | exact ⟨0,2,4,by decide,by decide,by decide,h⟩
      | exact ⟨0,3,6,by decide,by decide,by decide,h⟩
      | exact ⟨1,2,3,by decide,by decide,by decide,h⟩
      | exact ⟨1,3,5,by decide,by decide,by decide,h⟩
      | exact ⟨1,4,7,by decide,by decide,by decide,h⟩
      | exact ⟨2,3,4,by decide,by decide,by decide,h⟩
      | exact ⟨2,4,6,by decide,by decide,by decide,h⟩
      | exact ⟨3,4,5,by decide,by decide,by decide,h⟩
      | exact ⟨3,5,7,by decide,by decide,by decide,h⟩
      | exact ⟨4,5,6,by decide,by decide,by decide,h⟩
      | exact ⟨5,6,7,by decide,by decide,by decide,h⟩

/- For points in different slices the two equations used by integer projection
   are equivalent to the full three cross-product equations. -/
theorem projection_iff (dx dy dz ex ey ez : Int) (nz : dz ≠ 0) :
    (dx*ey = dy*ex ∧ dx*ez = dz*ex ∧ dy*ez = dz*ey) ↔
    (dx*ez = dz*ex ∧ dy*ez = dz*ey) := by
  constructor
  · exact fun h => h.2
  · intro ⟨hx,hy⟩
    refine ⟨(Int.mul_eq_mul_right_iff nz).mp ?_,hx,hy⟩
    calc
      (dx*ey)*dz = dx*(dz*ey) := by ac_rfl
      _ = dx*(dy*ez) := by rw [hy]
      _ = (dx*ez)*dy := by ac_rfl
      _ = (dz*ex)*dy := by rw [hx]
      _ = (dy*ex)*dz := by ac_rfl

/-- A projected horizontal displacement is supported by the integer lattice
    exactly when the numerator is divisible by the signed height difference
    and the quotient is the proposed displacement. At a divisible numerator
    the Euclidean and truncating integer quotients agree. -/
theorem integer_projection (num dz displacement : Int) (nz : dz ≠ 0) :
    num = dz * displacement ↔ num % dz = 0 ∧ num / dz = displacement := by
  constructor
  · rintro rfl
    exact ⟨Int.mul_emod_right _ _, Int.mul_ediv_cancel_left _ nz⟩
  · rintro ⟨rem, quotient⟩
    have restore := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero rem)
    calc
      num = num / dz * dz := restore.symm
      _ = dz * displacement := by rw [quotient, Int.mul_comm]

#print axioms cube_le_128
#print axioms cube117_dichotomy
#print axioms projection_iff
#print axioms integer_projection
end CubeReduction
