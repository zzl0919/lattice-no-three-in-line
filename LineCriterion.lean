import Std

/- For integer displacement vectors U = B-A and V = C-A, the three minors
   below are exactly the tests used in the witness files. Proportional says
   V = (k/d) U after clearing a nonzero denominator. The last theorem justifies
   the projection test used when B and A have different heights. -/
namespace LineCriterion

def minors (x y z u v w : Int) : Prop :=
  x*v = y*u ∧ x*w = z*u ∧ y*w = z*v

def proportional (x y z u v w : Int) : Prop :=
  ∃ d k : Int, d ≠ 0 ∧ d*u = k*x ∧ d*v = k*y ∧ d*w = k*z

private theorem minor_of_scale {d k x y u v : Int}
    (hd : d ≠ 0) (hu : d*u = k*x) (hv : d*v = k*y) : x*v = y*u := by
  apply Int.eq_of_mul_eq_mul_left hd
  calc
    d * (x*v) = x * (d*v) := by ac_rfl
    _ = x * (k*y) := by rw [hv]
    _ = y * (k*x) := by ac_rfl
    _ = y * (d*u) := by rw [hu]
    _ = d * (y*u) := by ac_rfl

theorem minors_iff_rational_multiple {x y z u v w : Int}
    (distinct : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    minors x y z u v w ↔ proportional x y z u v w := by
  constructor
  · rintro ⟨xy,xz,yz⟩
    rcases distinct with hx | hy | hz
    · exact ⟨x,u,hx, Int.mul_comm _ _, xy.trans (Int.mul_comm _ _),
        xz.trans (Int.mul_comm _ _)⟩
    · exact ⟨y,v,hy, xy.symm.trans (Int.mul_comm _ _), Int.mul_comm _ _,
        yz.trans (Int.mul_comm _ _)⟩
    · exact ⟨z,w,hz, xz.symm.trans (Int.mul_comm _ _),
        yz.symm.trans (Int.mul_comm _ _), Int.mul_comm _ _⟩
  · rintro ⟨d,k,hd,hu,hv,hw⟩
    exact ⟨minor_of_scale hd hu hv, minor_of_scale hd hu hw, minor_of_scale hd hv hw⟩

theorem distinct_heights {x y z u v w : Int} (hz : z ≠ 0) :
    minors x y z u v w ↔ z*u = w*x ∧ z*v = w*y := by
  constructor
  · rintro ⟨_,xz,yz⟩
    exact ⟨xz.symm.trans (Int.mul_comm _ _), yz.symm.trans (Int.mul_comm _ _)⟩
  · rintro ⟨hu,hv⟩
    exact (minors_iff_rational_multiple (Or.inr (Or.inr hz))).mpr
      ⟨z,w,hz,hu,hv,Int.mul_comm _ _⟩

#print axioms minors_iff_rational_multiple
#print axioms distinct_heights
end LineCriterion
