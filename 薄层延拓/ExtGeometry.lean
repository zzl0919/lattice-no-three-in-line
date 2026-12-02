import Std

/-! A site of the 8 by 8 by 8 cube has index x + 8*y + 64*z.
The exterior is the set of sites at heights 4 through 7. -/
namespace Ext18

def outside : List Nat := (List.range 256).map (fun p => 256 + p)

theorem mem_outside (p : Nat) : p ∈ outside ↔ 256 ≤ p ∧ p < 512 := by
  simp only [outside, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    omega
  · intro hp
    exact ⟨p - 256, by omega, by omega⟩

-- For an index in [0,512), these are its three integer coordinates.
def coordX (p : Nat) : Int := (p % 8 : Nat)
def coordY (p : Nat) : Int := (p / 8 % 8 : Nat)
def coordZ (p : Nat) : Int := (p / 64 : Nat)

def col (a b c : Nat) : Bool :=
  let dx := coordX b - coordX a
  let dy := coordY b - coordY a
  let dz := coordZ b - coordZ a
  let ex := coordX c - coordX a
  let ey := coordY c - coordY a
  let ez := coordZ c - coordZ a
  dx * ey == dy * ex && dx * ez == dz * ex && dy * ez == dz * ey

def forbidden (a b c : Nat) : Bool :=
  decide (a ≠ b ∧ a ≠ c ∧ b ≠ c) && col a b c

def Valid (selected : Nat → Bool) : Prop :=
  ∀ a b c, selected a = true → selected b = true → selected c = true →
    a ≠ b → a ≠ c → b ≠ c → col a b c = false

theorem forbidden_not_all {selected : Nat → Bool} (h : Valid selected) {a b c : Nat}
    (hc : forbidden a b c = true) :
    ¬ (selected a = true ∧ selected b = true ∧ selected c = true) := by
  simp only [forbidden, Bool.and_eq_true, decide_eq_true_eq] at hc
  rintro ⟨ha, hb, hd⟩
  have key := h a b c ha hb hd hc.1.1 hc.1.2.1 hc.1.2.2
  simp [key] at hc

/-- A site survives exactly when it forms no forbidden triple with two interior sites. -/
def survives (inside : List Nat) (p : Nat) : Bool :=
  !(inside.any (fun a => inside.any (fun b => forbidden a b p)))

def free (inside : List Nat) : List Nat := outside.filter (survives inside)

theorem selected_survives {selected : Nat → Bool} {inside : List Nat} {p : Nat}
    (h : Valid selected) (hi : ∀ q ∈ inside, selected q = true) (hp : selected p = true) :
    survives inside p = true := by
  simp only [survives, Bool.not_eq_true', List.any_eq_false]
  intro a ha
  intro hx
  obtain ⟨b, hb, hbad⟩ := List.any_eq_true.mp hx
  exact forbidden_not_all h hbad ⟨hi a ha, hi b hb, hp⟩

theorem exterior_count {selected : Nat → Bool} {inside : List Nat}
    (h : Valid selected) (hi : ∀ p ∈ inside, selected p = true) :
    outside.countP selected = (free inside).countP selected := by
  rw [free, List.countP_filter]
  apply List.countP_congr
  intro p _
  rw [Bool.and_eq_true]
  exact ⟨fun hp => ⟨hp, selected_survives h hi hp⟩, And.left⟩

#print axioms exterior_count

end Ext18
