import SlabRules61

namespace Grid.SlabUpper
open Std.Sat

inductive SquareMove
  | reflectX | reflectY | swap
deriving DecidableEq, Repr

def movePoint : SquareMove → Point → Point
  | .reflectX,p => ⟨7-p.x,p.y,p.z⟩
  | .reflectY,p => ⟨p.x,7-p.y,p.z⟩
  | .swap,p => ⟨p.y,p.x,p.z⟩

private theorem move_involutive (g : SquareMove) (p : Point) :
    movePoint g (movePoint g p) = p := by
  cases g <;> cases p <;> simp [movePoint] <;> omega

private theorem move_collinear (g : SquareMove) (a b c : Point) :
    collinear (movePoint g a) (movePoint g b) (movePoint g c) = collinear a b c := by
  cases g <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [movePoint,collinear,Bool.and_eq_true,beq_iff_eq,Int.sub_mul,Int.mul_sub] <;>
    simp only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] <;> omega

def transform : List SquareMove → List Point → List Point
  | [], ps => ps
  | g::gs, ps => (transform gs ps).map (movePoint g)

theorem transform_nd (gs : List SquareMove) (ps : List Point) (nd : ps.Nodup) :
    (transform gs ps).Nodup := by
  induction gs with
  | nil => exact nd
  | cons g gs ih =>
    apply List.pairwise_map.mpr
    apply ih.imp
    intro a b hab eqn
    exact hab (by simpa [move_involutive] using congrArg (movePoint g) eqn)

theorem transform_box (gs : List SquareMove) (ps : List Point)
    (box : ∀ p ∈ ps, inBox 8 8 4 p = true) :
    ∀ p ∈ transform gs ps, inBox 8 8 4 p = true := by
  induction gs with
  | nil => exact box
  | cons g gs ih =>
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have hb := ih q hq
    cases g <;> simp [inBox,movePoint] at * <;> omega

theorem transform_clear (gs : List SquareMove) (ps : List Point) (good : Clear ps) :
    Clear (transform gs ps) := by
  induction gs with
  | nil => exact good
  | cons g gs ih =>
    intro a b c h
    have back := h.map (movePoint g)
    change (([a,b,c].map (movePoint g)).Sublist
      (((transform gs ps).map (movePoint g)).map (movePoint g))) at back
    simp only [List.map_map,Function.comp_def,move_involutive,List.map_id_fun] at back
    change ([movePoint g a,movePoint g b,movePoint g c]).Sublist (List.map id (transform gs ps)) at back
    rw [List.map_id] at back
    simpa [move_collinear] using ih _ _ _ back

private theorem transform_count (gs : List SquareMove) (ps : List Point) (z : Nat) :
    countAt (transform gs ps) Point.z z = countAt ps Point.z z := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change ((List.map (movePoint g) (transform gs ps)).filter (fun p => p.z == (z:Int))).length = _
    rw [List.filter_map,List.length_map]
    cases g <;> exact ih

theorem transform_profile (gs : List SquareMove) (ps : List Point) :
    profile (transform gs ps) = profile ps := by simp only [profile,transform_count]

def site61 (z i : Nat) : Point := ⟨i%8,i/8,z⟩

def moveCell (g : SquareMove) (i : Nat) : Nat :=
  match g with
  | .reflectX => 7-i%8+8*(i/8)
  | .reflectY => i%8+8*(7-i/8)
  | .swap => i/8+8*(i%8)

private theorem moveCell_small (g : SquareMove) (i : Nat) (hi : i<64) :
    moveCell g i < 64 := by cases g <;> simp [moveCell] <;> omega

private theorem moveCell_point (g : SquareMove) (z i : Nat) (hi : i<64) :
    movePoint g (site61 z i) = site61 z (moveCell g i) := by
  cases g <;> simp [movePoint,site61,moveCell] <;> omega

def preCell : List SquareMove → Nat → Nat
  | [], i => i
  | g::gs, i => preCell gs (moveCell g i)

private theorem preCell_small (gs : List SquareMove) (i : Nat) (hi : i<64) :
    preCell gs i < 64 := by
  induction gs generalizing i with
  | nil => exact hi
  | cons g gs ih => exact ih _ (moveCell_small g i hi)

private theorem transformed_occupancy (gs : List SquareMove) (ps : List Point) (z i : Nat)
    (hi : i<64) : site61 z i ∈ transform gs ps ↔ site61 z (preCell gs i) ∈ ps := by
  induction gs generalizing i with
  | nil => rfl
  | cons g gs ih =>
    change _ ∈ List.map (movePoint g) _ ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨q,hq,eqn⟩
      have orig : q = site61 z (moveCell g i) := by
        simpa [move_involutive,moveCell_point g z i hi] using congrArg (movePoint g) eqn
      exact (ih _ (moveCell_small g i hi)).mp (orig ▸ hq)
    · intro h
      have hh := (ih _ (moveCell_small g i hi)).mpr h
      refine ⟨site61 z (moveCell g i),hh,?_⟩
      rw [← moveCell_point g z i hi,move_involutive]

def MatchesAnchor (ps : List Point) (z mask : Nat) : Prop :=
  ∀ i < 64, decide (site61 z i ∈ ps) = mask.testBit i

def squareMoves : List (List SquareMove) :=
  [[],[.reflectX],[.reflectY],[.reflectX,.reflectY],
   [.swap],[.swap,.reflectX],[.swap,.reflectY],[.swap,.reflectX,.reflectY]]

def matchesImage (gs : List SquareMove) (source target : Nat) : Bool :=
  (List.range 64).all fun i => source.testBit (preCell gs i) == target.testBit i

theorem image_matches (gs : List SquareMove) (source target : Nat)
    (test : matchesImage gs source target = true) (ps : List Point) (z : Nat)
    (anchorEq : MatchesAnchor ps z source) : MatchesAnchor (transform gs ps) z target := by
  intro i hi
  have same : decide (site61 z i ∈ transform gs ps) =
      decide (site61 z (preCell gs i) ∈ ps) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using transformed_occupancy gs ps z i hi
  rw [same,anchorEq _ (preCell_small gs i hi)]
  exact beq_iff_eq.mp (List.all_eq_true.mp test i (List.mem_range.mpr hi))

def orbitCover (catalog reps : List Nat) : Bool :=
  catalog.all fun source => reps.any fun target => squareMoves.any fun g => matchesImage g source target

def blockAnchor (z mask : Nat) : CNF.Clause Nat :=
  (List.range 64).map fun i => (64*z+i,!mask.testBit i)

def fixedAnchor (z mask : Nat) : CNF Nat :=
  (List.range 64).map fun i => [(64*z+i,mask.testBit i)]

private theorem assign_at (ps : List Point) (z i : Nat) (hz : z<4) (hi : i<64) :
    assignment61 ps (64*z+i) = decide (site61 z i ∈ ps) := by
  have decodeEq : decode (64*z+i) = site61 z i := by
    simp [decode,site61]
    omega
  simp [assignment61,show 64*z+i<256 by omega,assignment,decodeEq]

theorem block_of_nonmatch (ps : List Point) (z mask : Nat) (hz : z<4)
    (miss : ¬ MatchesAnchor ps z mask) :
    (blockAnchor z mask).eval (assignment61 ps) = true := by
  apply List.any_eq_true.mpr
  have ex : ∃ i, i<64 ∧ decide (site61 z i ∈ ps) ≠ mask.testBit i := by
    apply Classical.byContradiction
    intro nope
    apply miss
    intro i hi
    exact Classical.byContradiction (fun no => nope ⟨i,hi,no⟩)
  obtain ⟨i,hi,diff⟩ := ex
  refine ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,?_⟩
  simp only [assign_at ps z i hz hi,beq_iff_eq]
  cases first : decide (site61 z i ∈ ps) <;> cases second : mask.testBit i <;> simp_all

theorem fixed_of_match (ps : List Point) (z mask : Nat) (hz : z<4)
    (hm : MatchesAnchor ps z mask) :
    CNF.eval (assignment61 ps) (fixedAnchor z mask) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  simpa [CNF.Clause.eval, assign_at ps z i hz (List.mem_range.mp hi)] using hm i (List.mem_range.mp hi)

end Grid.SlabUpper
