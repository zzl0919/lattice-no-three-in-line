import ExtBranch

/-! The twelve interior representatives use one 64-bit mask for each layer in
increasing height. Bit x+8*y encodes the site at horizontal position (x,y).
Both choices of which end faces the opposite half are represented. -/
namespace Ext18

def representatives : List (List Nat) := [
  [3459903890262204682, 4761501222983174424, 1732059155981931521, 729885231545091120],
  [729885231545091120, 1732056823810233410, 77762009084594456, 3495932687281168650],
  [1247511116234491170, 5210668617177800710, 1300062555126105440, 9802700328708186180],
  [1247511116234491170, 5787129369481224198, 723601802822681952, 9802700328708186180],
  [729885231545091120, 1732056823814427714, 77762008547723544, 3495932687281168650],
  [729885231545091120, 1732056823814427714, 221877188033644824, 3495932687281168650],
  [729885231545091120, 1732056823814427714, 4761501222983174424, 3495932687281168650],
  [729885231545091120, 1732056823814427714, 221877196623448344, 3495932687281168650],
  [729885231545091120, 1732059018542978049, 4761501222983174424, 3495932687281168650],
  [729885231545091120, 1732056819519722499, 4761501222983174424, 3495932687281168650],
  [729885231545091120, 1732056819519722499, 221877196623448344, 3495932687281168650],
  [729885231545091120, 1732059018509423619, 4761501222983174424, 3495932687281168650]]

def orientedRepresentatives : List (List Nat) :=
  representatives.flatMap (fun masks => [masks, masks.reverse])

def innerSites (masks : List Nat) : List Nat :=
  (List.range 256).filter (fun p => (masks[p / 64]?.getD 0).testBit (p % 64))

theorem representative_sizes :
    representatives.length = 12 ∧ orientedRepresentatives.length = 24 ∧
      orientedRepresentatives.all (fun masks =>
        masks.length == 4 && (innerSites masks).length == 60) = true := by decide +kernel

theorem all_exterior_checks :
    orientedRepresentatives.all (fun masks => slabCheck (innerSites masks) 18) = true := by
  native_decide

/-- Every valid point set containing one of the 24 oriented interiors has at most
18 points in the opposite half of the cube. -/
theorem fixed_interiors_exterior_le_eighteen {s : Nat → Bool} {masks : List Nat}
    (hv : Valid s) (hr : masks ∈ orientedRepresentatives)
    (hi : ∀ p ∈ innerSites masks, s p = true) : outside.countP s ≤ 18 :=
  slabCheck_sound hv hi (List.all_eq_true.mp all_exterior_checks masks hr)

#print axioms representative_sizes
#print axioms all_exterior_checks
#print axioms fixed_interiors_exterior_le_eighteen

end Ext18
