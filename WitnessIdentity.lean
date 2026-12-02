import Cube12
import Symmetry194

/-! The no-three-in-line witness and the symmetry witness are the same
ordered list of coordinate triples. Both lists use increasing x + 12*y + 144*z. -/

namespace WitnessIdentity

def toGrid (p : Symmetry194.Point) : Grid.Point := ⟨p.x.val, p.y.val, p.z.val⟩

theorem same_points :
    Symmetry194.occupiedPoints.map toGrid = Grid.cube12Witness := by decide +kernel

private theorem toGrid_injective {p q : Symmetry194.Point} (eq : toGrid p = toGrid q) : p = q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨u,v,w⟩
  simp only [toGrid, Grid.Point.mk.injEq] at eq
  rcases eq with ⟨hx, hy, hz⟩
  have ex : x = u := Fin.ext (Int.ofNat.inj hx)
  have ey : y = v := Fin.ext (Int.ofNat.inj hy)
  have ez : z = w := Fin.ext (Int.ofNat.inj hz)
  cases ex; cases ey; cases ez; rfl

theorem mem_witness (p : Symmetry194.Point) :
    toGrid p ∈ Grid.cube12Witness ↔ Symmetry194.occupied p = true := by
  rw [← same_points, List.mem_map]
  constructor
  · rintro ⟨q, hq, h⟩
    simpa only [toGrid_injective h] using (Symmetry194.mem_occupiedPoints q).mp hq
  · intro hp
    exact ⟨p, (Symmetry194.mem_occupiedPoints p).mpr hp, rfl⟩

private theorem bool_iff (a b : Bool) : (a = true ↔ b = true) ↔ a = b := by
  cases a <;> cases b <;> decide

theorem witness_stabilizer_exact (g : Fin 48) :
    (∀ p : Symmetry194.Point,
      toGrid (Symmetry194.transform g p) ∈ Grid.cube12Witness ↔ toGrid p ∈ Grid.cube12Witness) ↔
      g.val ∈ Symmetry194.stabilizerIds := by
  simpa only [mem_witness, bool_iff, Symmetry194.Preserves] using Symmetry194.stabilizer_exact g

#print axioms same_points
#print axioms witness_stabilizer_exact

end WitnessIdentity
