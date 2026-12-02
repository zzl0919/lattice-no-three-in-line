import Std

/-! Exact stabilizer of the 194-point configuration in the 12 by 12 by 12
integer cube. Bit x + 12*y + 144*z is set precisely at the point (x,y,z).
The six permutations, in order, are xyz, xzy, yxz, yzx, zxy, zyx.
Index 8*k + m permutes by k, then replaces output coordinate j by
11 minus itself if bit j of m is 1 (x is bit 0). -/

namespace Symmetry194

structure Point where
  x : Fin 12
  y : Fin 12
  z : Fin 12
  deriving DecidableEq

def index (p : Point) : Nat := p.x.val + 12*p.y.val + 144*p.z.val

def mask : Nat :=
  0x44014022000960011002408201000808102209000408250000480040000924090000802820040201000400280010180008024001004441008000020180000041000280000908290000a20080400000000100841010140002400620040000100000000000100080080011008800100100080000000000080000200460024000280808210080000000020100450000941090000140008200000180400001008222008002401000180800140020008040200414010000902490000200120000a410200090440810100080410240088006900044028022000

def occupied (p : Point) : Bool := mask.testBit (index p)

private def permute (k : Nat) (p : Point) : Point :=
  match k with
  | 0 => p
  | 1 => ⟨p.x, p.z, p.y⟩
  | 2 => ⟨p.y, p.x, p.z⟩
  | 3 => ⟨p.y, p.z, p.x⟩
  | 4 => ⟨p.z, p.x, p.y⟩
  | _ => ⟨p.z, p.y, p.x⟩

private def flip (b : Bool) (t : Fin 12) : Fin 12 :=
  if b then ⟨11-t.val, by omega⟩ else t

private def act (g : Nat) (p : Point) : Point :=
  let q := permute (g / 8) p
  ⟨flip (g.testBit 0) q.x, flip (g.testBit 1) q.y, flip (g.testBit 2) q.z⟩

def transform (g : Fin 48) (p : Point) : Point := act g.val p

def Preserves (g : Fin 48) : Prop :=
  ∀ p : Point, occupied (transform g p) = occupied p

def stabilizerIds : List Nat := [0,7,9,14,16,23,25,30,34,37,42,45]

private def grid : List Point :=
  let axis := List.finRange 12
  axis.flatMap fun z => axis.flatMap fun y => axis.map fun x => ⟨x,y,z⟩

private theorem mem_grid (p : Point) : p ∈ grid := by
  rcases p with ⟨x,y,z⟩
  have axis (t : Fin 12) : t ∈ List.finRange 12 := List.mem_ofFn.mpr ⟨t, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨z, axis z, List.mem_flatMap.mpr ?_⟩
  exact ⟨y, axis y, List.mem_map.mpr ⟨x, axis x, rfl⟩⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def occupiedPoints : List Point := grid.filter occupied

theorem mem_occupiedPoints (p : Point) : p ∈ occupiedPoints ↔ occupied p = true := by
  simp [occupiedPoints, mem_grid p]

def occupiedIndices : List Nat := occupiedPoints.map index

theorem witness_size : occupiedIndices.length = 194 := by decide +kernel

-- Distinct identifiers already give distinct images of the point (0,1,2).
theorem distinct_transformations :
    ((List.finRange 48).map fun g => transform g ⟨0,1,2⟩).Nodup := by decide +kernel

def keeps (g : Nat) : Bool :=
  grid.all fun p => occupied (act g p) == occupied p

private theorem preserves_iff (g : Fin 48) : Preserves g ↔ keeps g.val = true := by
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro p _
    exact beq_iff_eq.mpr (h p)
  · intro h p
    exact beq_iff_eq.mp (List.all_eq_true.mp h p (mem_grid p))

theorem computed_stabilizer :
    (List.range 48).filter keeps = stabilizerIds := by decide +kernel

theorem stabilizer_exact (g : Fin 48) :
    Preserves g ↔ g.val ∈ stabilizerIds := by
  rw [← computed_stabilizer, List.mem_filter, preserves_iff]
  simp [List.mem_range.mpr g.isLt]

theorem stabilizer_order : ((List.range 48).filter keeps).length = 12 := by
  rw [computed_stabilizer]
  rfl

#print axioms witness_size
#print axioms distinct_transformations
#print axioms stabilizer_exact
#print axioms stabilizer_order

end Symmetry194
