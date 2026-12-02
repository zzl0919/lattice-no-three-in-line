import Std

/-!
Independent finite calculation for the 8 x 8 x 8 Euclidean no-three-in-line
problem. Certificates below refer to the enumeration and midpoint test defined
in this file. The interpretation of the enumeration as exhaustive is justified
in the accompanying mathematical argument.
-/
namespace EightLayers

abbrev Mask := UInt64
private def bit (p : Nat) : Mask := (1 : UInt64) <<< UInt64.ofNat p
private def xs := List.range 8
private def cells := List.range 64

private def makeTable (f : Nat → Nat → Mask) : Array (Array Mask) :=
  (cells.map fun a => (cells.map (f a)).toArray).toArray

private def line (a b : Nat) : Mask :=
  if a = b then 0 else
    cells.foldl (fun (mask : Mask) (c : Nat) =>
      let x := Int.ofNat (a % 8)
      let y := Int.ofNat (a / 8)
      let u := Int.ofNat (b % 8)
      let v := Int.ofNat (b / 8)
      let h := Int.ofNat (c % 8)
      let k := Int.ofNat (c / 8)
      if c != a && c != b && (h-x)*(v-y) == (k-y)*(u-x)
      then mask ||| bit c else mask) 0

private def pairs : List (Nat × Nat) :=
  xs.flatMap fun x => (xs.filter (fun y => x<y)).map (fun y => (x,y))

private def fill (lines : Array (Array Mask)) :
    Nat → Nat → List Nat → Mask → Mask → List Mask
  | 0, _, _, selected, _ => [selected]
  | fuel+1, row, points, selected, blocked =>
    pairs.flatMap fun (i,j) => Id.run do
      let a := 8*row+i
      let b := 8*row+j
      let fresh := bit a ||| bit b
      if fresh &&& blocked != 0 then return []
      let ab := lines[a]![b]!
      if ab &&& selected != 0 then return []
      let invalid := points.foldl (fun m p => m ||| lines[a]![p]! ||| lines[b]![p]!) (ab ||| blocked)
      return fill lines fuel (row+1) (a::b::points) (selected ||| fresh) invalid

private def mid (a b : Nat) : Mask :=
  let x := a%8+b%8
  let y := a/8+b/8
  if x%2=0 && y%2=0 then bit (x/2 + 8*(y/2)) else 0

/-- Two equal vertical gaps force the middle point's horizontal coordinates
to be the coordinatewise average of the two outer points. -/
def finiteTest : Bool := Id.run do
  let boards := fill (makeTable line) 8 0 [] 0 0
  if boards.length != 380 then return false
  let middle := makeTable mid
  let coords := boards.map (fun m => cells.filter (fun p => m &&& bit p != 0))
  for a in coords do
    let fromA := (cells.map (fun v => a.foldl (fun m u => m ||| middle[u]![v]!) 0)).toArray
    for c in coords do
      let blocked := c.foldl (fun m v => m ||| fromA[v]!) 0
      if boards.any (fun b => b &&& blocked == 0) then return false
  return true

theorem eight_layer_certificate : finiteTest = true := by native_decide

/-- Every five-element subset of {0,...,7} contains a three-term arithmetic
progression, represented here by the ordered triple of distinct levels. -/
def heightTest : Bool := (List.range 256).all fun m =>
  let s := xs.filter fun j => m.testBit j
  s.length ≤ 4 || s.any fun a => s.any fun b => a < b && s.contains (2*b-a)

theorem height_certificate : heightTest = true := by decide +kernel

#print axioms eight_layer_certificate
#print axioms height_certificate
end EightLayers
