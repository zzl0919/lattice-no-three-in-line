/- A 194-point configuration in the 12³ integer grid. Lean 4.19.0 with Std.
   Recheck with: lean -j1 Cube12.lean
   Each suffix is checked separately to limit the size of each kernel reduction. -/
import Std

namespace Grid

structure Point where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

/-- The three entries of (b-a) × (c-a) vanish simultaneously. -/
def collinear (a b c : Point) : Bool :=
  (b.x - a.x) * (c.y - a.y) == (b.y - a.y) * (c.x - a.x) &&
  (b.x - a.x) * (c.z - a.z) == (b.z - a.z) * (c.x - a.x) &&
  (b.y - a.y) * (c.z - a.z) == (b.z - a.z) * (c.y - a.y)

def inCube (n : Nat) (p : Point) : Bool :=
  0 ≤ p.x && p.x < (n : Int) && 0 ≤ p.y && p.y < (n : Int) &&
  0 ≤ p.z && p.z < (n : Int)

/-- A list enumerating k distinct points, all in the cube, with no collinear triple.
The three-element sublists enumerate every unordered triple once. -/
def HasConfiguration (n k : Nat) : Prop :=
  ∃ ps : List Point, ps.length = k ∧ ps.Nodup ∧
    (∀ p ∈ ps, inCube n p = true) ∧
    (∀ a b c, [a, b, c].Sublist ps → collinear a b c = false)


-- Two integer linear forms. Any collinear triple has the same projected slope
-- from its first point, even after multiplying and taking the floor.
def den (a b : Point) : Int :=
  (b.x-a.x) + 512*(b.y-a.y) + 262144*(b.z-a.z)

def num (a b : Point) : Int :=
  (b.x-a.x) + 1024*(b.y-a.y) + 1048576*(b.z-a.z)

def key (a b : Point) : Int := (281474976710656 * num a b) / den a b

theorem projection {a b c : Point} (h : collinear a b c = true) :
    num a b * den a c = num a c * den a b := by
  simp only [collinear, Bool.and_eq_true, beq_iff_eq] at h
  unfold num den
  generalize b.x - a.x = bx at *
  generalize b.y - a.y = by' at *
  generalize b.z - a.z = bz at *
  generalize c.x - a.x = cx at *
  generalize c.y - a.y = cy at *
  generalize c.z - a.z = cz at *
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm,
    Int.mul_comm] at *
  simp only [← Int.mul_assoc] at *
  omega

theorem same_key {a b c : Point} (hb : 0 < den a b) (hc : 0 < den a c)
    (h : collinear a b c = true) : key a b = key a c := by
  have hp := projection h
  unfold key
  rw [← Int.mul_ediv_mul_of_pos_left (281474976710656 * num a b) (den a b) hc,
      ← Int.mul_ediv_mul_of_pos_left (281474976710656 * num a c) (den a c) hb,
      Int.mul_assoc, hp, ← Int.mul_assoc, Int.mul_comm (den a b) (den a c)]

def ascending : List Int → Bool
  | [] | [_] => true
  | x :: y :: xs => decide (x < y) && ascending (y :: xs)

theorem ascending_pairwise {l : List Int} (ok : ascending l = true) :
    l.Pairwise (· < ·) := by
  induction l using ascending.induct with
  | case1 => simp
  | case2 => simp
  | case3 x y xs ih =>
    simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hy := ih ok.2
    exact List.pairwise_cons.mpr ⟨by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ok.1
      · exact Int.lt_trans ok.1 (List.rel_of_pairwise_cons hy hz'), hy⟩

inductive Tree where
  | tip
  | node (left : Tree) (value : Int) (right : Tree)

def put (v : Int) : Tree → Tree
  | .tip => .node .tip v .tip
  | .node l w r =>
    if v < w then .node (put v l) w r else .node l w (put v r)

def flatten : Tree → List Int
  | .tip => []
  | .node l w r => flatten l ++ w :: flatten r

theorem put_perm (v : Int) (t : Tree) :
    (flatten (put v t)).Perm (v :: flatten t) := by
  induction t with
  | tip => exact List.Perm.refl _
  | node l w r hl hr =>
    simp only [put]
    split
    · exact hl.append_right _
    · exact ((hr.cons w).append_left _).trans
        (((List.Perm.swap _ _ _).append_left _).trans
          List.perm_middle)

def tree : List Int → Tree
  | [] => .tip
  | x :: xs => put x (tree xs)

theorem tree_perm (xs : List Int) : (flatten (tree xs)).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (put_perm _ _).trans (ih.cons x)

def byAngle (a : Point) (xs : List Point) : Bool :=
  xs.all (fun b => decide (0 < den a b)) &&
    ascending (flatten (tree (xs.map (key a))))

theorem byAngle_spec {a b c : Point} {xs : List Point}
    (ok : byAngle a xs = true) (sub : [b, c].Sublist xs) :
    collinear a b c = false := by
  simp only [byAngle, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have sortND := (ascending_pairwise ok.2).imp (fun h => Int.ne_of_lt h)
  have nd : (xs.map (key a)).Nodup := (tree_perm _).nodup sortND
  have distinct := List.Nodup.sublist (sub.map (key a)) nd
  have hn : key a b ≠ key a c := by simpa [List.Nodup] using distinct
  cases e : collinear a b c with
  | false => rfl
  | true =>
    exact False.elim (hn (same_key (ok.1 _ (sub.subset (by simp)))
      (ok.1 _ (sub.subset (by simp))) e))

def angles : List Point → Bool
  | [] => true
  | a :: xs => byAngle a xs && angles xs

theorem angles_spec {a b c : Point} {xs : List Point}
    (ok : angles xs = true) (sub : [a,b,c].Sublist xs) :
    collinear a b c = false := by
  induction xs with
  | nil => cases sub
  | cons v vs ih =>
    simp only [angles, Bool.and_eq_true] at ok
    cases sub with
    | cons _ rest => exact ih ok.2 rest
    | cons₂ _ rest => exact byAngle_spec ok.1 rest

theorem angles_nodup {xs : List Point} (ok : angles xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    simp only [angles, byAngle, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    refine List.nodup_cons.mpr ⟨?_, ih ok.2⟩
    intro h
    simpa [den] using ok.1.1 a h


set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def s194 : List Point := []
private theorem ok194 : angles s194 = true := rfl

private def s193 := (⟨10,10,11⟩ : Point) :: s194
private theorem ok193 : angles s193 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok194⟩

private def s192 := (⟨6,10,11⟩ : Point) :: s193
private theorem ok192 : angles s192 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok193⟩

private def s191 := (⟨8,9,11⟩ : Point) :: s192
private theorem ok191 : angles s191 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok192⟩

private def s190 := (⟨6,9,11⟩ : Point) :: s191
private theorem ok190 : angles s190 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok191⟩

private def s189 := (⟨9,8,11⟩ : Point) :: s190
private theorem ok189 : angles s189 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok190⟩

private def s188 := (⟨5,8,11⟩ : Point) :: s189
private theorem ok188 : angles s188 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok189⟩

private def s187 := (⟨3,7,11⟩ : Point) :: s188
private theorem ok187 : angles s187 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok188⟩

private def s186 := (⟨0,7,11⟩ : Point) :: s187
private theorem ok186 : angles s186 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok187⟩

private def s185 := (⟨10,6,11⟩ : Point) :: s186
private theorem ok185 : angles s185 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok186⟩

private def s184 := (⟨9,6,11⟩ : Point) :: s185
private theorem ok184 : angles s184 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok185⟩

private def s183 := (⟨8,5,11⟩ : Point) :: s184
private theorem ok183 : angles s183 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok184⟩

private def s182 := (⟨4,5,11⟩ : Point) :: s183
private theorem ok182 : angles s182 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok183⟩

private def s181 := (⟨5,4,11⟩ : Point) :: s182
private theorem ok181 : angles s181 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok182⟩

private def s180 := (⟨2,4,11⟩ : Point) :: s181
private theorem ok180 : angles s180 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok181⟩

private def s179 := (⟨7,3,11⟩ : Point) :: s180
private theorem ok179 : angles s179 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok180⟩

private def s178 := (⟨1,3,11⟩ : Point) :: s179
private theorem ok178 : angles s178 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok179⟩

private def s177 := (⟨4,2,11⟩ : Point) :: s178
private theorem ok177 : angles s177 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok178⟩

private def s176 := (⟨3,1,11⟩ : Point) :: s177
private theorem ok176 : angles s176 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok177⟩

private def s175 := (⟨7,0,11⟩ : Point) :: s176
private theorem ok175 : angles s175 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok176⟩

private def s174 := (⟨0,0,11⟩ : Point) :: s175
private theorem ok174 : angles s174 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok175⟩

private def s173 := (⟨5,11,10⟩ : Point) :: s174
private theorem ok173 : angles s173 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok174⟩

private def s172 := (⟨1,11,10⟩ : Point) :: s173
private theorem ok172 : angles s172 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok173⟩

private def s171 := (⟨7,10,10⟩ : Point) :: s172
private theorem ok171 : angles s171 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok172⟩

private def s170 := (⟨4,10,10⟩ : Point) :: s171
private theorem ok170 : angles s170 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok171⟩

private def s169 := (⟨2,9,10⟩ : Point) :: s170
private theorem ok169 : angles s169 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok170⟩

private def s168 := (⟨7,8,10⟩ : Point) :: s169
private theorem ok168 : angles s168 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok169⟩

private def s167 := (⟨1,8,10⟩ : Point) :: s168
private theorem ok167 : angles s167 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok168⟩

private def s166 := (⟨10,7,10⟩ : Point) :: s167
private theorem ok166 : angles s166 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok167⟩

private def s165 := (⟨8,7,10⟩ : Point) :: s166
private theorem ok165 : angles s165 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok166⟩

private def s164 := (⟨2,6,10⟩ : Point) :: s165
private theorem ok164 : angles s164 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok165⟩

private def s163 := (⟨11,5,10⟩ : Point) :: s164
private theorem ok163 : angles s163 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok164⟩

private def s162 := (⟨10,4,10⟩ : Point) :: s163
private theorem ok162 : angles s162 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok163⟩

private def s161 := (⟨3,3,10⟩ : Point) :: s162
private theorem ok161 : angles s161 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok162⟩

private def s160 := (⟨0,3,10⟩ : Point) :: s161
private theorem ok160 : angles s160 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok161⟩

private def s159 := (⟨9,2,10⟩ : Point) :: s160
private theorem ok159 : angles s159 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok160⟩

private def s158 := (⟨6,2,10⟩ : Point) :: s159
private theorem ok158 : angles s158 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok159⟩

private def s157 := (⟨11,1,10⟩ : Point) :: s158
private theorem ok157 : angles s157 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok158⟩

private def s156 := (⟨8,1,10⟩ : Point) :: s157
private theorem ok156 : angles s156 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok157⟩

private def s155 := (⟨3,0,10⟩ : Point) :: s156
private theorem ok155 : angles s155 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok156⟩

private def s154 := (⟨5,11,9⟩ : Point) :: s155
private theorem ok154 : angles s154 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok155⟩

private def s153 := (⟨3,11,9⟩ : Point) :: s154
private theorem ok153 : angles s153 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok154⟩

private def s152 := (⟨9,10,9⟩ : Point) :: s153
private theorem ok152 : angles s152 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok153⟩

private def s151 := (⟨10,9,9⟩ : Point) :: s152
private theorem ok151 : angles s151 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok152⟩

private def s150 := (⟨1,9,9⟩ : Point) :: s151
private theorem ok150 : angles s150 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok151⟩

private def s149 := (⟨4,8,9⟩ : Point) :: s150
private theorem ok149 : angles s149 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok150⟩

private def s148 := (⟨2,7,9⟩ : Point) :: s149
private theorem ok148 : angles s148 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok149⟩

private def s147 := (⟨1,6,9⟩ : Point) :: s148
private theorem ok147 : angles s147 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok148⟩

private def s146 := (⟨11,5,9⟩ : Point) :: s147
private theorem ok146 : angles s146 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok147⟩

private def s145 := (⟨8,4,9⟩ : Point) :: s146
private theorem ok145 : angles s145 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok146⟩

private def s144 := (⟨0,4,9⟩ : Point) :: s145
private theorem ok144 : angles s144 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok145⟩

private def s143 := (⟨11,3,9⟩ : Point) :: s144
private theorem ok143 : angles s143 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok144⟩

private def s142 := (⟨7,2,9⟩ : Point) :: s143
private theorem ok142 : angles s142 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok143⟩

private def s141 := (⟨9,1,9⟩ : Point) :: s142
private theorem ok141 : angles s141 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok142⟩

private def s140 := (⟨6,1,9⟩ : Point) :: s141
private theorem ok140 : angles s140 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok141⟩

private def s139 := (⟨4,0,9⟩ : Point) :: s140
private theorem ok139 : angles s139 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok140⟩

private def s138 := (⟨6,11,8⟩ : Point) :: s139
private theorem ok138 : angles s138 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok139⟩

private def s137 := (⟨2,11,8⟩ : Point) :: s138
private theorem ok137 : angles s137 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok138⟩

private def s136 := (⟨10,10,8⟩ : Point) :: s137
private theorem ok136 : angles s136 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok137⟩

private def s135 := (⟨4,10,8⟩ : Point) :: s136
private theorem ok135 : angles s135 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok136⟩

private def s134 := (⟨7,9,8⟩ : Point) :: s135
private theorem ok134 : angles s134 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok135⟩

private def s133 := (⟨9,7,8⟩ : Point) :: s134
private theorem ok133 : angles s133 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok134⟩

private def s132 := (⟨0,7,8⟩ : Point) :: s133
private theorem ok132 : angles s132 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok133⟩

private def s131 := (⟨11,6,8⟩ : Point) :: s132
private theorem ok131 : angles s131 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok132⟩

private def s130 := (⟨10,4,8⟩ : Point) :: s131
private theorem ok130 : angles s130 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok131⟩

private def s129 := (⟨4,4,8⟩ : Point) :: s130
private theorem ok129 : angles s129 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok130⟩

private def s128 := (⟨1,3,8⟩ : Point) :: s129
private theorem ok128 : angles s128 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok129⟩

private def s127 := (⟨11,2,8⟩ : Point) :: s128
private theorem ok127 : angles s127 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok128⟩

private def s126 := (⟨3,1,8⟩ : Point) :: s127
private theorem ok126 : angles s126 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok127⟩

private def s125 := (⟨0,1,8⟩ : Point) :: s126
private theorem ok125 : angles s125 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok126⟩

private def s124 := (⟨7,0,8⟩ : Point) :: s125
private theorem ok124 : angles s124 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok125⟩

private def s123 := (⟨1,0,8⟩ : Point) :: s124
private theorem ok123 : angles s123 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok124⟩

private def s122 := (⟨11,11,7⟩ : Point) :: s123
private theorem ok122 : angles s122 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok123⟩

private def s121 := (⟨8,11,7⟩ : Point) :: s122
private theorem ok121 : angles s121 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok122⟩

private def s120 := (⟨3,10,7⟩ : Point) :: s121
private theorem ok120 : angles s120 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok121⟩

private def s119 := (⟨1,10,7⟩ : Point) :: s120
private theorem ok119 : angles s119 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok120⟩

private def s118 := (⟨9,9,7⟩ : Point) :: s119
private theorem ok118 : angles s118 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok119⟩

private def s117 := (⟨11,8,7⟩ : Point) :: s118
private theorem ok117 : angles s117 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok118⟩

private def s116 := (⟨2,8,7⟩ : Point) :: s117
private theorem ok116 : angles s116 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok117⟩

private def s115 := (⟨0,5,7⟩ : Point) :: s116
private theorem ok115 : angles s115 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok116⟩

private def s114 := (⟨3,4,7⟩ : Point) :: s115
private theorem ok114 : angles s114 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok115⟩

private def s113 := (⟨10,3,7⟩ : Point) :: s114
private theorem ok113 : angles s113 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok114⟩

private def s112 := (⟨4,3,7⟩ : Point) :: s113
private theorem ok112 : angles s112 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok113⟩

private def s111 := (⟨8,2,7⟩ : Point) :: s112
private theorem ok111 : angles s111 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok112⟩

private def s110 := (⟨0,2,7⟩ : Point) :: s111
private theorem ok110 : angles s110 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok111⟩

private def s109 := (⟨10,1,7⟩ : Point) :: s110
private theorem ok109 : angles s109 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok110⟩

private def s108 := (⟨5,0,7⟩ : Point) :: s109
private theorem ok108 : angles s108 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok109⟩

private def s107 := (⟨2,0,7⟩ : Point) :: s108
private theorem ok107 : angles s107 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok108⟩

private def s106 := (⟨2,11,6⟩ : Point) :: s107
private theorem ok106 : angles s106 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok107⟩

private def s105 := (⟨1,11,6⟩ : Point) :: s106
private theorem ok105 : angles s105 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok106⟩

private def s104 := (⟨9,10,6⟩ : Point) :: s105
private theorem ok104 : angles s104 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok105⟩

private def s103 := (⟨10,9,6⟩ : Point) :: s104
private theorem ok103 : angles s103 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok104⟩

private def s102 := (⟨0,8,6⟩ : Point) :: s103
private theorem ok102 : angles s102 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok103⟩

private def s101 := (⟨0,4,6⟩ : Point) :: s102
private theorem ok101 : angles s101 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok102⟩

private def s100 := (⟨11,2,6⟩ : Point) :: s101
private theorem ok100 : angles s100 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok101⟩

private def s99 := (⟨11,1,6⟩ : Point) :: s100
private theorem ok99 : angles s99 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok100⟩

private def s98 := (⟨8,0,6⟩ : Point) :: s99
private theorem ok98 : angles s98 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok99⟩

private def s97 := (⟨4,0,6⟩ : Point) :: s98
private theorem ok97 : angles s97 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok98⟩

private def s96 := (⟨7,11,5⟩ : Point) :: s97
private theorem ok96 : angles s96 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok97⟩

private def s95 := (⟨3,11,5⟩ : Point) :: s96
private theorem ok95 : angles s95 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok96⟩

private def s94 := (⟨0,10,5⟩ : Point) :: s95
private theorem ok94 : angles s94 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok95⟩

private def s93 := (⟨0,9,5⟩ : Point) :: s94
private theorem ok93 : angles s93 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok94⟩

private def s92 := (⟨11,7,5⟩ : Point) :: s93
private theorem ok92 : angles s92 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok93⟩

private def s91 := (⟨11,3,5⟩ : Point) :: s92
private theorem ok91 : angles s91 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok92⟩

private def s90 := (⟨1,2,5⟩ : Point) :: s91
private theorem ok90 : angles s90 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok91⟩

private def s89 := (⟨2,1,5⟩ : Point) :: s90
private theorem ok89 : angles s89 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok90⟩

private def s88 := (⟨10,0,5⟩ : Point) :: s89
private theorem ok88 : angles s88 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok89⟩

private def s87 := (⟨9,0,5⟩ : Point) :: s88
private theorem ok87 : angles s87 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok88⟩

private def s86 := (⟨9,11,4⟩ : Point) :: s87
private theorem ok86 : angles s86 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok87⟩

private def s85 := (⟨6,11,4⟩ : Point) :: s86
private theorem ok85 : angles s85 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok86⟩

private def s84 := (⟨1,10,4⟩ : Point) :: s85
private theorem ok84 : angles s84 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok85⟩

private def s83 := (⟨11,9,4⟩ : Point) :: s84
private theorem ok83 : angles s83 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok84⟩

private def s82 := (⟨3,9,4⟩ : Point) :: s83
private theorem ok82 : angles s82 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok83⟩

private def s81 := (⟨7,8,4⟩ : Point) :: s82
private theorem ok81 : angles s81 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok82⟩

private def s80 := (⟨1,8,4⟩ : Point) :: s81
private theorem ok80 : angles s80 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok81⟩

private def s79 := (⟨8,7,4⟩ : Point) :: s80
private theorem ok79 : angles s79 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok80⟩

private def s78 := (⟨11,6,4⟩ : Point) :: s79
private theorem ok78 : angles s78 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok79⟩

private def s77 := (⟨9,3,4⟩ : Point) :: s78
private theorem ok77 : angles s77 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok78⟩

private def s76 := (⟨0,3,4⟩ : Point) :: s77
private theorem ok76 : angles s76 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok77⟩

private def s75 := (⟨2,2,4⟩ : Point) :: s76
private theorem ok75 : angles s75 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok76⟩

private def s74 := (⟨10,1,4⟩ : Point) :: s75
private theorem ok74 : angles s74 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok75⟩

private def s73 := (⟨8,1,4⟩ : Point) :: s74
private theorem ok73 : angles s73 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok74⟩

private def s72 := (⟨3,0,4⟩ : Point) :: s73
private theorem ok72 : angles s72 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok73⟩

private def s71 := (⟨0,0,4⟩ : Point) :: s72
private theorem ok71 : angles s71 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok72⟩

private def s70 := (⟨10,11,3⟩ : Point) :: s71
private theorem ok70 : angles s70 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok71⟩

private def s69 := (⟨4,11,3⟩ : Point) :: s70
private theorem ok69 : angles s69 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok70⟩

private def s68 := (⟨11,10,3⟩ : Point) :: s69
private theorem ok68 : angles s68 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok69⟩

private def s67 := (⟨8,10,3⟩ : Point) :: s68
private theorem ok67 : angles s67 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok68⟩

private def s66 := (⟨0,9,3⟩ : Point) :: s67
private theorem ok66 : angles s66 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok67⟩

private def s65 := (⟨10,8,3⟩ : Point) :: s66
private theorem ok65 : angles s65 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok66⟩

private def s64 := (⟨7,7,3⟩ : Point) :: s65
private theorem ok64 : angles s64 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok65⟩

private def s63 := (⟨1,7,3⟩ : Point) :: s64
private theorem ok63 : angles s63 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok64⟩

private def s62 := (⟨0,5,3⟩ : Point) :: s63
private theorem ok62 : angles s62 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok63⟩

private def s61 := (⟨11,4,3⟩ : Point) :: s62
private theorem ok61 : angles s61 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok62⟩

private def s60 := (⟨2,4,3⟩ : Point) :: s61
private theorem ok60 : angles s60 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok61⟩

private def s59 := (⟨4,2,3⟩ : Point) :: s60
private theorem ok59 : angles s59 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok60⟩

private def s58 := (⟨7,1,3⟩ : Point) :: s59
private theorem ok58 : angles s58 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok59⟩

private def s57 := (⟨1,1,3⟩ : Point) :: s58
private theorem ok57 : angles s57 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok58⟩

private def s56 := (⟨9,0,3⟩ : Point) :: s57
private theorem ok56 : angles s56 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok57⟩

private def s55 := (⟨5,0,3⟩ : Point) :: s56
private theorem ok55 : angles s55 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok56⟩

private def s54 := (⟨7,11,2⟩ : Point) :: s55
private theorem ok54 : angles s54 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok55⟩

private def s53 := (⟨5,10,2⟩ : Point) :: s54
private theorem ok53 : angles s53 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok54⟩

private def s52 := (⟨2,10,2⟩ : Point) :: s53
private theorem ok52 : angles s52 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok53⟩

private def s51 := (⟨4,9,2⟩ : Point) :: s52
private theorem ok51 : angles s51 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok52⟩

private def s50 := (⟨0,8,2⟩ : Point) :: s51
private theorem ok50 : angles s50 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok51⟩

private def s49 := (⟨11,7,2⟩ : Point) :: s50
private theorem ok49 : angles s49 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok50⟩

private def s48 := (⟨3,7,2⟩ : Point) :: s49
private theorem ok48 : angles s48 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok49⟩

private def s47 := (⟨0,6,2⟩ : Point) :: s48
private theorem ok47 : angles s47 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok48⟩

private def s46 := (⟨10,5,2⟩ : Point) :: s47
private theorem ok46 : angles s46 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok47⟩

private def s45 := (⟨9,4,2⟩ : Point) :: s46
private theorem ok45 : angles s45 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok46⟩

private def s44 := (⟨7,3,2⟩ : Point) :: s45
private theorem ok44 : angles s44 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok45⟩

private def s43 := (⟨10,2,2⟩ : Point) :: s44
private theorem ok43 : angles s43 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok44⟩

private def s42 := (⟨1,2,2⟩ : Point) :: s43
private theorem ok42 : angles s42 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok43⟩

private def s41 := (⟨2,1,2⟩ : Point) :: s42
private theorem ok41 : angles s41 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok42⟩

private def s40 := (⟨8,0,2⟩ : Point) :: s41
private theorem ok40 : angles s40 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok41⟩

private def s39 := (⟨6,0,2⟩ : Point) :: s40
private theorem ok39 : angles s39 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok40⟩

private def s38 := (⟨8,11,1⟩ : Point) :: s39
private theorem ok38 : angles s38 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok39⟩

private def s37 := (⟨3,10,1⟩ : Point) :: s38
private theorem ok37 : angles s37 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok38⟩

private def s36 := (⟨0,10,1⟩ : Point) :: s37
private theorem ok36 : angles s36 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok37⟩

private def s35 := (⟨5,9,1⟩ : Point) :: s36
private theorem ok35 : angles s35 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok36⟩

private def s34 := (⟨2,9,1⟩ : Point) :: s35
private theorem ok34 : angles s34 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok35⟩

private def s33 := (⟨11,8,1⟩ : Point) :: s34
private theorem ok33 : angles s33 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok34⟩

private def s32 := (⟨8,8,1⟩ : Point) :: s33
private theorem ok32 : angles s32 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok33⟩

private def s31 := (⟨1,7,1⟩ : Point) :: s32
private theorem ok31 : angles s31 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok32⟩

private def s30 := (⟨0,6,1⟩ : Point) :: s31
private theorem ok30 : angles s30 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok31⟩

private def s29 := (⟨9,5,1⟩ : Point) :: s30
private theorem ok29 : angles s29 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok30⟩

private def s28 := (⟨3,4,1⟩ : Point) :: s29
private theorem ok28 : angles s28 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok29⟩

private def s27 := (⟨1,4,1⟩ : Point) :: s28
private theorem ok27 : angles s27 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok28⟩

private def s26 := (⟨10,3,1⟩ : Point) :: s27
private theorem ok26 : angles s26 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok27⟩

private def s25 := (⟨4,3,1⟩ : Point) :: s26
private theorem ok25 : angles s25 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok26⟩

private def s24 := (⟨9,2,1⟩ : Point) :: s25
private theorem ok24 : angles s24 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok25⟩

private def s23 := (⟨7,1,1⟩ : Point) :: s24
private theorem ok23 : angles s23 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok24⟩

private def s22 := (⟨4,1,1⟩ : Point) :: s23
private theorem ok22 : angles s22 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok23⟩

private def s21 := (⟨10,0,1⟩ : Point) :: s22
private theorem ok21 : angles s21 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok22⟩

private def s20 := (⟨6,0,1⟩ : Point) :: s21
private theorem ok20 : angles s20 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok21⟩

private def s19 := (⟨11,11,0⟩ : Point) :: s20
private theorem ok19 : angles s19 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok20⟩

private def s18 := (⟨4,11,0⟩ : Point) :: s19
private theorem ok18 : angles s18 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok19⟩

private def s17 := (⟨8,10,0⟩ : Point) :: s18
private theorem ok17 : angles s17 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok18⟩

private def s16 := (⟨7,9,0⟩ : Point) :: s17
private theorem ok16 : angles s16 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok17⟩

private def s15 := (⟨10,8,0⟩ : Point) :: s16
private theorem ok15 : angles s15 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok16⟩

private def s14 := (⟨4,8,0⟩ : Point) :: s15
private theorem ok14 : angles s14 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok15⟩

private def s13 := (⟨9,7,0⟩ : Point) :: s14
private theorem ok13 : angles s13 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok14⟩

private def s12 := (⟨6,7,0⟩ : Point) :: s13
private theorem ok12 : angles s12 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok13⟩

private def s11 := (⟨7,6,0⟩ : Point) :: s12
private theorem ok11 : angles s11 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok12⟩

private def s10 := (⟨3,6,0⟩ : Point) :: s11
private theorem ok10 : angles s10 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok11⟩

private def s9 := (⟨2,5,0⟩ : Point) :: s10
private theorem ok9 : angles s9 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok10⟩

private def s8 := (⟨1,5,0⟩ : Point) :: s9
private theorem ok8 : angles s8 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok9⟩

private def s7 := (⟨11,4,0⟩ : Point) :: s8
private theorem ok7 : angles s7 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok8⟩

private def s6 := (⟨8,4,0⟩ : Point) :: s7
private theorem ok6 : angles s6 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok7⟩

private def s5 := (⟨6,3,0⟩ : Point) :: s6
private theorem ok5 : angles s5 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok6⟩

private def s4 := (⟨2,3,0⟩ : Point) :: s5
private theorem ok4 : angles s4 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok5⟩

private def s3 := (⟨5,2,0⟩ : Point) :: s4
private theorem ok3 : angles s3 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok4⟩

private def s2 := (⟨3,2,0⟩ : Point) :: s3
private theorem ok2 : angles s2 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok3⟩

private def s1 := (⟨5,1,0⟩ : Point) :: s2
private theorem ok1 : angles s1 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok2⟩

private def s0 := (⟨1,1,0⟩ : Point) :: s1
private theorem ok0 : angles s0 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok1⟩

/-- The witness enumerated by increasing x + 12*y + 144*z. -/
def cube12Witness : List Point := s0

theorem cube12_witness_valid :
    cube12Witness.length = 194 ∧ cube12Witness.Nodup ∧
    (∀ p ∈ cube12Witness, inCube 12 p = true) ∧
    (∀ a b c, [a,b,c].Sublist cube12Witness → collinear a b c = false) := by
  refine ⟨rfl, angles_nodup ok0, List.all_eq_true.mp ?_, fun _ _ _ s => angles_spec ok0 s⟩
  decide +kernel

theorem cube12_has_194 : HasConfiguration 12 194 := ⟨cube12Witness, cube12_witness_valid⟩

#print axioms cube12_has_194

end Grid
