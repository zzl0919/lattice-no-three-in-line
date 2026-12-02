import SlabGeometry61
import Deficit

namespace Grid.SlabUpper
open Std.Sat

/-- Zero-based variable number for one of a layer's 16 row-deficit flags. -/
def flag61 (z : Nat) (s : Bool) (f : Nat) : Nat :=
  256 + 32*z + (if s then 16 else 0) + f

def assignment61 (ps : List Point) (i : Nat) : Bool :=
  if i < 256 then assignment ps i
  else
    let n := i-256
    rowMarker (fun r => (row ps (decide (n%32 ≥ 16)) (n/32) r).length) (n%16)

theorem assigned_flag (ps : List Point) (z : Nat) (s : Bool) (f : Nat) (hf : f < 16) :
    assignment61 ps (flag61 z s f) = rowMarker (fun r => (row ps s z r).length) f := by
  cases s <;> simp only [assignment61,flag61,Bool.false_eq_true,if_false,if_true] <;>
    split <;> (try omega)
  · have e₁ : (256+32*z+0+f-256)%16 = f := by omega
    have e₂ : (256+32*z+0+f-256)/32 = z := by omega
    have e₃ : ¬ (256+32*z+0+f-256)%32 ≥ 16 := by omega
    simp only [e₁,e₂,e₃,decide_false,decide_true]
  · have e₁ : (256+32*z+16+f-256)%16 = f := by omega
    have e₂ : (256+32*z+16+f-256)/32 = z := by omega
    have e₃ : (256+32*z+16+f-256)%32 ≥ 16 := by omega
    simp only [e₁,e₂,e₃,decide_false,decide_true]

inductive Rule61
  | neg (a b c : Nat)
  | row2 (s : Bool) (z r skipped : Nat)
  | row1 (s : Bool) (z r : Nat)
  | deficit (s : Bool) (z : Nat) (flags : List Nat)

def Rule61.valid (h : Profile) : Rule61 → Bool
  | .neg a b c => decide (a<256 ∧ b<256 ∧ c<256 ∧ decode a ≠ decode b ∧
      decode b ≠ decode c ∧ decode a ≠ decode c) && collinear (decode a) (decode b) (decode c)
  | .row2 _ z r _ | .row1 _ z r => decide (z<4 ∧ r<8)
  | .deficit _ z fs => decide (z<4 ∧ fs.Nodup ∧ (∀ i ∈ fs, i<16) ∧ 16-profileSize h z < fs.length)

private def flagsTail (h : Profile) (s : Bool) (z f : Nat) : CNF.Clause Nat :=
  if profileSize h z = 16 then [] else [(flag61 z s f,true)]

def Rule61.clause (h : Profile) : Rule61 → CNF.Clause Nat
  | .neg a b c => [(a,false),(b,false),(c,false)]
  | .row2 s z r skipped =>
    (((List.range 8).filter (· != skipped)).map (fun j => (cell s z r j,true))) ++
      flagsTail h s z (2*r)
  | .row1 s z r =>
    ((List.range 8).map (fun j => (cell s z r j,true))) ++ flagsTail h s z (2*r+1)
  | .deficit s z fs => fs.map (fun f => (flag61 z s f,false))

private theorem occupied_cell (ps : List Point) (s : Bool) {z r j : Nat}
    (hz : z<4) (hr : r<8) (hj : j<8) (p : Point) (hp : p ∈ row ps s z r)
    (he : p = xyPoint s z r j) : assignment61 ps (cell s z r j) = true := by
  simp [assignment61,cell_lt_256 s hz hr hj,assignment,decoded_cell s hr hj,
    ← he,(row_sub ps s z r).subset hp]

private theorem sat_tail {ps : List Point} {h : Profile} {z f : Nat} {s : Bool}
    (small : profileSize h z ≠ 16) (hf : f<16)
    (flag : rowMarker (fun r => (row ps s z r).length) f = true) :
    ∃ lit ∈ flagsTail h s z f, (assignment61 ps lit.1 == lit.2) = true := by
  refine ⟨(flag61 z s f,true),by simp [flagsTail,small],?_⟩
  simpa [assigned_flag ps z s f hf] using flag

theorem rule61_sound (ps : List Point) (nd : ps.Nodup)
    (box : ∀ p ∈ ps, inBox 8 8 4 p = true) (clear : Clear ps)
    (h : Profile) (profile_eq : profile ps = h)
    (rule : Rule61) (valid : Rule61.valid h rule = true) :
    (Rule61.clause h rule).eval (assignment61 ps) = true := by
  cases rule with
  | neg a b c =>
    simp only [Rule61.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨ha,hb,hc,ab,bc,ac⟩,col⟩ := valid
    by_cases x : decode a ∈ ps
    · by_cases y : decode b ∈ ps
      · by_cases z : decode c ∈ ps
        · have t := clear_members ab bc ac ps clear x y z
          simp [col] at t
        · simp [Rule61.clause,CNF.Clause.eval,assignment61,assignment,hc,z]
      · simp [Rule61.clause,CNF.Clause.eval,assignment61,assignment,hb,y]
    · simp [Rule61.clause,CNF.Clause.eval,assignment61,assignment,ha,x]
  | row2 s z r skipped =>
    obtain ⟨hz,hr⟩ := decide_eq_true_eq.mp valid
    apply List.any_eq_true.mpr
    by_cases ge : 2 ≤ (row ps s z r).length
    · obtain ⟨p,hp,ne⟩ := exists_row_except ps nd s z r skipped ge
      obtain ⟨j,hj,he⟩ := identify_in_row ps box s z r p hp
      have hne : j ≠ skipped := fun t => ne (t ▸ he)
      exact ⟨(cell s z r j,true), List.mem_append_left _ (List.mem_map.mpr
        ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,by simpa using hne⟩,rfl⟩),
        by simpa using occupied_cell ps s hz hr hj p hp he⟩
    · have nf : profileSize h z ≠ 16 := by
        intro e
        have := full_layer_row ps box clear s z r hr ((profileSize_count ps h profile_eq z hz).symm.trans e)
        omega
      obtain ⟨lit,mem,good⟩ := sat_tail (ps:=ps) (s:=s) nf (f:=2*r) (by omega)
        (by simp [rowMarker,show (2*r)%2 = 0 by omega,show (2*r)/2=r by omega]; omega)
      exact ⟨lit,List.mem_append_right _ mem,good⟩
  | row1 s z r =>
    obtain ⟨hz,hr⟩ := decide_eq_true_eq.mp valid
    apply List.any_eq_true.mpr
    by_cases ge : 1 ≤ (row ps s z r).length
    · obtain ⟨p,hp⟩ : ∃ p ∈ row ps s z r, True := by
        cases l : row ps s z r with
        | nil => simp [l] at ge
        | cons p ps => exact ⟨p,by simp,trivial⟩
      obtain ⟨j,hj,he⟩ := identify_in_row ps box s z r p hp.1
      exact ⟨(cell s z r j,true), List.mem_append_left _ (List.mem_map.mpr
        ⟨j,List.mem_range.mpr hj,rfl⟩),by simpa using occupied_cell ps s hz hr hj p hp.1 he⟩
    · have nf : profileSize h z ≠ 16 := by
        intro e
        have := full_layer_row ps box clear s z r hr ((profileSize_count ps h profile_eq z hz).symm.trans e)
        omega
      obtain ⟨lit,mem,good⟩ := sat_tail (ps:=ps) (s:=s) nf (f:=2*r+1) (by omega)
        (by simp only [rowMarker,show (2*r+1)%2 ≠ 0 by omega,if_false,show (2*r+1)/2=r by omega,decide_eq_true_eq]; omega)
      exact ⟨lit,List.mem_append_right _ mem,good⟩
  | deficit s z fs =>
    obtain ⟨hz,nd',small,large⟩ := decide_eq_true_eq.mp valid
    have eqn := profileSize_count ps h profile_eq z hz
    obtain ⟨f,mem,off⟩ := rowMarker_clause (fun r => (row ps s z r).length) (profileSize h z)
      (fun r _ => row_length_cap ps clear s z r) ((row_sum ps box s z).trans eqn.symm)
      fs nd' small large
    apply List.any_eq_true.mpr
    exact ⟨(flag61 z s f,false),List.mem_map.mpr ⟨f,mem,rfl⟩,
      by simp [assigned_flag ps z s f (small f mem),off]⟩

/-- Any independently checked UNSAT family of these valid clauses discharges
the corresponding geometric profile. Different profiles may use different families. -/
theorem excluded_by_unsat (h : Profile) (rules : List Rule61)
    (valid : rules.all (Rule61.valid h) = true) (unsat : CNF.Unsat (rules.map (Rule61.clause h)))
    (ps : List Point) (nd : ps.Nodup) (box : ∀ p ∈ ps, inBox 8 8 4 p = true)
    (clear : Clear ps) : profile ps ≠ h := by
  intro hp
  have sat : CNF.eval (assignment61 ps) (rules.map (Rule61.clause h)) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    exact rule61_sound ps nd box clear h hp r (List.all_eq_true.mp valid r hr)
  have fail := unsat (assignment61 ps)
  simp [sat] at fail

theorem all_profiles_excluded (ruleSets : Profile → List Rule61)
    (valid : ∀ h ∈ cases61, (ruleSets h).all (Rule61.valid h) = true)
    (unsat : ∀ h ∈ cases61, CNF.Unsat ((ruleSets h).map (Rule61.clause h))) : CasesExcluded := by
  intro ps nd box clear mem
  exact excluded_by_unsat (profile ps) _ (valid _ mem) (unsat _ mem) ps nd box clear rfl

#print axioms rule61_sound
#print axioms all_profiles_excluded

end Grid.SlabUpper
