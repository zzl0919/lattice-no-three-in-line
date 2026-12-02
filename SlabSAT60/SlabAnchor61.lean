import SlabSymmetry61

namespace Grid.SlabUpper
open Std.Sat

abbrev ProfileModel (ps : List Point) (h : Profile) : Prop :=
  ps.Nodup ∧ (∀ p ∈ ps, inBox 8 8 4 p = true) ∧ Clear ps ∧ profile ps = h

def CoversAnchors (h : Profile) (z : Nat) (catalog : List Nat) : Prop :=
  ∀ ps, ProfileModel ps h → ∃ m ∈ catalog, MatchesAnchor ps z m

def ExcludesAnchor (h : Profile) (z m : Nat) : Prop :=
  ∀ ps, ProfileModel ps h → MatchesAnchor ps z m → False

private theorem base_sat (h : Profile) (rules : List Rule61)
    (valid : rules.all (Rule61.valid h) = true) (ps : List Point) (model : ProfileModel ps h) :
    CNF.eval (assignment61 ps) (rules.map (Rule61.clause h)) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  exact rule61_sound ps model.1 model.2.1 model.2.2.1 h model.2.2.2 r (List.all_eq_true.mp valid r hr)

theorem covers_anchors_of_unsat (h : Profile) (z : Nat) (hz : z<4)
    (catalog : List Nat) (rules : List Rule61) (valid : rules.all (Rule61.valid h) = true)
    (unsat : CNF.Unsat ((rules.map (Rule61.clause h)) ++ catalog.map (blockAnchor z))) :
    CoversAnchors h z catalog := by
  intro ps model
  apply Classical.byContradiction
  intro absent
  have bs := base_sat h rules valid ps model
  have extra : CNF.eval (assignment61 ps) (catalog.map (blockAnchor z)) = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp hc
    exact block_of_nonmatch ps z m hz (fun hm => absent ⟨m,mem,hm⟩)
  have fail := unsat (assignment61 ps)
  simp only [CNF.eval,List.all_append,bs,extra] at fail
  change List.all _ _ = true at bs extra
  simp_all

theorem excludes_anchor_of_unsat (h : Profile) (z : Nat) (hz : z<4) (mask : Nat)
    (rules : List Rule61) (valid : rules.all (Rule61.valid h) = true)
    (unsat : CNF.Unsat ((rules.map (Rule61.clause h)) ++ fixedAnchor z mask)) :
    ExcludesAnchor h z mask := by
  intro ps model anchorEq
  have bs := base_sat h rules valid ps model
  have fixed := fixed_of_match ps z mask hz anchorEq
  have fail := unsat (assignment61 ps)
  change List.all _ _ = true at bs fixed
  simp [CNF.eval,List.all_append,bs,fixed] at fail

theorem excluded_by_orbit_anchors (h : Profile) (z : Nat) (catalog reps : List Nat)
    (cover : CoversAnchors h z catalog) (orbits : orbitCover catalog reps = true)
    (exclusions : ∀ m ∈ reps, ExcludesAnchor h z m)
    (ps : List Point) (nd : ps.Nodup) (box : ∀ p ∈ ps, inBox 8 8 4 p = true)
    (clear : Clear ps) : profile ps ≠ h := by
  intro hprof
  obtain ⟨m,mem,hm⟩ := cover ps ⟨nd,box,clear,hprof⟩
  obtain ⟨rep,hr,gsOK⟩ := List.any_eq_true.mp (List.all_eq_true.mp orbits m mem)
  obtain ⟨gs,_,img⟩ := List.any_eq_true.mp gsOK
  exact exclusions rep hr (transform gs ps) ⟨transform_nd gs ps nd,transform_box gs ps box,
    transform_clear gs ps clear,(transform_profile gs ps).trans hprof⟩ (image_matches gs m rep img ps z hm)

#print axioms covers_anchors_of_unsat
#print axioms excludes_anchor_of_unsat
#print axioms excluded_by_orbit_anchors

end Grid.SlabUpper
