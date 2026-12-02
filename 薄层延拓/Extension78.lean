import Slab60

/- An 8³ configuration with 60 points in z < 4 and 18 in z ≥ 4. -/
namespace Grid.SlabExtension

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def s78 : List Point := []
private theorem ok78 : angles s78 = true := rfl

private def s77 := (⟨0,7,7⟩ : Point) :: s78
private theorem ok77 : angles s77 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok78⟩

private def s76 := (⟨4,6,7⟩ : Point) :: s77
private theorem ok76 : angles s76 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok77⟩

private def s75 := (⟨3,6,7⟩ : Point) :: s76
private theorem ok75 : angles s75 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok76⟩

private def s74 := (⟨7,5,7⟩ : Point) :: s75
private theorem ok74 : angles s74 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok75⟩

private def s73 := (⟨5,5,7⟩ : Point) :: s74
private theorem ok73 : angles s73 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok74⟩

private def s72 := (⟨1,4,7⟩ : Point) :: s73
private theorem ok72 : angles s72 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok73⟩

private def s71 := (⟨5,3,7⟩ : Point) :: s72
private theorem ok71 : angles s71 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok72⟩

private def s70 := (⟨1,3,7⟩ : Point) :: s71
private theorem ok70 : angles s70 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok71⟩

private def s69 := (⟨7,2,7⟩ : Point) :: s70
private theorem ok69 : angles s69 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok70⟩

private def s68 := (⟨3,2,7⟩ : Point) :: s69
private theorem ok68 : angles s68 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok69⟩

private def s67 := (⟨6,1,7⟩ : Point) :: s68
private theorem ok67 : angles s67 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok68⟩

private def s66 := (⟨1,6,6⟩ : Point) :: s67
private theorem ok66 : angles s66 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok67⟩

private def s65 := (⟨2,3,6⟩ : Point) :: s66
private theorem ok65 : angles s65 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok66⟩

private def s64 := (⟨4,1,6⟩ : Point) :: s65
private theorem ok64 : angles s64 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok65⟩

private def s63 := (⟨6,5,5⟩ : Point) :: s64
private theorem ok63 : angles s63 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok64⟩

private def s62 := (⟨4,2,4⟩ : Point) :: s63
private theorem ok62 : angles s62 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok63⟩

private def s61 := (⟨0,2,4⟩ : Point) :: s62
private theorem ok61 : angles s61 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok62⟩

private def s60 := (⟨3,1,4⟩ : Point) :: s61
private theorem ok60 : angles s60 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok61⟩

private def s59 := (⟨5,7,3⟩ : Point) :: s60
private theorem ok59 : angles s59 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok60⟩

private def s58 := (⟨4,7,3⟩ : Point) :: s59
private theorem ok58 : angles s58 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok59⟩

private def s57 := (⟨7,6,3⟩ : Point) :: s58
private theorem ok57 : angles s57 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok58⟩

private def s56 := (⟨2,6,3⟩ : Point) :: s57
private theorem ok56 : angles s56 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok57⟩

private def s55 := (⟨3,5,3⟩ : Point) :: s56
private theorem ok55 : angles s55 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok56⟩

private def s54 := (⟨2,5,3⟩ : Point) :: s55
private theorem ok54 : angles s54 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok55⟩

private def s53 := (⟨6,4,3⟩ : Point) :: s54
private theorem ok53 : angles s53 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok54⟩

private def s52 := (⟨0,4,3⟩ : Point) :: s53
private theorem ok52 : angles s52 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok53⟩

private def s51 := (⟨7,3,3⟩ : Point) :: s52
private theorem ok51 : angles s51 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok52⟩

private def s50 := (⟨6,3,3⟩ : Point) :: s51
private theorem ok50 : angles s50 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok51⟩

private def s49 := (⟨4,2,3⟩ : Point) :: s50
private theorem ok49 : angles s49 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok50⟩

private def s48 := (⟨1,2,3⟩ : Point) :: s49
private theorem ok48 : angles s48 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok49⟩

private def s47 := (⟨5,1,3⟩ : Point) :: s48
private theorem ok47 : angles s47 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok48⟩

private def s46 := (⟨0,1,3⟩ : Point) :: s47
private theorem ok46 : angles s46 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok47⟩

private def s45 := (⟨3,0,3⟩ : Point) :: s46
private theorem ok45 : angles s45 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok46⟩

private def s44 := (⟨1,0,3⟩ : Point) :: s45
private theorem ok44 : angles s44 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok45⟩

private def s43 := (⟨6,7,2⟩ : Point) :: s44
private theorem ok43 : angles s43 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok44⟩

private def s42 := (⟨1,7,2⟩ : Point) :: s43
private theorem ok42 : angles s42 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok43⟩

private def s41 := (⟨4,6,2⟩ : Point) :: s42
private theorem ok41 : angles s41 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok42⟩

private def s40 := (⟨2,6,2⟩ : Point) :: s41
private theorem ok40 : angles s40 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok41⟩

private def s39 := (⟨6,5,2⟩ : Point) :: s40
private theorem ok39 : angles s39 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok40⟩

private def s38 := (⟨5,4,2⟩ : Point) :: s39
private theorem ok38 : angles s38 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok39⟩

private def s37 := (⟨1,4,2⟩ : Point) :: s38
private theorem ok37 : angles s37 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok38⟩

private def s36 := (⟨7,3,2⟩ : Point) :: s37
private theorem ok36 : angles s36 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok37⟩

private def s35 := (⟨0,3,2⟩ : Point) :: s36
private theorem ok35 : angles s35 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok36⟩

private def s34 := (⟨7,2,2⟩ : Point) :: s35
private theorem ok34 : angles s34 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok35⟩

private def s33 := (⟨3,1,2⟩ : Point) :: s34
private theorem ok33 : angles s33 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok34⟩

private def s32 := (⟨0,1,2⟩ : Point) :: s33
private theorem ok32 : angles s32 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok33⟩

private def s31 := (⟨4,0,2⟩ : Point) :: s32
private theorem ok31 : angles s31 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok32⟩

private def s30 := (⟨3,0,2⟩ : Point) :: s31
private theorem ok30 : angles s30 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok31⟩

private def s29 := (⟨4,7,1⟩ : Point) :: s30
private theorem ok29 : angles s29 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok30⟩

private def s28 := (⟨3,7,1⟩ : Point) :: s29
private theorem ok28 : angles s28 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok29⟩

private def s27 := (⟨3,6,1⟩ : Point) :: s28
private theorem ok27 : angles s27 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok28⟩

private def s26 := (⟨0,6,1⟩ : Point) :: s27
private theorem ok26 : angles s26 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok27⟩

private def s25 := (⟨7,5,1⟩ : Point) :: s26
private theorem ok25 : angles s25 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok26⟩

private def s24 := (⟨7,4,1⟩ : Point) :: s25
private theorem ok24 : angles s24 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok25⟩

private def s23 := (⟨0,4,1⟩ : Point) :: s24
private theorem ok23 : angles s23 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok24⟩

private def s22 := (⟨5,3,1⟩ : Point) :: s23
private theorem ok22 : angles s22 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok23⟩

private def s21 := (⟨1,3,1⟩ : Point) :: s22
private theorem ok21 : angles s21 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok22⟩

private def s20 := (⟨6,2,1⟩ : Point) :: s21
private theorem ok20 : angles s20 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok21⟩

private def s19 := (⟨4,1,1⟩ : Point) :: s20
private theorem ok19 : angles s19 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok20⟩

private def s18 := (⟨2,1,1⟩ : Point) :: s19
private theorem ok18 : angles s18 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok19⟩

private def s17 := (⟨6,0,1⟩ : Point) :: s18
private theorem ok17 : angles s17 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok18⟩

private def s16 := (⟨1,0,1⟩ : Point) :: s17
private theorem ok16 : angles s16 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok17⟩

private def s15 := (⟨3,7,0⟩ : Point) :: s16
private theorem ok15 : angles s15 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok16⟩

private def s14 := (⟨1,7,0⟩ : Point) :: s15
private theorem ok14 : angles s14 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok15⟩

private def s13 := (⟨5,6,0⟩ : Point) :: s14
private theorem ok13 : angles s13 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok14⟩

private def s12 := (⟨0,6,0⟩ : Point) :: s13
private theorem ok12 : angles s12 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok13⟩

private def s11 := (⟨4,5,0⟩ : Point) :: s12
private theorem ok11 : angles s11 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok12⟩

private def s10 := (⟨1,5,0⟩ : Point) :: s11
private theorem ok10 : angles s10 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok11⟩

private def s9 := (⟨7,4,0⟩ : Point) :: s10
private theorem ok9 : angles s9 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok10⟩

private def s8 := (⟨6,4,0⟩ : Point) :: s9
private theorem ok8 : angles s8 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok9⟩

private def s7 := (⟨6,3,0⟩ : Point) :: s8
private theorem ok7 : angles s7 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok8⟩

private def s6 := (⟨0,3,0⟩ : Point) :: s7
private theorem ok6 : angles s6 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok7⟩

private def s5 := (⟨3,2,0⟩ : Point) :: s6
private theorem ok5 : angles s5 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok6⟩

private def s4 := (⟨2,2,0⟩ : Point) :: s5
private theorem ok4 : angles s4 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok5⟩

private def s3 := (⟨7,1,0⟩ : Point) :: s4
private theorem ok3 : angles s3 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok4⟩

private def s2 := (⟨2,1,0⟩ : Point) :: s3
private theorem ok2 : angles s2 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok3⟩

private def s1 := (⟨5,0,0⟩ : Point) :: s2
private theorem ok1 : angles s1 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok2⟩

private def s0 := (⟨4,0,0⟩ : Point) :: s1
private theorem ok0 : angles s0 = true :=
  Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ok1⟩

/-- Attainment for the conditioned cube problem, in the same geometric encoding as Slab60. -/
theorem attained_60_and_18 : ∃ ps : List Point,
    ps.length = 78 ∧ ps.Nodup ∧ (∀ p ∈ ps, inBox 8 8 8 p = true) ∧
    (∀ a b c, [a,b,c].Sublist ps → collinear a b c = false) ∧
    (ps.filter (fun p => decide (p.z < 4))).length = 60 ∧
    (ps.filter (fun p => decide (4 ≤ p.z))).length = 18 := by
  refine ⟨s0, rfl, angles_nodup ok0, List.all_eq_true.mp ?_,
    fun _ _ _ h => angles_spec ok0 h, ?_, ?_⟩
  all_goals decide +kernel

#print axioms attained_60_and_18

end Grid.SlabExtension
