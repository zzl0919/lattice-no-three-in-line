import Std

/- In any decomposition into eight planes of at most fifteen points,
   a total of at least 117 forces a three-term arithmetic progression of
   fifteen-point levels. All collinearity and plane-search obligations in
   the accompanying upper-bound computation are separate. -/

set_option maxHeartbeats 8000000 in
theorem highPlanesContainProgression (a b c d e f g h : Nat)
    (ha : a <= 15) (hb : b <= 15) (hc : c <= 15) (hd : d <= 15)
    (he : e <= 15) (hf : f <= 15) (hg : g <= 15) (hh : h <= 15)
    (ht : 117 <= a+b+c+d+e+f+g+h) :
    (a = 15 ∧ b = 15 ∧ c = 15) ∨
    (a = 15 ∧ c = 15 ∧ e = 15) ∨
    (a = 15 ∧ d = 15 ∧ g = 15) ∨
    (b = 15 ∧ c = 15 ∧ d = 15) ∨
    (b = 15 ∧ d = 15 ∧ f = 15) ∨
    (b = 15 ∧ e = 15 ∧ h = 15) ∨
    (c = 15 ∧ d = 15 ∧ e = 15) ∨
    (c = 15 ∧ e = 15 ∧ g = 15) ∨
    (d = 15 ∧ e = 15 ∧ f = 15) ∨
    (d = 15 ∧ f = 15 ∧ h = 15) ∨
    (e = 15 ∧ f = 15 ∧ g = 15) ∨
    (f = 15 ∧ g = 15 ∧ h = 15) := by
  omega

#print axioms highPlanesContainProgression
