import ExtGeometry

namespace Ext18

/-- Each pair of blockers and the indicated site form a collinear triple.
The soundness theorem requires that every listed triple pass the geometric test. -/
structure Entry where
  site : Nat
  blocks : List (Nat × Nat)

private def insertBit (m p : Nat) := m ||| 2^p

private def blocked (e : Entry) (m : Nat) : Bool :=
  e.blocks.any fun ab => m.testBit ab.1 && m.testBit ab.2

/-- Check that at most k more sites can be selected. At a site, the first branch
skips it. The second either finds a forbidden triple or selects it and consumes
one unit of the budget. Bit m[i] records that site i has already been selected. -/
def bound : List Entry → Nat → Nat → Bool
  | [], _, _ => true
  | e :: es, m, k =>
    if es.length+1 ≤ k then true else
    bound es m k && (blocked e m || match k with
      | 0 => false
      | k+1 => bound es (insertBit m e.site) k)

def certified (es : List Entry) : Bool :=
  es.all fun e => e.blocks.all fun ab => forbidden ab.1 ab.2 e.site

private def Agrees (s : Nat → Bool) (m : Nat) : Prop :=
  ∀ i, m.testBit i = true → s i = true

private theorem agrees_insert {s : Nat → Bool} {m p : Nat}
    (hm : Agrees s m) (hp : s p = true) : Agrees s (insertBit m p) := by
  intro i hi
  simp only [insertBit, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hi
  rcases hi with hi | rfl
  · exact hm _ hi
  · exact hp

private theorem branch_bound {s : Nat → Bool} (hv : Valid s) (es : List Entry) (m k : Nat)
    (hc : certified es = true) (hm : Agrees s m) (h : bound es m k = true) :
    es.countP (fun e => s e.site) ≤ k := by
  induction es generalizing m k with
  | nil => simp
  | cons e es ih =>
    simp only [certified, List.all_cons, Bool.and_eq_true] at hc
    have tailCert : certified es = true := hc.2
    by_cases short : es.length+1 ≤ k
    · exact Nat.le_trans List.countP_le_length (by simpa using short)
    · simp only [bound, if_neg short, Bool.and_eq_true] at h
      cases hp : s e.site with
      | false =>
        simpa [List.countP_cons, hp] using ih m k tailCert hm h.1
      | true =>
        have clear : blocked e m = false := by
          cases hb : blocked e m with
          | false => rfl
          | true =>
            obtain ⟨⟨a,b⟩, hab, hit⟩ := List.any_eq_true.mp hb
            obtain ⟨ha,hb'⟩ := Bool.and_eq_true_iff.mp hit
            have bad := List.all_eq_true.mp hc.1 _ hab
            exact False.elim (forbidden_not_all hv bad ⟨hm a ha, hm b hb', hp⟩)
        have take := h.2
        rw [clear, Bool.false_or] at take
        cases k with
        | zero => contradiction
        | succ k =>
          have lt := ih (insertBit m e.site) k tailCert (agrees_insert hm hp) take
          simpa [List.countP_cons, hp] using Nat.succ_le_succ lt

def makeEntry (inside sites : List Nat) (p : Nat) : Entry :=
  ⟨p, (inside ++ sites).flatMap fun a =>
    (sites.filter fun b => a < b && forbidden a b p).map fun b => (a,b)⟩

def insideMask : List Nat → Nat
  | [] => 0
  | a::as => insertBit (insideMask as) a

private theorem inside_agrees {s : Nat → Bool} {inside : List Nat}
    (hi : ∀ p ∈ inside, s p = true) : Agrees s (insideMask inside) := by
  induction inside with
  | nil => simp [Agrees, insideMask]
  | cons a as ih =>
    apply agrees_insert (ih (fun p hp => hi p (List.mem_cons_of_mem _ hp)))
    exact hi a (by simp)

def slabCheck (inside : List Nat) (k : Nat) : Bool :=
  let sites := free inside
  let rows := sites.map (makeEntry inside sites)
  certified rows && bound rows (insideMask inside) k

theorem slabCheck_sound {inside : List Nat} {k : Nat} {s : Nat → Bool}
    (hv : Valid s) (hi : ∀ p ∈ inside, s p = true) (h : slabCheck inside k = true) :
    outside.countP s ≤ k := by
  obtain ⟨hc,hb⟩ := Bool.and_eq_true_iff.mp h
  have hh := branch_bound hv _ _ _ hc (inside_agrees hi) hb
  rw [exterior_count hv hi]
  simpa [List.countP_map, Function.comp_def, makeEntry] using hh

#print axioms slabCheck_sound

end Ext18
