import Mathlib
import Audit.A1680
import Audit.A1680s1

set_option autoImplicit false

namespace Sub.S1680s1

theorem solution : Audit.A1680.claim_1 ↔ Audit.A1680s1.claim_1 := by
  have hchoose : ∀ n k : Nat, Audit.A1680.schubertChoose n k = Nat.choose n k := by
    intro n
    induction n with
    | zero =>
        intro k
        cases k with
        | zero => simp [Audit.A1680.schubertChoose, Nat.choose]
        | succ k => simp [Audit.A1680.schubertChoose, Nat.choose]
    | succ n ih =>
        intro k
        cases k with
        | zero => simp [Audit.A1680.schubertChoose, Nat.choose]
        | succ k =>
            have e1 : Audit.A1680.schubertChoose (n + 1) (k + 1) =
                Audit.A1680.schubertChoose n k + Audit.A1680.schubertChoose n (k + 1) := by
              simp [Audit.A1680.schubertChoose]
            rw [e1, ih k, ih (k + 1)]
            exact (Nat.choose_succ_succ n k).symm
  have hcoeff : ∀ n k : Int, Audit.A1680.schubertCoeff n k = Audit.A1680s1.gchoose n k := by
    intro n k
    by_cases h : k < 0 ∨ n < k
    · rcases h with h | h <;> simp [Audit.A1680.schubertCoeff, Audit.A1680s1.gchoose, h]
    · have h1 : ¬ k < 0 := fun hk => h (Or.inl hk)
      have h2 : ¬ n < k := fun hk => h (Or.inr hk)
      simp [Audit.A1680.schubertCoeff, Audit.A1680s1.gchoose, h1, h2, hchoose]
  have hlist : ∀ (m : Nat) (f : Nat → Int),
      ((List.range m).map f).sum = Finset.sum (Finset.range m) f := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ]
        simp [ih, Finset.sum_range_succ]
  have hcast : ∀ x : Nat, Int.ofNat x = (x : Int) := fun x => rfl
  have hcast_add : ∀ x y : Nat, Int.ofNat (x + y) = (x : Int) + (y : Int) := by
    intro x y
    rw [hcast (x + y)]
    exact Nat.cast_add x y
  have hF : ∀ a b t c, Audit.A1680.schubertF a b t c = Audit.A1680s1.F a b c t := by
    intro a b t c
    simp only [Audit.A1680.schubertF, Audit.A1680s1.F, hcoeff]
    rw [hlist]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [hcast_add, hcast, Nat.cast_add]
  unfold Audit.A1680.claim_1 Audit.A1680s1.claim_1
  constructor
  · intro h a b t
    have hh := h a b t
    simp only [hF] at hh
    rw [hlist] at hh
    exact hh
  · intro h a b t
    have hh := h a b t
    simp only [← hF] at hh
    rw [← hlist] at hh
    exact hh

end Sub.S1680s1
