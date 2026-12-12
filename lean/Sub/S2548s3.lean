import Mathlib
import Audit.A2548
import Audit.A2548s3

set_option autoImplicit false

namespace Sub.S2548s3

theorem solution : Audit.A2548.claim_3 ↔ Audit.A2548s3.claim_1 := by
  have hphi : ∀ p : ℕ, Audit.A2548.phi3 p = Audit.A2548s3.phi3Poly p := by
    intro p
    unfold Audit.A2548.phi3 Audit.A2548s3.phi3Poly
    apply Finset.sum_congr rfl
    intro l _
    rw [Polynomial.X_pow_eq_monomial]
  have hgen : ∀ (p : ℕ) (s : ℕ → ZMod 2), Audit.A2548.seqPoly (2 * p ^ 2) s = Audit.A2548s3.genPoly p s := by
    intro p s
    unfold Audit.A2548.seqPoly Audit.A2548s3.genPoly
    apply Finset.sum_congr rfl
    intro n _
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  have hwt : ∀ (p : ℕ) (s : ℕ → ZMod 2) (i : ℕ), Audit.A2548.wtU p s i = Audit.A2548s3.wtU p s i := by
    intro p s i
    rfl
  unfold Audit.A2548.claim_3 Audit.A2548s3.claim_1
  constructor
  · intro h p hp h3 s
    have hs := h p hp h3 s
    rw [hphi p, hgen p s] at hs
    constructor
    · intro hdvd i hi
      have hA := hs.mp hdvd i hi.2
      rw [← hwt p s i]
      rcases hA with h0 | hpu
      · rw [h0]
        simp
      · rw [hpu]
        simp
    · intro hS
      apply hs.mpr
      intro i hi
      have hmem := hS i ⟨Nat.zero_le i, hi⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rw [← hwt p s i] at hmem
      exact hmem
  · intro h p hp h3 s
    have hs := h p hp h3 s
    rw [← hphi p, ← hgen p s] at hs
    constructor
    · intro hdvd i hi
      have hmem := hs.mp hdvd i ⟨Nat.zero_le i, hi⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rw [← hwt p s i] at hmem
      exact hmem
    · intro hA
      apply hs.mpr
      intro i hi
      have hdis := hA i hi.2
      rw [hwt p s i] at hdis
      rcases hdis with h0 | hpu
      · rw [h0]
        simp
      · rw [hpu]
        simp

end Sub.S2548s3
