import Mathlib
import Audit.A2504
import Audit.A2504s13

set_option autoImplicit false

namespace Sub.S2504s13

theorem solution : Audit.A2504.claim_13 ↔ Audit.A2504s13.claim_1 := by
  constructor
  · intro h
    exact (Audit.A2504.refute_claim_13 h).elim
  · intro h
    unfold Audit.A2504s13.claim_1 at h
    obtain ⟨_, _, _, _, _, hspan, _⟩ := h
    have hsumS : (∑ j : Fin 15, Audit.A2504s13.baseS.2 j) = 1 := by decide
    have hinv : ∀ y ∈ Audit.A2504s13.codeSub,
        (∑ j : Fin 15, y.2 j) = 3 * y.1 0 := by
      intro y hy
      unfold Audit.A2504s13.codeSub at hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        have hleft : (∑ j : Fin 15,
            (Audit.A2504s13.shiftVec k Audit.A2504s13.baseC).2 j) = 3 := by
          have ha : k % 15 < 15 := Nat.mod_lt _ (by norm_num)
          have hgen : ∀ a : ℕ, a < 15 →
              (∑ j : Fin 15, Audit.A2504s13.baseC.2
                ⟨(j.val + 15 - a) % 15,
                  Nat.mod_lt _ (show (0 : ℕ) < 15 by norm_num)⟩) = 3 := by
            intro a haa
            interval_cases a <;> decide
          simp only [Audit.A2504s13.shiftVec, Audit.A2504s13.shift15]
          exact hgen _ ha
        rw [hleft]
        have hfirst : (Audit.A2504s13.shiftVec k Audit.A2504s13.baseC).1 0 = 1 := rfl
        rw [hfirst]
        simp
      | zero =>
        simp
      | add x y _ _ ihx ihy =>
        simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply,
          Finset.sum_add_distrib, ihx, ihy]
        ring
      | smul a x _ ih =>
        simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
          ← Finset.mul_sum, ih]
        ring
    have hmemS3 : Audit.A2504s13.baseS ∈
        Submodule.span (ZMod 4) Audit.A2504s13.s3Set := by
      apply Submodule.subset_span
      refine ⟨0, by norm_num, ?_⟩
      apply Prod.ext
      · funext i
        fin_cases i <;> rfl
      · funext i
        fin_cases i <;> rfl
    have hmemCode : Audit.A2504s13.baseS ∈ Audit.A2504s13.codeSub := by
      rw [← hspan]
      exact hmemS3
    have hinvS := hinv _ hmemCode
    rw [hsumS] at hinvS
    have hfirstS : Audit.A2504s13.baseS.1 0 = 1 := rfl
    rw [hfirstS] at hinvS
    have h13 : (1 : ZMod 4) = 3 := by
      simpa using hinvS
    exact absurd h13 (by decide)

end Sub.S2504s13
