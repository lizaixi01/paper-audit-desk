import Mathlib
import Audit.A4028
import Audit.A4028s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6025

private lemma fR_eq_gammaRatio_local {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ t : ℝ) :
    Audit.A4028.fR L ρ t =
      ((∏ i : Fin m, Real.Gamma (1 + (∑ j : Fin n, L i j) * t)) *
        (∏ j : Fin n, Real.Gamma (1 + (∑ i : Fin m, L i j) * t))) /
      (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + L i j * t)) ^ ρ := by
  rfl

theorem solution : Audit.A4028.claim_15 ↔ Audit.A4028s15.claim_1 := by
  constructor
  · intro h m n hm hn lam hlam
    haveI : NeZero m := ⟨hm.ne'⟩
    haveI : NeZero n := ⟨hn.ne'⟩
    exact h m n lam hlam
  · intro h m n _ _ L hL
    exact h m n (NeZero.pos m) (NeZero.pos n) L hL

end Sub.S6025
