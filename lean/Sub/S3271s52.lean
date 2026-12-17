import Audit.A3271
import Audit.A3271s52

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3271s52

private theorem active_agrees {n m : ℕ} (X : Audit.A3271.LX n m) (y μ : Audit.A3271.LV n)
    (J : Finset (Fin m)) (s z : Audit.A3271.LV m) (c a : ℝ) :
    Audit.A3271.lrCurrent X y μ J s z c a ↔ Audit.A3271s52.active X y μ J s z c a := by
  constructor
  · intro h
    exact ⟨h.cpos,h.nonempty,h.pos,h.inside,h.outside,h.signs,h.off,h.gram,h.scale⟩
  · rintro ⟨hc,hJ,ha,hinside,houtside,hs,hz,hgram,hscale⟩
    exact ⟨⟨hJ,hs,hz,hgram,ha,hscale⟩,hc,hinside,houtside⟩

private theorem choice_agrees {n m : ℕ} (X : Audit.A3271.LX n m) (y μ u : Audit.A3271.LV n)
    (J : Finset (Fin m)) (c a γ : ℝ) :
    Audit.A3271.lrAdvance X y μ u J c a γ ↔ Audit.A3271s52.chosenStep X y μ u J c a γ :=
  or_comm

private theorem reached_agrees {n m : ℕ} (X : Audit.A3271.LX n m) (y : Audit.A3271.LV n)
    (k : ℕ) (μ : Audit.A3271.LV n) :
    Audit.A3271.lrAt X y k μ ↔ Audit.A3271s52.Reached X y k μ := by
  constructor
  · intro h
    induction h with
    | start => exact .zero
    | step _ now next ih =>
      exact .advance ih ((active_agrees _ _ _ _ _ _ _ _).mp now)
        ((choice_agrees _ _ _ _ _ _ _ _).mp next)
  · intro h
    induction h with
    | zero => exact .start
    | advance _ now next ih =>
      exact .step ih ((active_agrees _ _ _ _ _ _ _ _).mpr now)
        ((choice_agrees _ _ _ _ _ _ _ _).mpr next)

private theorem least_squares_agrees {n m : ℕ} (X : Audit.A3271.LX n m) (y : Audit.A3271.LV n)
    (J : Finset (Fin m)) (b : Audit.A3271.LV m) :
    Audit.A3271.lrOLS X y J b ↔ Audit.A3271s52.ordinaryLeastSquares X y J b :=
  and_comm

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3271.claim_52 ↔ Audit.A3271s52.claim_1 := by
  unfold Audit.A3271.claim_52 Audit.A3271s52.claim_1
  dsimp only
  constructor
  · intro first n m X y hX hy hy₀ k μ J s z c a γ hk hreach hactive hchoice β hβ
    have h := first n m k X y μ J s z β c a γ hX hy hy₀ hk
      ((reached_agrees _ _ _ _).mpr hreach) ((active_agrees _ _ _ _ _ _ _ _).mpr hactive)
      ((choice_agrees _ _ _ _ _ _ _ _).mpr hchoice) ((least_squares_agrees _ _ _ _).mpr hβ)
    exact ⟨h.2,sub_nonneg.mpr h.1⟩
  · intro second n m k X y μ J s z β c a γ hX hy hy₀ hk hreach hactive hchoice hβ
    have h := second n m X y hX hy hy₀ k μ J s z c a γ hk
      ((reached_agrees _ _ _ _).mp hreach) ((active_agrees _ _ _ _ _ _ _ _).mp hactive)
      ((choice_agrees _ _ _ _ _ _ _ _).mp hchoice) β ((least_squares_agrees _ _ _ _).mp hβ)
    exact ⟨sub_nonneg.mp h.2,h.1⟩

end Sub.S3271s52
