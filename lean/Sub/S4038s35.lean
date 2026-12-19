import Audit.A4038
import Audit.A4038s35

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4038s35

private theorem active_agrees {n m : ℕ} (X : Audit.A4038.LX n m) (y μ : Audit.A4038.LV n)
    (J : Finset (Fin m)) (s z : Audit.A4038.LV m) (c a : ℝ) :
    Audit.A4038.lrCurrent X y μ J s z c a ↔ Audit.A4038s35.active X y μ J s z c a := by
  constructor
  · intro h
    exact ⟨h.cpos,h.nonempty,h.pos,h.inside,h.outside,h.signs,h.off,h.gram,h.scale⟩
  · rintro ⟨hc,hJ,ha,hinside,houtside,hs,hz,hgram,hscale⟩
    exact ⟨⟨hJ,hs,hz,hgram,ha,hscale⟩,hc,hinside,houtside⟩

private theorem choice_agrees {n m : ℕ} (X : Audit.A4038.LX n m) (y μ u : Audit.A4038.LV n)
    (J : Finset (Fin m)) (c a γ : ℝ) :
    Audit.A4038.lrAdvance X y μ u J c a γ ↔ Audit.A4038s35.chosenStep X y μ u J c a γ :=
  or_comm

private theorem reached_agrees {n m : ℕ} (X : Audit.A4038.LX n m) (y : Audit.A4038.LV n)
    (k : ℕ) (μ : Audit.A4038.LV n) :
    Audit.A4038.lrAt X y k μ ↔ Audit.A4038s35.Reached X y k μ := by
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

private theorem least_squares_agrees {n m : ℕ} (X : Audit.A4038.LX n m) (y : Audit.A4038.LV n)
    (J : Finset (Fin m)) (b : Audit.A4038.LV m) :
    Audit.A4038.lrOLS X y J b ↔ Audit.A4038s35.ordinaryLeastSquares X y J b :=
  and_comm

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A4038.claim_35 ↔ Audit.A4038s35.claim_1 := by
  unfold Audit.A4038.claim_35 Audit.A4038s35.claim_1
  dsimp only
  constructor
  · intro first n m X y hX hy k μ J s z c a γ hk hr ha hc β hb
    have h := first n m k X y μ J s z β c a γ hX hy hk
      ((reached_agrees _ _ _ _).mpr hr) ((active_agrees _ _ _ _ _ _ _ _).mpr ha)
      ((choice_agrees _ _ _ _ _ _ _ _).mpr hc) ((least_squares_agrees _ _ _ _).mpr hb)
    refine ⟨fun i => congrFun h.1 i,h.2.1,?_⟩
    intro hj
    obtain ⟨hγ,hν,hβ,hw⟩ := h.2.2 hj
    exact ⟨hγ,hν,(least_squares_agrees _ _ _ _).mp hβ,hw⟩
  · intro second n m k X y μ J s z β c a γ hX hy hk hr ha hc hb
    have h := second n m X y hX hy k μ J s z c a γ hk
      ((reached_agrees _ _ _ _).mp hr) ((active_agrees _ _ _ _ _ _ _ _).mp ha)
      ((choice_agrees _ _ _ _ _ _ _ _).mp hc) β ((least_squares_agrees _ _ _ _).mp hb)
    refine ⟨funext h.1,h.2.1,?_⟩
    intro hj
    obtain ⟨hγ,hν,hβ,hw⟩ := h.2.2 hj
    exact ⟨hγ,hν,(least_squares_agrees _ _ _ _).mpr hβ,hw⟩

end Sub.S4038s35
