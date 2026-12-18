import Audit.A4038
import Audit.A4038s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4038s31

private theorem active_agrees {n m : ℕ} (X : Audit.A4038.LX n m) (y μ : Audit.A4038.LV n)
    (J : Finset (Fin m)) (s z : Audit.A4038.LV m) (c a : ℝ) :
    Audit.A4038.lrCurrent X y μ J s z c a ↔ Audit.A4038s31.active X y μ J s z c a := by
  constructor
  · intro h
    exact ⟨h.cpos,h.nonempty,h.pos,h.inside,h.outside,h.signs,h.off,h.gram,h.scale⟩
  · rintro ⟨hc,hJ,ha,hinside,houtside,hs,hz,hgram,hscale⟩
    exact ⟨⟨hJ,hs,hz,hgram,ha,hscale⟩,hc,hinside,houtside⟩

private theorem choice_agrees {n m : ℕ} (X : Audit.A4038.LX n m) (y μ u : Audit.A4038.LV n)
    (J : Finset (Fin m)) (c a γ : ℝ) :
    Audit.A4038.lrAdvance X y μ u J c a γ ↔ Audit.A4038s31.chosenStep X y μ u J c a γ :=
  or_comm

private theorem reached_agrees {n m : ℕ} (X : Audit.A4038.LX n m) (y : Audit.A4038.LV n)
    (k : ℕ) (μ : Audit.A4038.LV n) :
    Audit.A4038.lrAt X y k μ ↔ Audit.A4038s31.Reached X y k μ := by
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

private theorem joining_agrees {n m : ℕ} (X : Audit.A4038.LX n m) (y μ u : Audit.A4038.LV n)
    (J : Finset (Fin m)) (γ : ℝ) :
    IsLeast {t : ℝ | 0 < t ∧ ∃ j, j ∉ J ∧ ∃ M,
      Audit.A4038.lrMax (Audit.A4038.lrC X y (Audit.A4038.lrPlus μ t u)) M ∧
      |Audit.A4038.lrC X y (Audit.A4038.lrPlus μ t u) j| = M} γ ↔
    Audit.A4038s31.earliestJoin X y μ u J γ := by
  unfold Audit.A4038s31.earliestJoin
  have heq : ({t : ℝ | 0 < t ∧ ∃ j, j ∉ J ∧ ∃ M,
      Audit.A4038.lrMax (Audit.A4038.lrC X y (Audit.A4038.lrPlus μ t u)) M ∧
      |Audit.A4038.lrC X y (Audit.A4038.lrPlus μ t u) j| = M} : Set ℝ) =
      {t : ℝ | 0 < t ∧ ∃ j, j ∉ J ∧
        ∀ l, |Audit.A4038s31.correlation X y (Audit.A4038s31.along μ t u) l| ≤
        |Audit.A4038s31.correlation X y (Audit.A4038s31.along μ t u) j|} := by
    ext t
    constructor
    · rintro ⟨ht,j,hj,M,hM,hv⟩
      refine ⟨ht,j,hj,?_⟩
      intro l
      change _ ≤ |Audit.A4038.lrC X y (Audit.A4038.lrPlus μ t u) j|
      rw [hv]
      exact hM.1 l
    · rintro ⟨ht,j,hj,hmax⟩
      exact ⟨ht,j,hj,_,⟨hmax,⟨j,rfl⟩⟩,rfl⟩
  rw [heq]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4038.claim_31 ↔ Audit.A4038s31.claim_1 := by
  unfold Audit.A4038.claim_31 Audit.A4038s31.claim_1
  dsimp only
  constructor
  · intro first n m X y hX hy k μ J s z c a γ hr ha hj hc
    have h := first n m k X y μ J s z c a γ hX hy
      ((reached_agrees _ _ _ _).mpr hr) ((active_agrees _ _ _ _ _ _ _ _).mpr ha)
      hj ((choice_agrees _ _ _ _ _ _ _ _).mpr hc)
    exact ⟨h.1,(joining_agrees _ _ _ _ _ _).mp h.2.1,h.2.2.1.1,h.2.2.1.2,h.2.2.2⟩
  · intro second n m k X y μ J s z c a γ hX hy hr ha hj hc
    have h := second n m X y hX hy k μ J s z c a γ
      ((reached_agrees _ _ _ _).mp hr) ((active_agrees _ _ _ _ _ _ _ _).mp ha)
      hj ((choice_agrees _ _ _ _ _ _ _ _).mp hc)
    exact ⟨h.1,(joining_agrees _ _ _ _ _ _).mpr h.2.1,⟨h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩

end Sub.S4038s31
