import Mathlib
import Audit.A2670
import Audit.A2670s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2670s7

theorem solution : Audit.A2670.claim_7 ↔ Audit.A2670s7.claim_1 := by
  have frob_sq : ∀ {I₁ I₂ I₃ : ℕ} (X : Audit.A2670.Tensor3 I₁ I₂ I₃),
      Audit.A2670.frobNorm3 X ^ 2 = Audit.A2670.inner3 X X := by
    intro I₁ I₂ I₃ X
    apply Real.sq_sqrt
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => mul_self_nonneg (X i j k)
  have rank_le : ∀ {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ),
      U.transpose * U = 1 → n ≤ m := by
    intro m n U hU
    have hinj : Function.Injective U.mulVecLin := by
      intro v w hvw
      have h1 : U.transpose.mulVec (U.mulVec v) = U.transpose.mulVec (U.mulVec w) :=
        congrArg U.transpose.mulVec hvw
      simp only [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] at h1
      exact h1
    have hfin := LinearMap.finrank_le_finrank_of_injective hinj
    simpa only [Module.finrank_fin_fun] using hfin
  have hobj1 : ∀ {I₁ I₂ I₃ : ℕ} (Y S Z Γ₁ Γ₂ : Audit.A2670.Tensor3 I₁ I₂ I₃) (μ : ℝ)
      (X : Audit.A2670.Tensor3 I₁ I₂ I₃),
      Audit.A2670.inner3 Γ₁ (Y - X - S) + Audit.A2670.inner3 Γ₂ (X - Z) +
        (μ / 2) * (Audit.A2670.frobNorm3 (Y - X - S) ^ 2 + Audit.A2670.frobNorm3 (X - Z) ^ 2) =
      Audit.A2670s7.tensorInner Γ₁ (Audit.A2670s7.tensorSub (Audit.A2670s7.tensorSub Y X) S) +
        Audit.A2670s7.tensorInner Γ₂ (Audit.A2670s7.tensorSub X Z) +
        (μ / 2) * (Audit.A2670s7.tensorFrobSq (Audit.A2670s7.tensorSub (Audit.A2670s7.tensorSub Y X) S) +
          Audit.A2670s7.tensorFrobSq (Audit.A2670s7.tensorSub X Z)) := by
    intro I₁ I₂ I₃ Y S Z Γ₁ Γ₂ μ X
    rw [frob_sq, frob_sq]
    rfl
  have hM : ∀ {I₁ I₂ I₃ : ℕ} (Y S Z Γ₁ Γ₂ : Audit.A2670.Tensor3 I₁ I₂ I₃) (μ : ℝ),
      (fun i j k => (1 / 2 : ℝ) * (Y i j k - S i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)) =
      Audit.A2670s7.tensorSmul (1 / 2 : ℝ)
        (Audit.A2670s7.tensorAdd (Audit.A2670s7.tensorAdd (Audit.A2670s7.tensorSub Y S) Z)
          (Audit.A2670s7.tensorSmul (1 / μ) (Audit.A2670s7.tensorSub Γ₁ Γ₂))) := by
    intro I₁ I₂ I₃ Y S Z Γ₁ Γ₂ μ
    funext i j k
    simp only [Audit.A2670s7.tensorSmul, Audit.A2670s7.tensorAdd, Audit.A2670s7.tensorSub]
    ring
  have hobj2 : ∀ {I₁ I₂ I₃ : ℕ} (Y S Z Γ₁ Γ₂ : Audit.A2670.Tensor3 I₁ I₂ I₃) (μ : ℝ)
      (X : Audit.A2670.Tensor3 I₁ I₂ I₃),
      μ * Audit.A2670.frobNorm3
        (X - fun i j k => (1 / 2 : ℝ) * (Y i j k - S i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)) ^ 2 =
      μ * Audit.A2670s7.tensorFrobSq
        (Audit.A2670s7.tensorSub X
          (Audit.A2670s7.tensorSmul (1 / 2 : ℝ)
            (Audit.A2670s7.tensorAdd (Audit.A2670s7.tensorAdd (Audit.A2670s7.tensorSub Y S) Z)
              (Audit.A2670s7.tensorSmul (1 / μ) (Audit.A2670s7.tensorSub Γ₁ Γ₂))))) := by
    intro I₁ I₂ I₃ Y S Z Γ₁ Γ₂ μ X
    rw [frob_sq, hM]
    rfl
  constructor
  · intro h I₁ I₂ I₃ r₁ r₂ r₃ Y S Z Γ₁ Γ₂ μ hμ C₀ U₁₀ U₂₀ U₃₀ objOrig objEquiv hU₀
    rcases hU₀ with ⟨hU₁₀, hU₂₀, hU₃₀⟩
    by_cases hpos : 0 < μ
    · have hr₁ : r₁ ≤ I₁ := rank_le U₁₀ hU₁₀
      have hr₂ : r₂ ≤ I₂ := rank_le U₂₀ hU₂₀
      have hr₃ : r₃ ≤ I₃ := rank_le U₃₀ hU₃₀
      have hspec := h I₁ I₂ I₃ r₁ r₂ r₃ hr₁ hr₂ hr₃ μ hpos Y S Z Γ₁ Γ₂ C₀ U₁₀ U₂₀ U₃₀ hU₁₀ hU₂₀ hU₃₀
      constructor
      · intro hmin C U₁ U₂ U₃ hU
        rcases hU with ⟨hU₁, hU₂, hU₃⟩
        have hmin' : ∀ (C' : Audit.A2670.Tensor3 r₁ r₂ r₃)
            (U₁' : Matrix (Fin I₁) (Fin r₁) ℝ)
            (U₂' : Matrix (Fin I₂) (Fin r₂) ℝ)
            (U₃' : Matrix (Fin I₃) (Fin r₃) ℝ),
            U₁'.transpose * U₁' = 1 → U₂'.transpose * U₂' = 1 → U₃'.transpose * U₃' = 1 →
            Audit.A2670.inner3 Γ₁ (Y - Audit.A2670.tuckerProd C₀ U₁₀ U₂₀ U₃₀ - S) +
              Audit.A2670.inner3 Γ₂ (Audit.A2670.tuckerProd C₀ U₁₀ U₂₀ U₃₀ - Z) +
              (μ / 2) * (Audit.A2670.frobNorm3 (Y - Audit.A2670.tuckerProd C₀ U₁₀ U₂₀ U₃₀ - S) ^ 2 +
                Audit.A2670.frobNorm3 (Audit.A2670.tuckerProd C₀ U₁₀ U₂₀ U₃₀ - Z) ^ 2) ≤
            Audit.A2670.inner3 Γ₁ (Y - Audit.A2670.tuckerProd C' U₁' U₂' U₃' - S) +
              Audit.A2670.inner3 Γ₂ (Audit.A2670.tuckerProd C' U₁' U₂' U₃' - Z) +
              (μ / 2) * (Audit.A2670.frobNorm3 (Y - Audit.A2670.tuckerProd C' U₁' U₂' U₃' - S) ^ 2 +
                Audit.A2670.frobNorm3 (Audit.A2670.tuckerProd C' U₁' U₂' U₃' - Z) ^ 2) := by
          intro C' U₁' U₂' U₃' hU₁' hU₂' hU₃'
          rw [hobj1, hobj1]
          exact hmin C' U₁' U₂' U₃' ⟨hU₁', hU₂', hU₃'⟩
        have hle := hspec.mp hmin' C U₁ U₂ U₃ hU₁ hU₂ hU₃
        simp only [objEquiv]
        rw [← hobj2, ← hobj2]
        exact hle
      · intro hmin C U₁ U₂ U₃ hU
        rcases hU with ⟨hU₁, hU₂, hU₃⟩
        have hmin' : ∀ (C' : Audit.A2670.Tensor3 r₁ r₂ r₃)
            (U₁' : Matrix (Fin I₁) (Fin r₁) ℝ)
            (U₂' : Matrix (Fin I₂) (Fin r₂) ℝ)
            (U₃' : Matrix (Fin I₃) (Fin r₃) ℝ),
            U₁'.transpose * U₁' = 1 → U₂'.transpose * U₂' = 1 → U₃'.transpose * U₃' = 1 →
            μ * Audit.A2670.frobNorm3
              (Audit.A2670.tuckerProd C₀ U₁₀ U₂₀ U₃₀ -
                fun i j k => (1 / 2 : ℝ) * (Y i j k - S i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)) ^ 2 ≤
            μ * Audit.A2670.frobNorm3
              (Audit.A2670.tuckerProd C' U₁' U₂' U₃' -
                fun i j k => (1 / 2 : ℝ) * (Y i j k - S i j k + Z i j k + (Γ₁ i j k - Γ₂ i j k) / μ)) ^ 2 := by
          intro C' U₁' U₂' U₃' hU₁' hU₂' hU₃'
          rw [hobj2, hobj2]
          exact hmin C' U₁' U₂' U₃' ⟨hU₁', hU₂', hU₃'⟩
        have hle := hspec.mpr hmin' C U₁ U₂ U₃ hU₁ hU₂ hU₃
        simp only [objOrig]
        rw [← hobj1, ← hobj1]
        exact hle
    · have hpt : ∀ (x₁ x₂ y s z g₁ g₂ : ℝ),
          (g₁ * (y - x₁ - s) + g₂ * (x₁ - z) +
            (μ / 2) * ((y - x₁ - s) * (y - x₁ - s) + (x₁ - z) * (x₁ - z))) -
          (g₁ * (y - x₂ - s) + g₂ * (x₂ - z) +
            (μ / 2) * ((y - x₂ - s) * (y - x₂ - s) + (x₂ - z) * (x₂ - z))) =
          μ * ((x₁ - (1 / 2) * (y - s + z + (1 / μ) * (g₁ - g₂))) *
               (x₁ - (1 / 2) * (y - s + z + (1 / μ) * (g₁ - g₂)))) -
          μ * ((x₂ - (1 / 2) * (y - s + z + (1 / μ) * (g₁ - g₂))) *
               (x₂ - (1 / 2) * (y - s + z + (1 / μ) * (g₁ - g₂)))) := by
        intro x₁ x₂ y s z g₁ g₂
        field_simp [hμ]
        ring
      have hdiff : ∀ (X₁ X₂ : Fin I₁ → Fin I₂ → Fin I₃ → ℝ),
          objOrig X₁ - objOrig X₂ = objEquiv X₁ - objEquiv X₂ := by
        intro X₁ X₂
        simp only [objOrig, objEquiv, Audit.A2670s7.tensorFrobSq, Audit.A2670s7.tensorInner,
          Audit.A2670s7.tensorSub, Audit.A2670s7.tensorAdd, Audit.A2670s7.tensorSmul]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        exact hpt (X₁ i j k) (X₂ i j k) (Y i j k) (S i j k) (Z i j k) (Γ₁ i j k) (Γ₂ i j k)
      constructor
      · intro hmin C U₁ U₂ U₃ hU
        linarith [hmin C U₁ U₂ U₃ hU, hdiff (Audit.A2670s7.tuckerProd C₀ U₁₀ U₂₀ U₃₀) (Audit.A2670s7.tuckerProd C U₁ U₂ U₃)]
      · intro hmin C U₁ U₂ U₃ hU
        linarith [hmin C U₁ U₂ U₃ hU, hdiff (Audit.A2670s7.tuckerProd C₀ U₁₀ U₂₀ U₃₀) (Audit.A2670s7.tuckerProd C U₁ U₂ U₃)]
  · intro h I₁ I₂ I₃ r₁ r₂ r₃ _ _ _ μ hμ Y S Z Γ₁ Γ₂ C U₁ U₂ U₃ hU₁ hU₂ hU₃ obj1 M obj2
    have hspec := h I₁ I₂ I₃ r₁ r₂ r₃ Y S Z Γ₁ Γ₂ μ (ne_of_gt hμ) C U₁ U₂ U₃ ⟨hU₁, hU₂, hU₃⟩
    constructor
    · intro hmin C' U₁' U₂' U₃' hU₁' hU₂' hU₃'
      have hmin' : ∀ (C'' : Fin r₁ → Fin r₂ → Fin r₃ → ℝ)
          (U₁'' : Matrix (Fin I₁) (Fin r₁) ℝ)
          (U₂'' : Matrix (Fin I₂) (Fin r₂) ℝ)
          (U₃'' : Matrix (Fin I₃) (Fin r₃) ℝ),
          U₁''.transpose * U₁'' = 1 ∧ U₂''.transpose * U₂'' = 1 ∧ U₃''.transpose * U₃'' = 1 →
          Audit.A2670s7.tensorInner Γ₁ (Audit.A2670s7.tensorSub (Audit.A2670s7.tensorSub Y (Audit.A2670s7.tuckerProd C U₁ U₂ U₃)) S) +
            Audit.A2670s7.tensorInner Γ₂ (Audit.A2670s7.tensorSub (Audit.A2670s7.tuckerProd C U₁ U₂ U₃) Z) +
            (μ / 2) * (Audit.A2670s7.tensorFrobSq (Audit.A2670s7.tensorSub (Audit.A2670s7.tensorSub Y (Audit.A2670s7.tuckerProd C U₁ U₂ U₃)) S) +
              Audit.A2670s7.tensorFrobSq (Audit.A2670s7.tensorSub (Audit.A2670s7.tuckerProd C U₁ U₂ U₃) Z)) ≤
          Audit.A2670s7.tensorInner Γ₁ (Audit.A2670s7.tensorSub (Audit.A2670s7.tensorSub Y (Audit.A2670s7.tuckerProd C'' U₁'' U₂'' U₃'')) S) +
            Audit.A2670s7.tensorInner Γ₂ (Audit.A2670s7.tensorSub (Audit.A2670s7.tuckerProd C'' U₁'' U₂'' U₃'') Z) +
            (μ / 2) * (Audit.A2670s7.tensorFrobSq (Audit.A2670s7.tensorSub (Audit.A2670s7.tensorSub Y (Audit.A2670s7.tuckerProd C'' U₁'' U₂'' U₃'')) S) +
              Audit.A2670s7.tensorFrobSq (Audit.A2670s7.tensorSub (Audit.A2670s7.tuckerProd C'' U₁'' U₂'' U₃'') Z)) := by
        intro C'' U₁'' U₂'' U₃'' ⟨h1, h2, h3⟩
        rw [← hobj1, ← hobj1]
        exact hmin C'' U₁'' U₂'' U₃'' h1 h2 h3
      have hle := hspec.mp hmin' C' U₁' U₂' U₃' ⟨hU₁', hU₂', hU₃'⟩
      simp only [obj2, M]
      rw [hobj2, hobj2]
      exact hle
    · intro hmin C' U₁' U₂' U₃' hU₁' hU₂' hU₃'
      have hmin' : ∀ (C'' : Fin r₁ → Fin r₂ → Fin r₃ → ℝ)
          (U₁'' : Matrix (Fin I₁) (Fin r₁) ℝ)
          (U₂'' : Matrix (Fin I₂) (Fin r₂) ℝ)
          (U₃'' : Matrix (Fin I₃) (Fin r₃) ℝ),
          U₁''.transpose * U₁'' = 1 ∧ U₂''.transpose * U₂'' = 1 ∧ U₃''.transpose * U₃'' = 1 →
          μ * Audit.A2670s7.tensorFrobSq
            (Audit.A2670s7.tensorSub (Audit.A2670s7.tuckerProd C U₁ U₂ U₃)
              (Audit.A2670s7.tensorSmul (1 / 2 : ℝ)
                (Audit.A2670s7.tensorAdd (Audit.A2670s7.tensorAdd (Audit.A2670s7.tensorSub Y S) Z)
                  (Audit.A2670s7.tensorSmul (1 / μ) (Audit.A2670s7.tensorSub Γ₁ Γ₂))))) ≤
          μ * Audit.A2670s7.tensorFrobSq
            (Audit.A2670s7.tensorSub (Audit.A2670s7.tuckerProd C'' U₁'' U₂'' U₃'')
              (Audit.A2670s7.tensorSmul (1 / 2 : ℝ)
                (Audit.A2670s7.tensorAdd (Audit.A2670s7.tensorAdd (Audit.A2670s7.tensorSub Y S) Z)
                  (Audit.A2670s7.tensorSmul (1 / μ) (Audit.A2670s7.tensorSub Γ₁ Γ₂))))) := by
        intro C'' U₁'' U₂'' U₃'' ⟨h1, h2, h3⟩
        rw [← hobj2, ← hobj2]
        exact hmin C'' U₁'' U₂'' U₃'' h1 h2 h3
      have hle := hspec.mpr hmin' C' U₁' U₂' U₃' ⟨hU₁', hU₂', hU₃'⟩
      simp only [obj1]
      rw [hobj1, hobj1]
      exact hle

end Sub.S2670s7
