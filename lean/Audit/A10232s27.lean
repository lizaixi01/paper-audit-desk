import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s27

noncomputable def l1Norm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  ∑ j : Fin p, abs (v j)

noncomputable def l2NormSq {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (v i) ^ 2

noncomputable def l2SqOn {p : ℕ} (T : Finset (Fin p)) (v : Fin p → ℝ) : ℝ :=
  ∑ j ∈ T, (v j) ^ 2

noncomputable def mulMatVec {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (v : Fin p → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin p, X i j * v j

noncomputable def mulTranspose {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (w : Fin n → ℝ) : Fin p → ℝ :=
  fun j => ∑ i : Fin n, X i j * w i

noncomputable def restrictedMul {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (T : Finset (Fin p)) (c : Fin p → ℝ) : Fin n → ℝ :=
  fun i => ∑ j ∈ T, X i j * c j

noncomputable def restrictedIsometryProperty {n p : ℕ}
    (X : Fin n → Fin p → ℝ) (S : ℕ) (d : ℝ) : Prop :=
  0 ≤ d ∧
    ∀ (T : Finset (Fin p)) (c : Fin p → ℝ),
      T.card ≤ S →
      ((1 - d) * l2SqOn T c ≤ l2NormSq (restrictedMul X T c) ∧
        l2NormSq (restrictedMul X T c) ≤ (1 + d) * l2SqOn T c)

noncomputable def deltaConstant {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (S : ℕ) : ℝ :=
  sInf {d : ℝ | restrictedIsometryProperty X S d}

noncomputable def restrictedOrthogonalityProperty {n p : ℕ}
    (X : Fin n → Fin p → ℝ) (S S' : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧
    ∀ (T T' : Finset (Fin p)) (c c' : Fin p → ℝ),
      T.card ≤ S →
      T'.card ≤ S' →
      (∀ j : Fin p, j ∈ T → j ∈ T' → False) →
      abs (∑ i : Fin n,
        restrictedMul X T c i * restrictedMul X T' c' i) ≤
        t * Real.sqrt (l2SqOn T c) * Real.sqrt (l2SqOn T' c')

noncomputable def thetaConstant {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (S S' : ℕ) : ℝ :=
  sInf {t : ℝ | restrictedOrthogonalityProperty X S S' t}

noncomputable def orderedDecay {p : ℕ} (β : Fin p → ℝ)
    (R s : ℝ) : Prop :=
  ∃ e : Equiv.Perm (Fin p),
    Antitone (fun i : Fin p => abs (β (e i))) ∧
      ∀ i : Fin p,
        abs (β (e i)) ≤
          R * Real.rpow ((i.val : ℝ) + 1) (-1 / s)

noncomputable def rParam (s : ℝ) : ℝ :=
  1 / s - 1 / 2

noncomputable def minimaxFactor (R σ s : ℝ) : ℝ :=
  Real.rpow R (2 / (2 * rParam s + 1)) *
    Real.rpow (σ ^ 2) (2 * rParam s / (2 * rParam s + 1))

noncomputable def feasibleDantzigSelector {n p : ℕ}
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (σ lam : ℝ)
    (βt : Fin p → ℝ) : Prop :=
  ∀ j : Fin p,
    abs (mulTranspose X
      (fun i : Fin n => y i - mulMatVec X βt i) j) ≤ lam * σ

noncomputable def isDantzigSelector {n p : ℕ}
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (σ lam : ℝ)
    (βt : Fin p → ℝ) : Prop :=
  feasibleDantzigSelector X y σ lam βt ∧
    ∀ gamma : Fin p → ℝ,
      feasibleDantzigSelector X y σ lam gamma →
        l1Norm βt ≤ l1Norm gamma

noncomputable def gaussianProbability (n : ℕ) (σ : ℝ)
    (E : Set (Fin n → ℝ)) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * σ) ^ n) *
    (∫ z in E,
      Real.exp (-(∑ i : Fin n, (z i) ^ 2) / (2 * σ ^ 2))
      ∂MeasureTheory.volume)

noncomputable def claim_1 : Prop :=
  ∀ (n p : ℕ) (X : Fin n → Fin p → ℝ) (β : Fin p → ℝ)
    (R σ s : ℝ) (Sstar : ℕ),
    2 ≤ p →
    1 ≤ n →
    1 ≤ Sstar →
    3 * Sstar ≤ p →
    0 < R →
    0 < σ →
    0 < s →
    s ≤ 1 →
    orderedDecay β R s →
    (∀ j : Fin p, (∑ i : Fin n, (X i j) ^ 2) = 1) →
    deltaConstant X (2 * Sstar) + thetaConstant X Sstar (2 * Sstar) < 1 →
    (Sstar : ℝ) ≥ Real.rpow (R / σ) (1 / s) →
    ∃ C : ℝ, 0 < C ∧
      gaussianProbability n σ
        {z : Fin n → ℝ |
          (∃ βhat : Fin p → ℝ,
            isDantzigSelector X
              (fun i : Fin n => mulMatVec X β i + z i)
              σ (Real.sqrt (2 * Real.log (p : ℝ))) βhat) ∧
          ∀ βhat : Fin p → ℝ,
            isDantzigSelector X
              (fun i : Fin n => mulMatVec X β i + z i)
              σ (Real.sqrt (2 * Real.log (p : ℝ))) βhat →
            l2NormSq (fun j : Fin p => βhat j - β j) ≤
              C * Real.log (p : ℝ) * minimaxFactor R σ s} ≥
        1 - 1 / Real.sqrt (Real.pi * Real.log (p : ℝ))

end Audit.A10232s27
