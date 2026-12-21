import Mathlib
import Audit.A8541

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9305

open MeasureTheory
open Audit.A8541

-- 可积性沿逐点相等传递
theorem w55_int_congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (h : ∀ ω, f ω = g ω) :
    Integrable g μ :=
  hf.congr (Filter.Eventually.of_forall h)

-- 积分沿逐点相等传递
theorem w55_integral_congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (h : ∀ ω, f ω = g ω) :
    ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ := by
  congr 1
  funext ω
  exact h ω

-- 平方中心化展开的积分
theorem w55_int_sq_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (c : ℝ)
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω => (Y ω) ^ 2) μ) :
    ∫ ω, (Y ω - c) ^ 2 ∂μ
      = ∫ ω, (Y ω) ^ 2 ∂μ - 2 * c * ∫ ω, Y ω ∂μ + c ^ 2 := by
  have h1 : Integrable (fun ω => (Y ω) ^ 2 - (2 * c) * Y ω) μ :=
    hY2.sub (hY.const_mul (2 * c))
  calc ∫ ω, (Y ω - c) ^ 2 ∂μ
      = ∫ ω, ((Y ω) ^ 2 - (2 * c) * Y ω + c ^ 2) ∂μ :=
        w55_integral_congr (fun ω => by ring)
    _ = (∫ ω, ((Y ω) ^ 2 - (2 * c) * Y ω) ∂μ) + c ^ 2 := by
        rw [integral_add h1 (integrable_const (c ^ 2))]
        simp
    _ = ∫ ω, (Y ω) ^ 2 ∂μ - 2 * c * ∫ ω, Y ω ∂μ + c ^ 2 := by
        rw [integral_sub hY2 (hY.const_mul (2 * c)), integral_const_mul]

-- 历史依赖版单项的分解
theorem w55_termH_eq {𝒳 ℋ 𝒜 : Type*} [DecidableEq 𝒜] (π : 𝒳 → 𝒜)
    (ρhat : 𝒜 → 𝒳 → ℝ) (phat : 𝒜 → 𝒳 → ℋ → ℝ) (x : 𝒳) (h : ℋ) (a : 𝒜)
    (r : 𝒜 → ℝ) :
    drTermH π ρhat phat x h a r
      = ρhat (π x) x + drInd π x a *
        ((1 / phat (π x) x h) * r (π x)
          + (-(ρhat (π x) x / phat (π x) x h))) := by
  by_cases hxa : π x = a
  · subst hxa
    simp [drTermH, drInd]
    ring
  · simp [drTermH, drInd, hxa]

-- 平稳版单项的分解
theorem w55_termS_eq {𝒳 𝒜 : Type*} [DecidableEq 𝒜] (π : 𝒳 → 𝒜)
    (ρhat : 𝒜 → 𝒳 → ℝ) (phat : 𝒜 → 𝒳 → ℝ) (x : 𝒳) (a : 𝒜) (r : 𝒜 → ℝ) :
    drTermS π ρhat phat x a r
      = ρhat (π x) x + drInd π x a *
        ((1 / phat (π x) x) * r (π x)
          + (-(ρhat (π x) x / phat (π x) x))) := by
  by_cases hxa : π x = a
  · subst hxa
    simp [drTermS, drInd]
    ring
  · simp [drTermS, drInd, hxa]

-- epsilon 平方的展开
theorem w55_eps_sq_eq {𝒳 𝒜 : Type*} [DecidableEq 𝒜] (π : 𝒳 → 𝒜)
    (ρ : 𝒜 → 𝒳 → ℝ) (phat : 𝒜 → 𝒳 → ℝ) (x : 𝒳) (a : 𝒜) (r : 𝒜 → ℝ) :
    (drEps π ρ phat x a r) ^ 2
      = drInd π x a *
        ((1 / (phat (π x) x) ^ 2) * (r (π x)) ^ 2
          + (-2 * ρ (π x) x / (phat (π x) x) ^ 2) * r (π x)
          + (ρ (π x) x) ^ 2 / (phat (π x) x) ^ 2) := by
  by_cases hxa : π x = a
  · subst hxa
    simp [drEps, drInd]
    ring
  · simp [drEps, drInd, hxa]

-- 平稳版单项平方的展开
theorem w55_termS_sq_eq {𝒳 𝒜 : Type*} [DecidableEq 𝒜] (π : 𝒳 → 𝒜)
    (ρhat : 𝒜 → 𝒳 → ℝ) (phat : 𝒜 → 𝒳 → ℝ) (x : 𝒳) (a : 𝒜) (r : 𝒜 → ℝ) :
    (drTermS π ρhat phat x a r) ^ 2
      = (ρhat (π x) x) ^ 2 + drInd π x a *
        ((1 / (phat (π x) x) ^ 2) * (r (π x)) ^ 2
          + (2 * ρhat (π x) x / phat (π x) x
            - 2 * ρhat (π x) x / (phat (π x) x) ^ 2) * r (π x)
          + ((ρhat (π x) x) ^ 2 / (phat (π x) x) ^ 2
            - 2 * (ρhat (π x) x) ^ 2 / phat (π x) x)) := by
  by_cases hxa : π x = a
  · subst hxa
    simp [drTermS, drInd]
    ring
  · simp [drTermS, drInd, hxa]

-- 历史依赖版逐点恒等式：rhohat 加修正期望被积量等于 rho 加 Delta 乘 delta
theorem w55_meanH_id {𝒳 ℋ 𝒜 : Type*} (π : 𝒳 → 𝒜) (ρ ρhat : 𝒜 → 𝒳 → ℝ)
    (p phat : 𝒜 → 𝒳 → ℋ → ℝ) (x : 𝒳) (h : ℋ) :
    ρhat (π x) x + p (π x) x h *
        ((1 / phat (π x) x h) * ρ (π x) x
          + (-(ρhat (π x) x / phat (π x) x h)))
      = ρ (π x) x + drDelta ρhat ρ (π x) x * drDeltaH p phat (π x) x h := by
  unfold drDelta drDeltaH
  ring

-- 平稳版逐点恒等式
theorem w55_meanS_id {𝒳 𝒜 : Type*} (π : 𝒳 → 𝒜) (ρ ρhat : 𝒜 → 𝒳 → ℝ)
    (p phat : 𝒜 → 𝒳 → ℝ) (x : 𝒳) :
    ρhat (π x) x + p (π x) x *
        ((1 / phat (π x) x) * ρ (π x) x
          + (-(ρhat (π x) x / phat (π x) x)))
      = drMeanFun π ρ ρhat p phat x := by
  unfold drMeanFun drDelta drDeltaS
  ring

-- 定理 2 的逐点上下文恒等式
theorem w55_ctx_id {𝒳 𝒜 : Type*} (π : 𝒳 → 𝒜) (ρ ρhat : 𝒜 → 𝒳 → ℝ)
    (p phat : 𝒜 → 𝒳 → ℝ) (q : 𝒳 → ℝ) (x : 𝒳)
    (hphat : phat (π x) x ≠ 0) (hp : p (π x) x ≠ 0) :
    (ρhat (π x) x) ^ 2 + p (π x) x *
        ((1 / (phat (π x) x) ^ 2) * q x
          + (2 * ρhat (π x) x / phat (π x) x
            - 2 * ρhat (π x) x / (phat (π x) x) ^ 2) * ρ (π x) x
          + ((ρhat (π x) x) ^ 2 / (phat (π x) x) ^ 2
            - 2 * (ρhat (π x) x) ^ 2 / phat (π x) x))
      = p (π x) x * (q x - (ρ (π x) x) ^ 2) / (phat (π x) x) ^ 2
        + (drMeanFun π ρ ρhat p phat x) ^ 2
        + drPenFun π ρ ρhat p phat x := by
  unfold drMeanFun drPenFun drDelta drDeltaS
  field_simp
  ring

-- 中心化平均的二阶矩：对角项相同、交叉项积分为零时
theorem w55_avg_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : 0 < m) (Z : Fin m → Ω → ℝ) (s : ℝ)
    (hZ2int : ∀ i, Integrable (fun ω => (Z i ω) ^ 2) μ)
    (hZZint : ∀ i j, Integrable (fun ω => Z i ω * Z j ω) μ)
    (hcross : ∀ i j, i ≠ j → ∫ ω, Z i ω * Z j ω ∂μ = 0)
    (hdiag : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂μ = s) :
    ∫ ω, ((1 / (m : ℝ)) * ∑ i, Z i ω) ^ 2 ∂μ = (1 / (m : ℝ)) * s := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpoint : ∀ ω, ((1 / (m : ℝ)) * ∑ i, Z i ω) ^ 2
      = (1 / (m : ℝ)) ^ 2 *
        ((∑ i, (Z i ω) ^ 2)
          + ∑ i, ∑ j ∈ Finset.univ.erase i, Z i ω * Z j ω) := by
    intro ω
    have hsq : (∑ i, Z i ω) ^ 2 = ∑ i, ∑ j, Z i ω * Z j ω := by
      rw [sq, Finset.sum_mul_sum]
    have hinner : ∀ i, (∑ j, Z i ω * Z j ω)
        = (Z i ω) ^ 2 + ∑ j ∈ Finset.univ.erase i, Z i ω * Z j ω := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ (fun j => Z i ω * Z j ω)
        (Finset.mem_univ i)]
      ring_nf
    rw [mul_pow, hsq, Finset.sum_congr rfl (fun i _ => hinner i),
      Finset.sum_add_distrib]
  calc ∫ ω, ((1 / (m : ℝ)) * ∑ i, Z i ω) ^ 2 ∂μ
      = (1 / (m : ℝ)) ^ 2 *
          ∫ ω, ((∑ i, (Z i ω) ^ 2)
            + ∑ i, ∑ j ∈ Finset.univ.erase i, Z i ω * Z j ω) ∂μ := by
        rw [w55_integral_congr hpoint, integral_const_mul]
    _ = (1 / (m : ℝ)) ^ 2 * ((m : ℝ) * s) := by
        have hdiagInt : Integrable (fun ω => ∑ i, (Z i ω) ^ 2) μ :=
          integrable_finsetSum Finset.univ (fun i _ => hZ2int i)
        have hcrossInt : Integrable
            (fun ω => ∑ i, ∑ j ∈ Finset.univ.erase i, Z i ω * Z j ω) μ :=
          integrable_finsetSum Finset.univ (fun i _ =>
            integrable_finsetSum (Finset.univ.erase i)
              (fun j _ => hZZint i j))
        rw [integral_add hdiagInt hcrossInt,
          integral_finsetSum Finset.univ (fun i _ => hZ2int i),
          integral_finsetSum Finset.univ (fun i _ =>
            integrable_finsetSum (Finset.univ.erase i)
              (fun j _ => hZZint i j))]
        have hcross0 : (∑ i, ∫ ω,
            ∑ j ∈ Finset.univ.erase i, Z i ω * Z j ω ∂μ) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [integral_finsetSum (Finset.univ.erase i)
            (fun j _ => hZZint i j)]
          apply Finset.sum_eq_zero
          intro j hj
          exact hcross i j (by
            intro hij
            subst hij
            exact Finset.notMem_erase i Finset.univ hj)
        rw [hcross0, add_zero]
        congr 1
        rw [Finset.sum_congr rfl (fun i _ => hdiag i)]
        simp [Finset.sum_const, Finset.card_univ]
    _ = (1 / (m : ℝ)) * s := by
        field_simp

theorem prove_claim_2 : Audit.A8541.claim_2 := by
  intro Ω 𝒳 𝒜 _ _ _ _ _ μ _ m hm π ρ ρhat p phat q X A rvec Xc
    _hX _hA _hr _hXc _hrbd _hρbd _hqbd _hpbd _hphatbd hphatne hpne
    hmoment1 hmoment2 hctx hEpsSame hcross hIntY hIntYY hIntY2 hIntEps2
    hIntRhohat hIntPiece1 hIntRhohat2 hIntPiece2 hIntEpsPiece hIntMean2
    hIntPen hIntMeanC hIntMean2C hIntPenC
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set c : ℝ := ∫ ω, drMeanFun π ρ ρhat p phat (Xc ω) ∂μ with hc
  set E0 : ℝ := ∫ ω, (drEps π ρ phat (X ⟨0, hm⟩ ω) (A ⟨0, hm⟩ ω)
    (rvec ⟨0, hm⟩ ω)) ^ 2 ∂μ with hE0
  set M2 : ℝ := ∫ ω, (drMeanFun π ρ ρhat p phat (Xc ω)) ^ 2 ∂μ with hM2
  set P0 : ℝ := ∫ ω, drPenFun π ρ ρhat p phat (Xc ω) ∂μ with hP0
  have hIntMean : ∀ i,
      Integrable (fun ω => drMeanFun π ρ ρhat p phat (X i ω)) μ := by
    intro i
    apply w55_int_congr ((hIntRhohat i).add (hIntPiece1 i))
    intro ω
    simp only [Pi.add_apply]
    exact w55_meanS_id π ρ ρhat p phat (X i ω)
  have hEY : ∀ i,
      ∫ ω, drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω) ∂μ = c := by
    intro i
    have hcorrInt : Integrable (fun ω => drInd π (X i ω) (A i ω) *
        ((1 / phat (π (X i ω)) (X i ω)) * rvec i ω (π (X i ω))
          + (-(ρhat (π (X i ω)) (X i ω)
            / phat (π (X i ω)) (X i ω))))) μ := by
      apply w55_int_congr ((hIntY i).sub (hIntRhohat i))
      intro ω
      simp only [Pi.sub_apply]
      rw [w55_termS_eq]
      ring
    calc ∫ ω, drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω) ∂μ
        = (∫ ω, ρhat (π (X i ω)) (X i ω) ∂μ)
          + ∫ ω, drInd π (X i ω) (A i ω) *
              ((1 / phat (π (X i ω)) (X i ω)) * rvec i ω (π (X i ω))
                + (-(ρhat (π (X i ω)) (X i ω)
                  / phat (π (X i ω)) (X i ω)))) ∂μ := by
          rw [w55_integral_congr (fun ω => w55_termS_eq π ρhat phat
            (X i ω) (A i ω) (rvec i ω)),
            integral_add (hIntRhohat i) hcorrInt]
      _ = (∫ ω, ρhat (π (X i ω)) (X i ω) ∂μ)
          + ∫ ω, p (π (X i ω)) (X i ω) *
              ((1 / phat (π (X i ω)) (X i ω)) * ρ (π (X i ω)) (X i ω)
                + (-(ρhat (π (X i ω)) (X i ω)
                  / phat (π (X i ω)) (X i ω)))) ∂μ := by
          congr 1
          exact hmoment1 i (fun x => 1 / phat (π x) x)
            (fun x => -(ρhat (π x) x / phat (π x) x))
      _ = ∫ ω, drMeanFun π ρ ρhat p phat (X i ω) ∂μ := by
          rw [← integral_add (hIntRhohat i) (hIntPiece1 i)]
          exact w55_integral_congr (fun ω =>
            w55_meanS_id π ρ ρhat p phat (X i ω))
      _ = c := hctx i (drMeanFun π ρ ρhat p phat) (hIntMean i) hIntMeanC
  have hEpsPieceEq : ∀ i,
      ∫ ω, p (π (X i ω)) (X i ω)
          * (q (X i ω) - (ρ (π (X i ω)) (X i ω)) ^ 2)
          / (phat (π (X i ω)) (X i ω)) ^ 2 ∂μ = E0 := by
    intro i
    have h1 : ∫ ω, (drEps π ρ phat (X i ω) (A i ω) (rvec i ω)) ^ 2 ∂μ
        = ∫ ω, p (π (X i ω)) (X i ω)
            * (q (X i ω) - (ρ (π (X i ω)) (X i ω)) ^ 2)
            / (phat (π (X i ω)) (X i ω)) ^ 2 ∂μ := by
      calc ∫ ω, (drEps π ρ phat (X i ω) (A i ω) (rvec i ω)) ^ 2 ∂μ
          = ∫ ω, drInd π (X i ω) (A i ω) *
              ((1 / (phat (π (X i ω)) (X i ω)) ^ 2)
                  * (rvec i ω (π (X i ω))) ^ 2
                + (-2 * ρ (π (X i ω)) (X i ω)
                    / (phat (π (X i ω)) (X i ω)) ^ 2)
                  * rvec i ω (π (X i ω))
                + (ρ (π (X i ω)) (X i ω)) ^ 2
                  / (phat (π (X i ω)) (X i ω)) ^ 2) ∂μ :=
            w55_integral_congr (fun ω => w55_eps_sq_eq π ρ phat
              (X i ω) (A i ω) (rvec i ω))
        _ = ∫ ω, p (π (X i ω)) (X i ω) *
              ((1 / (phat (π (X i ω)) (X i ω)) ^ 2) * q (X i ω)
                + (-2 * ρ (π (X i ω)) (X i ω)
                    / (phat (π (X i ω)) (X i ω)) ^ 2)
                  * ρ (π (X i ω)) (X i ω)
                + (ρ (π (X i ω)) (X i ω)) ^ 2
                  / (phat (π (X i ω)) (X i ω)) ^ 2) ∂μ :=
            hmoment2 i (fun x => 1 / (phat (π x) x) ^ 2)
              (fun x => -2 * ρ (π x) x / (phat (π x) x) ^ 2)
              (fun x => (ρ (π x) x) ^ 2 / (phat (π x) x) ^ 2)
        _ = ∫ ω, p (π (X i ω)) (X i ω)
              * (q (X i ω) - (ρ (π (X i ω)) (X i ω)) ^ 2)
              / (phat (π (X i ω)) (X i ω)) ^ 2 ∂μ :=
            w55_integral_congr (fun ω => by ring)
    rw [← h1]
    exact hEpsSame i
  have hEY2 : ∀ i,
      ∫ ω, (drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω)) ^ 2 ∂μ
        = E0 + M2 + P0 := by
    intro i
    have hcorr2Int : Integrable (fun ω => drInd π (X i ω) (A i ω) *
        ((1 / (phat (π (X i ω)) (X i ω)) ^ 2)
            * (rvec i ω (π (X i ω))) ^ 2
          + (2 * ρhat (π (X i ω)) (X i ω) / phat (π (X i ω)) (X i ω)
            - 2 * ρhat (π (X i ω)) (X i ω)
              / (phat (π (X i ω)) (X i ω)) ^ 2)
            * rvec i ω (π (X i ω))
          + ((ρhat (π (X i ω)) (X i ω)) ^ 2
              / (phat (π (X i ω)) (X i ω)) ^ 2
            - 2 * (ρhat (π (X i ω)) (X i ω)) ^ 2
              / phat (π (X i ω)) (X i ω)))) μ := by
      apply w55_int_congr ((hIntY2 i).sub (hIntRhohat2 i))
      intro ω
      simp only [Pi.sub_apply]
      rw [w55_termS_sq_eq]
      ring
    calc ∫ ω, (drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω)) ^ 2 ∂μ
        = (∫ ω, (ρhat (π (X i ω)) (X i ω)) ^ 2 ∂μ)
          + ∫ ω, drInd π (X i ω) (A i ω) *
              ((1 / (phat (π (X i ω)) (X i ω)) ^ 2)
                  * (rvec i ω (π (X i ω))) ^ 2
                + (2 * ρhat (π (X i ω)) (X i ω)
                    / phat (π (X i ω)) (X i ω)
                  - 2 * ρhat (π (X i ω)) (X i ω)
                    / (phat (π (X i ω)) (X i ω)) ^ 2)
                  * rvec i ω (π (X i ω))
                + ((ρhat (π (X i ω)) (X i ω)) ^ 2
                    / (phat (π (X i ω)) (X i ω)) ^ 2
                  - 2 * (ρhat (π (X i ω)) (X i ω)) ^ 2
                    / phat (π (X i ω)) (X i ω))) ∂μ := by
          rw [w55_integral_congr (fun ω => w55_termS_sq_eq π ρhat phat
            (X i ω) (A i ω) (rvec i ω)),
            integral_add (hIntRhohat2 i) hcorr2Int]
      _ = (∫ ω, (ρhat (π (X i ω)) (X i ω)) ^ 2 ∂μ)
          + ∫ ω, p (π (X i ω)) (X i ω) *
              ((1 / (phat (π (X i ω)) (X i ω)) ^ 2) * q (X i ω)
                + (2 * ρhat (π (X i ω)) (X i ω)
                    / phat (π (X i ω)) (X i ω)
                  - 2 * ρhat (π (X i ω)) (X i ω)
                    / (phat (π (X i ω)) (X i ω)) ^ 2)
                  * ρ (π (X i ω)) (X i ω)
                + ((ρhat (π (X i ω)) (X i ω)) ^ 2
                    / (phat (π (X i ω)) (X i ω)) ^ 2
                  - 2 * (ρhat (π (X i ω)) (X i ω)) ^ 2
                    / phat (π (X i ω)) (X i ω))) ∂μ := by
          congr 1
          exact hmoment2 i (fun x => 1 / (phat (π x) x) ^ 2)
            (fun x => 2 * ρhat (π x) x / phat (π x) x
              - 2 * ρhat (π x) x / (phat (π x) x) ^ 2)
            (fun x => (ρhat (π x) x) ^ 2 / (phat (π x) x) ^ 2
              - 2 * (ρhat (π x) x) ^ 2 / phat (π x) x)
      _ = ∫ ω, (p (π (X i ω)) (X i ω)
              * (q (X i ω) - (ρ (π (X i ω)) (X i ω)) ^ 2)
              / (phat (π (X i ω)) (X i ω)) ^ 2
            + (drMeanFun π ρ ρhat p phat (X i ω)) ^ 2
            + drPenFun π ρ ρhat p phat (X i ω)) ∂μ := by
          rw [← integral_add (hIntRhohat2 i) (hIntPiece2 i)]
          exact w55_integral_congr (fun ω =>
            w55_ctx_id π ρ ρhat p phat q (X i ω) (hphatne (X i ω))
              (hpne (X i ω)))
      _ = (∫ ω, p (π (X i ω)) (X i ω)
              * (q (X i ω) - (ρ (π (X i ω)) (X i ω)) ^ 2)
              / (phat (π (X i ω)) (X i ω)) ^ 2 ∂μ)
          + (∫ ω, (drMeanFun π ρ ρhat p phat (X i ω)) ^ 2 ∂μ)
          + ∫ ω, drPenFun π ρ ρhat p phat (X i ω) ∂μ := by
          have hIntSum : Integrable (fun ω => p (π (X i ω)) (X i ω)
                * (q (X i ω) - (ρ (π (X i ω)) (X i ω)) ^ 2)
                / (phat (π (X i ω)) (X i ω)) ^ 2
              + (drMeanFun π ρ ρhat p phat (X i ω)) ^ 2) μ :=
            w55_int_congr ((hIntEpsPiece i).add (hIntMean2 i))
              (fun ω => by simp only [Pi.add_apply])
          rw [integral_add hIntSum (hIntPen i),
            integral_add (hIntEpsPiece i) (hIntMean2 i)]
      _ = E0 + M2 + P0 := by
          rw [hEpsPieceEq i]
          congr 1
          · congr 1
            exact hctx i (fun x => (drMeanFun π ρ ρhat p phat x) ^ 2)
              (hIntMean2 i) hIntMean2C
          · exact hctx i (drPenFun π ρ ρhat p phat) (hIntPen i) hIntPenC
  have hVarCtxEq : drVarCtx μ Xc (drMeanFun π ρ ρhat p phat)
      = M2 - c ^ 2 := by
    have h := w55_int_sq_sub (fun ω => drMeanFun π ρ ρhat p phat (Xc ω)) c
      hIntMeanC hIntMean2C
    unfold drVarCtx
    rw [← hc, ← hM2] at h
    rw [← hc, h]
    ring
  have hAvgInt : ∫ ω, (1 / (m : ℝ)) * ∑ i,
        drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω) ∂μ = c := by
    rw [integral_const_mul,
      integral_finsetSum Finset.univ (fun i _ => hIntY i),
      Finset.sum_congr rfl (fun i _ => hEY i)]
    simp [Finset.sum_const, Finset.card_univ]
    field_simp
  have hVarAvg : drVar μ (fun ω => (1 / (m : ℝ)) * ∑ i,
        drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω))
      = ∫ ω, ((1 / (m : ℝ)) * ∑ i,
          (drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω) - c)) ^ 2 ∂μ := by
    unfold drVar
    rw [hAvgInt]
    apply w55_integral_congr
    intro ω
    congr 1
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, Finset.card_univ]
    field_simp
  rw [hVarAvg, hVarCtxEq]
  rw [w55_avg_sq hm
    (fun i ω => drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω) - c)
    (E0 + M2 + P0 - c ^ 2)]
  · ring
  · intro i
    apply w55_int_congr
      (((hIntY2 i).sub ((hIntY i).const_mul (2 * c))).add
        (integrable_const (c ^ 2)))
    intro ω
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · intro i j
    apply w55_int_congr
      ((((hIntYY i j).sub ((hIntY i).const_mul c)).sub
        ((hIntY j).const_mul c)).add (integrable_const (c ^ 2)))
    intro ω
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · intro i j hij
    have hexp : ∫ ω, (drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω) - c)
          * (drTermS π ρhat phat (X j ω) (A j ω) (rvec j ω) - c) ∂μ
        = ∫ ω, (drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω)
              * drTermS π ρhat phat (X j ω) (A j ω) (rvec j ω)
            - c * drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω)
            - c * drTermS π ρhat phat (X j ω) (A j ω) (rvec j ω)
            + c ^ 2) ∂μ :=
      w55_integral_congr (fun ω => by ring)
    have hInt1 : Integrable (fun ω =>
        drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω)
          * drTermS π ρhat phat (X j ω) (A j ω) (rvec j ω)
        - c * drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω)) μ :=
      w55_int_congr ((hIntYY i j).sub ((hIntY i).const_mul c))
        (fun ω => by simp only [Pi.sub_apply])
    have hInt2 : Integrable (fun ω =>
        (drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω)
          * drTermS π ρhat phat (X j ω) (A j ω) (rvec j ω)
        - c * drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω))
        - c * drTermS π ρhat phat (X j ω) (A j ω) (rvec j ω)) μ :=
      w55_int_congr (hInt1.sub ((hIntY j).const_mul c))
        (fun ω => by simp only [Pi.sub_apply])
    rw [hexp, integral_add hInt2 (integrable_const (c ^ 2)),
      integral_sub hInt1 ((hIntY j).const_mul c),
      integral_sub (hIntYY i j) ((hIntY i).const_mul c),
      integral_const_mul, integral_const_mul]
    simp [hcross i j hij, hEY i, hEY j]
    ring
  · intro i
    show ∫ ω, (drTermS π ρhat phat (X i ω) (A i ω) (rvec i ω) - c) ^ 2 ∂μ
      = E0 + M2 + P0 - c ^ 2
    rw [w55_int_sq_sub _ c (hIntY i) (hIntY2 i), hEY2 i, hEY i]
    ring

end Sub.S9305
