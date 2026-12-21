import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9142

open scoped BigOperators Matrix

-- ============================================================================
-- Core Definitions (Qu and Li, arXiv:1605.07112)
-- ============================================================================

abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

def IsSmooth {N : ℕ} (β : ℝ) (f : Euc N → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x y : Euc N, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖

noncomputable def avgObj {n N : ℕ} (f : Fin n → Euc N → ℝ) (x : Euc N) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, f i x

def IsConsensusMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, (G.Adj i j → 0 < W i j) ∧ (i = j → 0 < W i j) ∧
    (¬ G.Adj i j ∧ i ≠ j → W i j = 0)) ∧
  (∀ j : Fin n, ∑ i : Fin n, W i j = 1) ∧
  (∀ i : Fin n, ∑ j : Fin n, W i j = 1)

noncomputable def frobNormSq {n N : ℕ} (X : Fin n → Euc N) : ℝ :=
  ∑ i : Fin n, ‖X i‖ ^ 2

noncomputable def frobNorm {n N : ℕ} (X : Fin n → Euc N) : ℝ :=
  Real.sqrt (frobNormSq X)

noncomputable def avgVec {n N : ℕ} (X : Fin n → Euc N) : Euc N :=
  (1 / (n : ℝ)) • ∑ i : Fin n, X i

noncomputable def gradMat {n N : ℕ} (f : Fin n → Euc N → ℝ) (X : Fin n → Euc N) :
    Fin n → Euc N :=
  fun i => gradient (f i) (X i)

noncomputable def algoStep {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (st : (Fin n → Euc N) × (Fin n → Euc N)) :
    (Fin n → Euc N) × (Fin n → Euc N) :=
  let xNext : Fin n → Euc N := fun i => (∑ j : Fin n, W i j • st.1 j) - η • st.2 i
  let sNext : Fin n → Euc N :=
    fun i => (∑ j : Fin n, W i j • st.2 j) + gradient (f i) (xNext i) - gradient (f i) (st.1 i)
  (xNext, sNext)

noncomputable def algoSeq {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) :
    ℕ → (Fin n → Euc N) × (Fin n → Euc N)
  | 0 => (x0, gradMat f x0)
  | t + 1 => algoStep f W η (algoSeq f W η x0 t)

noncomputable def xSeq {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) (t : ℕ) : Fin n → Euc N :=
  (algoSeq f W η x0 t).1

noncomputable def sSeq {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) (t : ℕ) : Fin n → Euc N :=
  (algoSeq f W η x0 t).2

noncomputable def xBar {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) (t : ℕ) : Euc N :=
  avgVec (xSeq f W η x0 t)

noncomputable def sBar {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) (t : ℕ) : Euc N :=
  avgVec (sSeq f W η x0 t)

noncomputable def gAvg {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) (t : ℕ) : Euc N :=
  avgVec (gradMat f (xSeq f W η x0 t))

noncomputable def hGrad {n N : ℕ} (f : Fin n → Euc N → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (x0 : Fin n → Euc N) (t : ℕ) : Euc N :=
  gradient (avgObj f) (xBar f W η x0 t)

def lamConst (α β η : ℝ) : ℝ :=
  max |1 - α * η| |1 - β * η|

def gMat (σ α β η : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => σ + β * η
    | 0, 1 => β * (η * β + 2)
    | 0, 2 => η * β ^ 2
    | 1, 0 => η
    | 1, 1 => σ
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => η * β
    | 2, 2 => lamConst α β η

noncomputable def specRad3 (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ : ℂ, ∃ v : Fin 3 → ℂ, v ≠ 0 ∧
    (M.map Complex.ofReal).mulVec v = μ • v ∧ r = ‖μ‖}

-- ============================================================================
-- Statements of Disputed Claims Rescued (Lemma 2, Lemma 7, Lemma 8)
-- ============================================================================

/-- Lemma 2 (lem:step_size) — strict 0 < σ matching paper's global σ ∈ (0, 1). -/
def claim_1 : Prop :=
  ∀ (σ α β : ℝ), 0 < σ → σ < 1 → 0 < α → α ≤ β →
    (∀ η : ℝ, 0 < η → η < 1 / β →
      specRad3 (gMat σ α β η) ≤
        max (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α))) ∧
    (let η0 := (α / β ^ 2) * ((1 - σ) / 6) ^ 2
     specRad3 (gMat σ α β η0) ≤ 1 - (1 / 2) * ((α / β) * ((1 - σ) / 6)) ^ 2 ∧
     1 - (1 / 2) * ((α / β) * ((1 - σ) / 6)) ^ 2 < 1)

/-- Lemma 7 (lem:ave) — includes doubly stochastic consensus matrix and convex β-smooth f_i. -/
def claim_2 : Prop :=
  ∀ (n N : ℕ) (_hn : 0 < n) (G : SimpleGraph (Fin n)) (_hconn : G.Connected)
    (W : Matrix (Fin n) (Fin n) ℝ) (_hW : IsConsensusMatrix G W)
    (β η : ℝ) (_hβ : 0 ≤ β)
    (f : Fin n → Euc N → ℝ)
    (_hcvx : ∀ i, ConvexOn ℝ Set.univ (f i))
    (_hsmooth : ∀ i, IsSmooth β (f i))
    (x0 : Fin n → Euc N) (t : ℕ),
    (sBar f W η x0 (t + 1) = sBar f W η x0 t + gAvg f W η x0 (t + 1) - gAvg f W η x0 t ∧
     sBar f W η x0 t + gAvg f W η x0 (t + 1) - gAvg f W η x0 t = gAvg f W η x0 (t + 1)) ∧
    (xBar f W η x0 (t + 1) = xBar f W η x0 t - η • sBar f W η x0 t ∧
     xBar f W η x0 t - η • sBar f W η x0 t = xBar f W η x0 t - η • gAvg f W η x0 t)

/-- Lemma 8 (lem:ineq_useful) — includes convexity alongside β-smoothness (Assumption 2). -/
def claim_3 : Prop :=
  ∀ (n N : ℕ) (_hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℝ)
    (β η : ℝ) (_hβ : 0 ≤ β)
    (f : Fin n → Euc N → ℝ)
    (_hcvx : ∀ i, ConvexOn ℝ Set.univ (f i))
    (_hsmooth : ∀ i, IsSmooth β (f i))
    (x0 : Fin n → Euc N),
    (∀ t : ℕ, 1 ≤ t →
      frobNorm (fun i => gradMat f (xSeq f W η x0 t) i - gradMat f (xSeq f W η x0 (t - 1)) i) ≤
        β * frobNorm (fun i => xSeq f W η x0 t i - xSeq f W η x0 (t - 1) i)) ∧
    (∀ t : ℕ, 1 ≤ t →
      ‖gAvg f W η x0 t - gAvg f W η x0 (t - 1)‖ ≤
        β * (1 / Real.sqrt (n : ℝ)) *
          frobNorm (fun i => xSeq f W η x0 t i - xSeq f W η x0 (t - 1) i)) ∧
    (∀ t : ℕ,
      ‖gAvg f W η x0 t - hGrad f W η x0 t‖ ≤
        β * (1 / Real.sqrt (n : ℝ)) *
          frobNorm (fun i => xSeq f W η x0 t i - xBar f W η x0 t))

-- ============================================================================
-- Helper Lemmas
-- ============================================================================

private lemma grad_avgObj {n N : ℕ} {f : Fin n → Euc N → ℝ}
    (hd : ∀ i, Differentiable ℝ (f i)) (x : Euc N) :
    gradient (avgObj f) x = avgVec (fun i => gradient (f i) x) := by
  have hsum : HasGradientAt (fun z => ∑ i : Fin n, f i z)
      (∑ i : Fin n, gradient (f i) x) x := by
    have hfd : HasFDerivAt (fun z => ∑ i : Fin n, f i z)
        (∑ i : Fin n, innerSL ℝ (gradient (f i) x)) x :=
      HasFDerivAt.fun_sum fun i _ => (hd i x).hasGradientAt.hasFDerivAt
    refine hfd.congr_fderiv ?_
    ext v
    simp [sum_apply, innerSL_apply_apply, sum_inner]
  have havg : HasGradientAt (avgObj f)
      ((1 / (n : ℝ)) • ∑ i : Fin n, gradient (f i) x) x := by
    have hfd := hsum.hasFDerivAt.const_mul (1 / (n : ℝ))
    refine hfd.congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply, real_inner_smul_left]
  exact havg.gradient

private def gPoly (σ α β η ζ : ℝ) : ℝ :=
  ((ζ - σ - β * η) * (ζ - σ) - η * β * (η * β + 2)) * (ζ - lamConst α β η) - η ^ 3 * β ^ 3

private lemma gMat_char_eq (σ α β η ζ : ℝ)
    (h1 : ζ > σ) (h2 : ζ > lamConst α β η)
    (hη : 0 < η) (hβ : 0 < β) (hp : gPoly σ α β η ζ = 0) :
    let w : Fin 3 → ℝ := fun i =>
      match i with
      | 0 => (ζ - σ) * (ζ - lamConst α β η) / (η ^ 2 * β)
      | 1 => (ζ - lamConst α β η) / (η * β)
      | 2 => 1
    (∀ i, 0 < w i) ∧ (gMat σ α β η).mulVec w = ζ • w := by
  set lam := lamConst α β η
  set w : Fin 3 → ℝ := fun i =>
    match i with
    | 0 => (ζ - σ) * (ζ - lam) / (η ^ 2 * β)
    | 1 => (ζ - lam) / (η * β)
    | 2 => 1
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · dsimp [w]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    · dsimp [w]; exact div_pos (by linarith) (by positivity)
    · dsimp [w]; norm_num
  · ext i
    fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gMat, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, w, lam]
      dsimp only [gPoly] at hp
      field_simp
      try linarith

private lemma gMat_specRad_exists {σ α β η : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (hη : 0 < η) :
    ∃ r : ℝ,
      max σ (lamConst α β η) < r ∧
      gPoly σ α β η r = 0 ∧
      (∀ μ : ℝ, r < μ → 0 < gPoly σ α β η μ) ∧
      specRad3 (gMat σ α β η) = r ∧
      ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ (gMat σ α β η).mulVec w = r • w := by
  set lam := lamConst α β η
  have hlam0 : 0 ≤ lam := le_trans (abs_nonneg _) (le_max_left _ _)
  set m := max σ lam
  set p := gPoly σ α β η
  have hp_cont : Continuous p := by
    unfold p gPoly
    fun_prop
  have hp_neg_at_m : p m < 0 := by
    unfold p gPoly
    by_cases h : σ ≤ lam
    · have hm : m = lam := max_eq_right h
      rw [hm]
      change ((lam - σ - β * η) * (lam - σ) - η * β * (η * β + 2)) * (lam - lam) - η ^ 3 * β ^ 3 < 0
      rw [sub_self, mul_zero, zero_sub]
      nlinarith [pow_pos hη 3, pow_pos hβ 3]
    · push_neg at h
      have hm : m = σ := max_eq_left h.le
      rw [hm]
      have hηβ_pos : 0 < η * β := mul_pos hη hβ
      have hf : (σ - σ - β * η) * (σ - σ) - η * β * (η * β + 2) < 0 := by nlinarith
      have hpos : 0 < σ - lam := sub_pos.mpr h
      nlinarith [pow_pos hη 3, pow_pos hβ 3]
  set p0 : ℝ → ℝ := fun ζ => (ζ - σ - β * η) * (ζ - σ) - η * β * (η * β + 2)
  set r0 : ℝ := σ + (β * η + Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) / 2
  have hdisc_pos : 0 < 5 * β ^ 2 * η ^ 2 + 8 * β * η := by positivity
  have hr0_gt : σ + β * η / 2 < r0 := by
    simp only [r0]; linarith [Real.sqrt_pos.mpr hdisc_pos]
  have hp0_r0 : p0 r0 = 0 := by
    have hsq : (Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) ^ 2 = 5 * β ^ 2 * η ^ 2 + 8 * β * η :=
      Real.sq_sqrt hdisc_pos.le
    dsimp only [p0, r0]; nlinarith
  have hp0_pos : ∀ ζ : ℝ, r0 < ζ → 0 < p0 ζ := by
    intro ζ hζ
    have hsq : (Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) ^ 2 = 5 * β ^ 2 * η ^ 2 + 8 * β * η :=
      Real.sq_sqrt hdisc_pos.le
    have : p0 ζ = (ζ - r0) * (ζ - (σ + (β * η - Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) / 2)) := by
      dsimp only [p0, r0]; nlinarith
    rw [this]
    refine mul_pos (by linarith) ?_
    dsimp only [r0] at hζ
    linarith [Real.sqrt_pos.mpr hdisc_pos]
  set M := max m r0
  have hp_at_M : p M < 0 := by
    dsimp only [p]
    by_cases h1 : r0 ≤ m
    · have : M = m := max_eq_left h1; rw [this]; exact hp_neg_at_m
    · push_neg at h1
      have : M = r0 := max_eq_right h1.le
      rw [this]
      change p0 r0 * (r0 - lam) - η ^ 3 * β ^ 3 < 0
      rw [hp0_r0, zero_mul, zero_sub]
      nlinarith [pow_pos hη 3, pow_pos hβ 3]
  have hp_strict : StrictMonoOn p (Set.Ici M) := by
    intro a ha b hb hab
    have hMa : M ≤ a := ha
    have hra : r0 ≤ a := (le_max_right m r0).trans hMa
    have hma : m ≤ a := (le_max_left m r0).trans hMa
    have hla : lam ≤ a := (le_max_right σ lam).trans hma
    have hp0_a : 0 ≤ p0 a := by
      by_cases h : a = r0
      · subst h; rw [hp0_r0]
      · exact (hp0_pos a (lt_of_le_of_ne hra (Ne.symm h))).le
    have hp0_lt : p0 a < p0 b := by
      dsimp only [p0]
      have hσa : σ ≤ a := (le_max_left σ lam).trans hma
      have h2 : 2 * a - 2 * σ - β * η > 0 := by
        have : σ + β * η / 2 < a := hr0_gt.trans_le hra
        linarith
      nlinarith
    change p0 a * (a - lam) - η ^ 3 * β ^ 3 < p0 b * (b - lam) - η ^ 3 * β ^ 3
    have hp0_b : 0 < p0 b := hp0_a.trans_lt hp0_lt
    have hsub_lt : a - lam < b - lam := by linarith
    have hsub_nn : 0 ≤ a - lam := by linarith
    nlinarith
  have hbig : ∃ R : ℝ, M < R ∧ 0 < p R := by
    set R := M + 1 + η * β + η ^ 2 * β ^ 2 + η ^ 3 * β ^ 3
    have hMR : M < R := by
      simp only [R]
      linarith [mul_pos hη hβ, mul_pos (sq_pos_of_pos hη) (sq_pos_of_pos hβ),
        mul_pos (pow_pos hη 3) (pow_pos hβ 3)]
    refine ⟨R, hMR, ?_⟩
    have hrR : r0 < R := (le_max_right m r0).trans_lt hMR
    have hlR : lam < R := (le_max_right σ lam).trans_lt ((le_max_left m r0).trans_lt hMR)
    have h1 : 1 ≤ R - lam := by
      have : lam ≤ M := (le_max_right σ lam).trans (le_max_left m r0)
      simp only [R]
      linarith [mul_pos hη hβ, mul_pos (sq_pos_of_pos hη) (sq_pos_of_pos hβ),
        mul_pos (pow_pos hη 3) (pow_pos hβ 3)]
    have hp0big : p0 R > η ^ 3 * β ^ 3 := by
      set t := η * β
      have ht : 0 < t := mul_pos hη hβ
      have hRσ : 1 + t + t ^ 2 + t ^ 3 ≤ R - σ := by
        have : σ ≤ M := (le_max_left σ lam).trans (le_max_left m r0)
        dsimp only [R, t]; linarith
      have hRσt : 1 + t ^ 2 + t ^ 3 ≤ R - σ - t := by linarith
      have hprod : (1 + t ^ 2 + t ^ 3) * (1 + t + t ^ 2 + t ^ 3) ≤ (R - σ - t) * (R - σ) :=
        mul_le_mul hRσt hRσ (by positivity) (by linarith [hRσt, show 0 ≤ 1 + t ^ 2 + t ^ 3 by positivity])
      have hgap : t ^ 3 < (1 + t ^ 2 + t ^ 3) * (1 + t + t ^ 2 + t ^ 3) - t * (t + 2) := by
        have hpos : 0 < 1 - t + t ^ 2 + 2 * t ^ 3 + 2 * t ^ 4 + 2 * t ^ 5 + t ^ 6 := by
          have : 0 < 1 - t + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
          positivity
        linarith
      change (R - σ - β * η) * (R - σ) - η * β * (η * β + 2) > η ^ 3 * β ^ 3
      have h1 : β * η = t := by ring
      have h2 : η ^ 3 * β ^ 3 = t ^ 3 := by ring
      rw [h1, h2]
      linarith
    change p0 R * (R - lam) - η ^ 3 * β ^ 3 > 0
    have hp0_nn : 0 ≤ p0 R := le_trans (by positivity) hp0big.le
    have hmul : p0 R * 1 ≤ p0 R * (R - lam) := mul_le_mul_of_nonneg_left h1 hp0_nn
    linarith [hp0big, hmul]
  obtain ⟨R, hMR, hpR⟩ := hbig
  have hivt := intermediate_value_Icc hMR.le hp_cont.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (p M) (p R) := ⟨hp_at_M.le, hpR.le⟩
  obtain ⟨r, ⟨hrM, hrR⟩, hpr⟩ := hivt h0_mem
  have hr_gt_m : m < r := by
    have : M < r := lt_of_le_of_ne hrM (fun heq => by rw [← heq] at hpr; linarith)
    exact (le_max_left m r0).trans_lt this
  have hp_pos_gt : ∀ μ : ℝ, r < μ → 0 < p μ := fun μ hμ => by
    rw [← hpr]
    exact hp_strict hrM (hrM.trans hμ.le) hμ
  obtain ⟨hw_pos, hGw⟩ := gMat_char_eq σ α β η r
    ((le_max_left σ lam).trans_lt hr_gt_m) ((le_max_right σ lam).trans_lt hr_gt_m)
    hη hβ hpr
  set w : Fin 3 → ℝ := fun i =>
    match i with
    | 0 => (r - σ) * (r - lam) / (η ^ 2 * β)
    | 1 => (r - lam) / (η * β)
    | 2 => 1
  have hr_pos : 0 < r := lt_of_le_of_lt (hσ.trans (le_max_left σ lam)) hr_gt_m
  have hG_nn : ∀ i j : Fin 3, 0 ≤ gMat σ α β η i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [gMat, Matrix.of_apply] <;> positivity
  have hspec_le : ∀ μ : ℂ, ∀ v : Fin 3 → ℂ, v ≠ 0 →
      ((gMat σ α β η).map Complex.ofReal).mulVec v = μ • v → ‖μ‖ ≤ r := by
    intro μ v hv heig
    have hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ _⟩
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖ / w i) hne
    set t := ‖v i0‖ / w i0
    have ht_pos : 0 < t := by
      by_contra hnot
      push_neg at hnot
      have ht0 : t = 0 := le_antisymm hnot (div_nonneg (norm_nonneg _) (hw_pos i0).le)
      apply hv; ext i
      have hi : ‖v i‖ / w i ≤ 0 := (hi0_max i (Finset.mem_univ _)).trans_eq ht0
      have hv0 : ‖v i‖ ≤ 0 := (div_le_iff₀ (hw_pos i)).mp hi |>.trans_eq (zero_mul _)
      exact norm_le_zero_iff.mp hv0
    have hrow_i0 := congr_fun heig i0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow_i0
    have hnorm_eq : ‖μ‖ * ‖v i0‖ =
        ‖∑ j : Fin 3, (gMat σ α β η i0 j : ℂ) * v j‖ := by
      rw [← norm_mul, ← hrow_i0]
    have hnorm_le : ‖∑ j : Fin 3, (gMat σ α β η i0 j : ℂ) * v j‖ ≤ t * (r * w i0) := by
      calc ‖∑ j : Fin 3, (gMat σ α β η i0 j : ℂ) * v j‖
          ≤ ∑ j : Fin 3, ‖(gMat σ α β η i0 j : ℂ) * v j‖ := norm_sum_le _ _
        _ = ∑ j : Fin 3, gMat σ α β η i0 j * ‖v j‖ :=
            Finset.sum_congr rfl fun j _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hG_nn i0 j)]
        _ ≤ ∑ j : Fin 3, gMat σ α β η i0 j * (t * w j) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              ((div_le_iff₀ (hw_pos j)).mp (hi0_max j (Finset.mem_univ _))) (hG_nn i0 j)
        _ = t * ∑ j : Fin 3, gMat σ α β η i0 j * w j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = t * (r * w i0) := by
            have := congr_fun hGw i0
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
            rw [this]
    have hvi0 : ‖v i0‖ = t * w i0 := by
      dsimp only [t]; field_simp [(hw_pos i0).ne']
    rw [hvi0] at hnorm_eq
    have htw_pos : 0 < t * w i0 := mul_pos ht_pos (hw_pos i0)
    nlinarith
  have hr_mem : r ∈ {s : ℝ | ∃ μ : ℂ, ∃ v : Fin 3 → ℂ, v ≠ 0 ∧
      ((gMat σ α β η).map Complex.ofReal).mulVec v = μ • v ∧ s = ‖μ‖} := by
    refine ⟨(r : ℂ), fun i => (w i : ℂ), ?_, ?_, ?_⟩
    · intro h0
      have := congr_fun h0 2
      simp [w] at this
    · ext i
      have hi := congr_fun hGw i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      exact_mod_cast hi
    · rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hspec_eq : specRad3 (gMat σ α β η) = r := by
    refine le_antisymm ?_ (le_csSup ⟨r, ?_⟩ hr_mem)
    · refine csSup_le ⟨r, hr_mem⟩ ?_
      rintro s ⟨μ, v, hv, heig, rfl⟩
      exact hspec_le μ v hv heig
    · rintro s ⟨μ, v, hv, heig, rfl⟩
      exact hspec_le μ v hv heig
  exact ⟨r, hr_gt_m, hpr, hp_pos_gt, hspec_eq, w, hw_pos, hGw⟩

-- ============================================================================
-- Proofs
-- ============================================================================

-- Proof of Lemma 2 (lem:step_size)
theorem prove_claim_1 : claim_1 := by
  intro σ α β hσ0 hσ1 hα hαβ
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hbound : ∀ η : ℝ, 0 < η → η < 1 / β →
      specRad3 (gMat σ α β η) ≤
        max (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α)) := by
    intro η hη0 hη1
    have hηβ : η * β < 1 := by
      have := mul_lt_mul_of_pos_right hη1 hβ; field_simp at this; linarith
    have hlam : lamConst α β η = 1 - α * η := by
      unfold lamConst
      have h1 : 0 ≤ 1 - β * η := by linarith
      have h2 : 1 - β * η ≤ 1 - α * η := by nlinarith
      rw [abs_of_nonneg (h1.trans h2), abs_of_nonneg h1]
      exact max_eq_left h2
    obtain ⟨r, _, hpr, _, hspec_eq, _⟩ := gMat_specRad_exists (α := α) hσ0.le hβ hη0
    rw [hspec_eq]
    set ζStar := max (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α))
    by_contra hgt
    push_neg at hgt
    have hp0_ge : ((ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2)) ≥
        (ζStar - σ - 3 * Real.sqrt (η * β)) ^ 2 := by
      have hsqrt_pos : 0 < Real.sqrt (η * β) := Real.sqrt_pos.mpr (mul_pos hη0 hβ)
      have hsq : (Real.sqrt (η * β)) ^ 2 = η * β := Real.sq_sqrt (mul_pos hη0 hβ).le
      have hroot : β * η + Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η) ≤ 6 * Real.sqrt (η * β) := by
        have h1 : β * η ≤ Real.sqrt (η * β) := by nlinarith
        have h2 : Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η) ≤ 5 * Real.sqrt (η * β) := by
          calc Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)
              ≤ Real.sqrt (25 * (η * β)) := Real.sqrt_le_sqrt (by nlinarith)
            _ = 5 * Real.sqrt (η * β) := by
                rw [show (25 : ℝ) * (η * β) = 5 ^ 2 * (η * β) by ring,
                  Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        linarith
      have hratio : 1 ≤ Real.sqrt (β / α) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        simpa using (one_le_div hα).mpr hαβ
      have hζ_gt : σ + 3 * Real.sqrt (η * β) < ζStar := by
        have := le_max_right (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α))
        nlinarith
      set d := 3 * Real.sqrt (η * β)
      have hdisc_pos : 0 ≤ 5 * β ^ 2 * η ^ 2 + 8 * β * η := by positivity
      have hs1 : Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η) ^ 2 = 5 * β ^ 2 * η ^ 2 + 8 * β * η :=
        Real.sq_sqrt hdisc_pos
      have hfac : ∀ z : ℝ, (z - σ - β * η) * (z - σ) - η * β * (η * β + 2) =
          (z - (σ + (β * η + Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) / 2)) *
          (z - (σ + (β * η - Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) / 2)) := by
        intro z; nlinarith
      rw [hfac ζStar]
      have hf1 : ζStar - σ - d ≤
          ζStar - (σ + (β * η + Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) / 2) := by
        dsimp only [d]; linarith
      have hf2 : ζStar - σ - d ≤
          ζStar - (σ + (β * η - Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η)) / 2) := by
        have hnn_s : 0 ≤ Real.sqrt (5 * β ^ 2 * η ^ 2 + 8 * β * η) := Real.sqrt_nonneg _
        dsimp only [d]; linarith
      nlinarith
    have hdiff_ge : 2 * Real.sqrt (η * β) * Real.sqrt (β / α) ≤
        ζStar - σ - 3 * Real.sqrt (η * β) := by
      have h1 := le_max_right (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α))
      have hratio : 1 ≤ Real.sqrt (β / α) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        simpa using (one_le_div hα).mpr hαβ
      nlinarith [Real.sqrt_nonneg (η * β)]
    have hlam_diff : α * η / 2 ≤ ζStar - lamConst α β η := by
      rw [hlam]
      have := le_max_left (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α))
      linarith
    have hsq_ge : 4 * η * β ^ 2 / α ≤ (ζStar - σ - 3 * Real.sqrt (η * β)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hdiff_ge 2
      have h2 : (2 * Real.sqrt (η * β) * Real.sqrt (β / α)) ^ 2 = 4 * η * β ^ 2 / α := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hη0 hβ).le, Real.sq_sqrt (by positivity)]
        field_simp; ring
      linarith
    have hpoly_nn : 0 ≤ gPoly σ α β η ζStar := by
      unfold gPoly
      have hp0_star : 4 * η * β ^ 2 / α ≤
          (ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2) :=
        hsq_ge.trans hp0_ge
      have hprod : 2 * η ^ 2 * β ^ 2 ≤
          ((ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2)) *
          (ζStar - lamConst α β η) := by
        calc 2 * η ^ 2 * β ^ 2 = (4 * η * β ^ 2 / α) * (α * η / 2) := by field_simp; ring
          _ ≤ ((ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2)) *
              (ζStar - lamConst α β η) :=
              mul_le_mul hp0_star hlam_diff (by positivity) (le_trans (by positivity) hp0_star)
      have hη3 : η ^ 3 * β ^ 3 ≤ 2 * η ^ 2 * β ^ 2 := by nlinarith [sq_nonneg (η * β)]
      linarith
    have hinc : gPoly σ α β η ζStar < gPoly σ α β η r := by
      have hratio : 1 ≤ Real.sqrt (β / α) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        simpa using (one_le_div hα).mpr hαβ
      have hζ_gt : σ + 3 * Real.sqrt (η * β) < ζStar := by
        have := le_max_right (1 - α * η / 2) (σ + 5 * Real.sqrt (η * β) * Real.sqrt (β / α))
        nlinarith [Real.sqrt_pos.mpr (mul_pos hη0 hβ)]
      have hsqrt_pos : 0 < Real.sqrt (η * β) := Real.sqrt_pos.mpr (mul_pos hη0 hβ)
      have hsq_ηβ : Real.sqrt (η * β) ^ 2 = η * β := Real.sq_sqrt (mul_pos hη0 hβ).le
      have hp0_star_pos : 0 < (ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2) :=
        lt_of_lt_of_le (by positivity) (hsq_ge.trans hp0_ge)
      have hp0_inc : (ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2) <
          (r - σ - β * η) * (r - σ) - η * β * (η * β + 2) := by
        have : β * η ≤ Real.sqrt (η * β) := by nlinarith
        nlinarith
      have hprod_inc : ((ζStar - σ - β * η) * (ζStar - σ) - η * β * (η * β + 2)) *
            (ζStar - lamConst α β η) <
          ((r - σ - β * η) * (r - σ) - η * β * (η * β + 2)) * (r - lamConst α β η) :=
        mul_lt_mul hp0_inc (by linarith : ζStar - lamConst α β η ≤ r - lamConst α β η)
          (lt_of_lt_of_le (by positivity) hlam_diff)
          (lt_trans hp0_star_pos hp0_inc).le
      dsimp only [gPoly]
      linarith only [hprod_inc]
    linarith
  refine ⟨hbound, ?_⟩
  set η0 := (α / β ^ 2) * ((1 - σ) / 6) ^ 2
  have hη0_pos : 0 < η0 := by positivity
  have hη0_lt : η0 < 1 / β := by
    have : η0 * β < 1 := by
      dsimp only [η0]
      have h1 : α / β ≤ 1 := (div_le_one hβ).mpr hαβ
      have h2 : ((1 - σ) / 6) ^ 2 < 1 := by nlinarith
      have : (α / β ^ 2) * ((1 - σ) / 6) ^ 2 * β = (α / β) * ((1 - σ) / 6) ^ 2 := by
        field_simp
      rw [this]; nlinarith
    rw [lt_div_iff₀ hβ]; exact this
  have h1 := hbound η0 hη0_pos hη0_lt
  have hterm1 : 1 - α * η0 / 2 = 1 - (1 / 2) * ((α / β) * ((1 - σ) / 6)) ^ 2 := by
    dsimp only [η0]; field_simp
  have hterm2 : σ + 5 * Real.sqrt (η0 * β) * Real.sqrt (β / α) = σ + 5 * ((1 - σ) / 6) := by
    have : Real.sqrt (η0 * β) * Real.sqrt (β / α) = (1 - σ) / 6 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hsimp : η0 * β * (β / α) = ((1 - σ) / 6) ^ 2 := by
        dsimp only [η0]; field_simp
      rw [hsimp, Real.sqrt_sq (by linarith)]
    linarith
  rw [hterm1, hterm2] at h1
  have hmax_eq : max (1 - (1 / 2) * ((α / β) * ((1 - σ) / 6)) ^ 2) (σ + 5 * ((1 - σ) / 6)) =
      1 - (1 / 2) * ((α / β) * ((1 - σ) / 6)) ^ 2 := by
    refine max_eq_left ?_
    have hαβ1 : α / β ≤ 1 := (div_le_one hβ).mpr hαβ
    have hsq1 : ((α / β) * ((1 - σ) / 6)) ^ 2 ≤ ((1 - σ) / 6) ^ 2 := by
      have : (α / β) * ((1 - σ) / 6) ≤ (1 - σ) / 6 := by nlinarith
      exact pow_le_pow_left₀ (by positivity) this 2
    nlinarith
  rw [hmax_eq] at h1
  exact ⟨h1, by
    have : 0 < (1 / 2 : ℝ) * ((α / β) * ((1 - σ) / 6)) ^ 2 := by positivity
    linarith⟩

-- Proof of Lemma 7 (lem:ave)
theorem prove_claim_2 : claim_2 := by
  intro n N _hn _G _hconn W hW _β η _hβ f _hcvx _hsmooth x0
  have hcol := hW.2.1
  have hbar_step : ∀ (Y : Fin n → Euc N), avgVec (fun i => ∑ j, W i j • Y j) = avgVec Y := by
    intro Y
    unfold avgVec
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, hcol j, one_smul]
  have hs_step : ∀ t : ℕ,
      sBar f W η x0 (t + 1) = sBar f W η x0 t + gAvg f W η x0 (t + 1) - gAvg f W η x0 t := by
    intro t
    unfold sBar gAvg avgVec
    change (1 / (n : ℝ)) • ∑ i : Fin n,
        ((∑ j : Fin n, W i j • sSeq f W η x0 t j) +
          gradMat f (xSeq f W η x0 (t + 1)) i - gradMat f (xSeq f W η x0 t) i) = _
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub, smul_add]
    have h1 := hbar_step (sSeq f W η x0 t)
    unfold avgVec at h1
    rw [h1]
  have hs_eq : ∀ t : ℕ, sBar f W η x0 t = gAvg f W η x0 t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [hs_step t, ih]
      abel
  have hx_step : ∀ t : ℕ, xBar f W η x0 (t + 1) = xBar f W η x0 t - η • sBar f W η x0 t := by
    intro t
    unfold xBar sBar avgVec
    change (1 / (n : ℝ)) • ∑ i : Fin n,
        ((∑ j : Fin n, W i j • xSeq f W η x0 t j) - η • sSeq f W η x0 t i) = _
    simp_rw [Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]
    have h1 := hbar_step (xSeq f W η x0 t)
    unfold avgVec at h1
    rw [h1, smul_comm]
  intro t
  refine ⟨⟨hs_step t, ?_⟩, ⟨hx_step t, ?_⟩⟩
  · rw [hs_eq t]; abel
  · rw [hs_eq t]

-- Proof of Lemma 8 (lem:ineq_useful)
theorem prove_claim_3 : claim_3 := by
  intro n N hn W β η hβ f _hcvx hsmooth x0
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hpos
  have havg_lip : ∀ (X Y : Fin n → Euc N),
      ‖avgVec (gradMat f X) - avgVec (gradMat f Y)‖ ≤
        β * (1 / Real.sqrt (n : ℝ)) * frobNorm (fun i => X i - Y i) := by
    intro X Y
    unfold avgVec gradMat
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    have h1 : ‖∑ i : Fin n, (gradient (f i) (X i) - gradient (f i) (Y i))‖ ≤
        ∑ i : Fin n, β * ‖X i - Y i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hsmooth i).2 (X i) (Y i))
    have hcs : (∑ i : Fin n, ‖X i - Y i‖) ^ 2 ≤ (n : ℝ) * frobNormSq (fun i => X i - Y i) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => ‖X i - Y i‖)
      simpa [Finset.sum_const, nsmul_eq_mul, frobNormSq] using h
    have h2 : ∑ i : Fin n, ‖X i - Y i‖ ≤ Real.sqrt (n : ℝ) * frobNorm (fun i => X i - Y i) := by
      calc ∑ i : Fin n, ‖X i - Y i‖
          = Real.sqrt ((∑ i : Fin n, ‖X i - Y i‖) ^ 2) :=
            (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm
        _ ≤ Real.sqrt ((n : ℝ) * frobNormSq (fun i => X i - Y i)) := Real.sqrt_le_sqrt hcs
        _ = Real.sqrt (n : ℝ) * frobNorm (fun i => X i - Y i) :=
            Real.sqrt_mul (Nat.cast_nonneg n) _
    calc (1 / (n : ℝ)) * ‖∑ i : Fin n, (gradient (f i) (X i) - gradient (f i) (Y i))‖
        ≤ (1 / (n : ℝ)) * (β * ∑ i : Fin n, ‖X i - Y i‖) := by
          rw [Finset.mul_sum]; gcongr
      _ ≤ (1 / (n : ℝ)) * (β * (Real.sqrt (n : ℝ) * frobNorm (fun i => X i - Y i))) := by gcongr
      _ = β * (1 / Real.sqrt (n : ℝ)) * frobNorm (fun i => X i - Y i) := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hpos.le
          have hne : Real.sqrt (n : ℝ) ≠ 0 := hsq_pos.ne'
          field_simp
          rw [sq, hsq]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    have hsq : frobNormSq (fun i => gradMat f (xSeq f W η x0 t) i -
        gradMat f (xSeq f W η x0 (t - 1)) i) ≤
        β ^ 2 * frobNormSq (fun i => xSeq f W η x0 t i - xSeq f W η x0 (t - 1) i) := by
      unfold frobNormSq gradMat
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := (hsmooth i).2 (xSeq f W η x0 t i) (xSeq f W η x0 (t - 1) i)
      have := pow_le_pow_left₀ (norm_nonneg _) h 2
      rwa [mul_pow] at this
    calc frobNorm _ = Real.sqrt (frobNormSq _) := rfl
      _ ≤ Real.sqrt (β ^ 2 * frobNormSq _) := Real.sqrt_le_sqrt hsq
      _ = β * frobNorm _ := by rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]; rfl
  · intro t _
    exact havg_lip (xSeq f W η x0 t) (xSeq f W η x0 (t - 1))
  · intro t
    unfold gAvg hGrad
    rw [grad_avgObj (fun i => (hsmooth i).1) (xBar f W η x0 t)]
    exact havg_lip (xSeq f W η x0 t) (fun _ => xBar f W η x0 t)

end Audit.A9142
