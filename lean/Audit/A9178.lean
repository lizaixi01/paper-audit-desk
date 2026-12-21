import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9178

-- AUTO-BUNDLED BY scripts/lean_bundle.py (chunks=5, max_chunk=742, total_lines=2704)

-- === MODULE: M00_Defs.lean ===
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Classical

-- Basic analysis and measure helpers

lemma cont_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contOn_sum {α ι : Type*} [TopologicalSpace α] {u : Set α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) u) : ContinuousOn (fun a => ∑ i ∈ s, f i a) u := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma meas_sum {α ι : Type*} [MeasurableSpace α] (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) : Measurable (fun a => ∑ i ∈ s, f i a) :=
  Finset.measurable_sum s hf

lemma hd_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ} {u : Set ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivWithinAt (f i) (f' i) u t) :
    HasDerivWithinAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) u t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivWithinAt_const t u (0 : ℝ)
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma mem_nhdsWithin_Ici_of_Ioi {t : ℝ} {s : Set ℝ}
    (h0 : t ∈ s) (hi : s ∈ nhdsWithin t (Set.Ioi t)) : s ∈ nhdsWithin t (Set.Ici t) := by
  have heq : Set.Ici t = {t} ∪ Set.Ioi t := by ext x; simp [le_iff_eq_or_lt, eq_comm]
  rw [heq, nhdsWithin_union, nhdsWithin_singleton]
  exact Filter.mem_sup.mpr ⟨h0, hi⟩

lemma real_not_countable_Ioo {a b : ℝ} (h : a < b) : ¬ (Set.Ioo a b).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real h, not_le]
  exact Cardinal.aleph0_lt_continuum

-- Core Euclidean vector and ReLU neural network definitions

noncomputable def vecDot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, x k * y k

noncomputable def vecNormSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, (x k) ^ 2

noncomputable def vecNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (vecNormSq x)

def relu (z : ℝ) : ℝ := max z 0

noncomputable def reluInd (z : ℝ) : ℝ := if 0 ≤ z then 1 else 0

noncomputable def nnPred {d m : ℕ} (W : Fin m → Fin d → ℝ) (a : Fin m → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a r * relu (vecDot (W r) x)

noncomputable def lossVal {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W : Fin m → Fin d → ℝ) (a : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, (nnPred W a (x i) - y i) ^ 2

noncomputable def gradW {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (a : Fin m → ℝ) (W : Fin m → Fin d → ℝ) (r : Fin m) : Fin d → ℝ :=
  fun k => (Real.sqrt (m : ℝ))⁻¹ *
    ∑ i : Fin n, (nnPred W a (x i) - y i) * a r * x i k * reluInd (vecDot (W r) (x i))

noncomputable def gradA {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W : Fin m → Fin d → ℝ) (a : Fin m → ℝ) (r : Fin m) : ℝ :=
  (Real.sqrt (m : ℝ))⁻¹ * ∑ i : Fin n, (nnPred W a (x i) - y i) * relu (vecDot (W r) (x i))

-- Random weight distributions: w_r ~ N(0, I_d), a_r ~ Unif{-1, 1}, i.i.d.

noncomputable def stdGauss (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 1)

noncomputable def wInitLaw (m d : ℕ) : Measure (Fin m → Fin d → ℝ) :=
  Measure.pi (fun _ : Fin m => stdGauss d)

noncomputable def rademacherLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)

noncomputable def aInitLaw (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => rademacherLaw)

noncomputable def initLaw (m d : ℕ) : Measure ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) :=
  (wInitLaw m d).prod (aInitLaw m)

-- Gram matrices, operator norm, and minimum eigenvalue

noncomputable def gramInf {n d : ℕ} (x : Fin n → Fin d → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ w, vecDot (x i) (x j) *
    (if 0 ≤ vecDot w (x i) ∧ 0 ≤ vecDot w (x j) then (1 : ℝ) else 0) ∂(stdGauss d)

noncomputable def gramMat {n d m : ℕ} (x : Fin n → Fin d → ℝ)
    (W : Fin m → Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (m : ℝ)⁻¹ * vecDot (x i) (x j) *
    ∑ r : Fin m, if 0 ≤ vecDot (W r) (x i) ∧ 0 ≤ vecDot (W r) (x j) then (1 : ℝ) else 0

noncomputable def gramMatJoint {n d m : ℕ} (x : Fin n → Fin d → ℝ)
    (W : Fin m → Fin d → ℝ) (a : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (m : ℝ)⁻¹ * vecDot (x i) (x j) *
    ∑ r : Fin m, (a r) ^ 2 *
      (if 0 ≤ vecDot (W r) (x i) ∧ 0 ≤ vecDot (W r) (x j) then (1 : ℝ) else 0)

-- Printed output-layer Gram formula (Eq. eqn:G_matrix, unsummed with neuron index r free)
noncomputable def gramMatGPrinted {n d m : ℕ} (x : Fin n → Fin d → ℝ)
    (W : Fin m → Fin d → ℝ) (r : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (m : ℝ)⁻¹ * relu (vecDot (W r) (x i)) * relu (vecDot (W r) (x j))

noncomputable def matOpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup { q : ℝ | ∃ v : Fin n → ℝ, vecNormSq v = 1 ∧ q = vecNorm (A.mulVec v) }

noncomputable def minEig {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { q : ℝ | ∃ v : Fin n → ℝ, vecNormSq v = 1 ∧ q = dotProduct v (H.mulVec v) }

-- Joint gradient flow trajectories

def IsGFJointTrans {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W0 : Fin m → Fin d → ℝ) (a0 : Fin m → ℝ)
    (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ) : Prop :=
  W 0 = W0 ∧ a 0 = a0 ∧
  ∀ t : ℝ, 0 ≤ t → ∀ r : Fin m,
    HasDerivWithinAt (fun s => W s r) (fun k => -gradW x y (a t) (W t) r k) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s => a s r) (-gradA x y (W t) (a t) r) (Set.Ici 0) t

-- Verbatim printed joint-training ODE from two_layer_regression.tex line 193:
-- dw_r(t)/dt = -dL/dw_r(t) AND dw_r(t)/dt = -dL/da_r(t) (repeats dw_r/dt on RHS equation).
-- Continuity of a is the minimal trajectory regularity condition (not changing the ODE itself).
def IsGFJointTransPrinted {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W0 : Fin m → Fin d → ℝ) (a0 : Fin m → ℝ)
    (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ) : Prop :=
  W 0 = W0 ∧ a 0 = a0 ∧
  (∀ r : Fin m, ContinuousOn (fun s => a s r) (Set.Ici 0)) ∧
  ∀ t : ℝ, 0 ≤ t → ∀ r : Fin m,
    HasDerivWithinAt (fun s => W s r) (fun k => -gradW x y (a t) (W t) r k) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s => W s r) (fun _ => -gradA x y (W t) (a t) r) (Set.Ici 0) t

-- Radii in Appendix A (simultaneous_trainig.tex line 55)

noncomputable def jointRw (n : ℕ) (lam0 δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * lam0 * δ / (32 * (n : ℝ) ^ 2)

noncomputable def jointRa (n : ℕ) (lam0 : ℝ) : ℝ :=
  lam0 / (16 * (n : ℝ) ^ 2)

noncomputable def jointRwPrime (n m : ℕ) (lam0 : ℝ) (y u0 : Fin n → ℝ) : ℝ :=
  4 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - u0 i) / (Real.sqrt (m : ℝ) * lam0)

noncomputable def jointRaPrime (n m : ℕ) (lam0 δ : ℝ) (y u0 : Fin n → ℝ) : ℝ :=
  8 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - u0 i) *
    Real.sqrt (Real.log ((m * n : ℝ) / δ)) / (Real.sqrt (m : ℝ) * lam0)

-- ============================================================================
-- Statements of the 7 disputed claims (faithful as-printed formalisations)
-- ============================================================================

-- claim_1 (Theorem 3.1, thm:least_eigen): as printed, WITHOUT unprinted x_i ≠ 0 hypothesis.
-- Refuted at n = 1, d = 1, x_1 = 0 (non-parallel condition holds vacuously, minEig = 0).
def claim_1 : Prop :=
  ∀ (n d : ℕ) (x : Fin n → Fin d → ℝ),
    0 < n → 0 < d →
    (∀ i j : Fin n, i ≠ j → ∀ c : ℝ, x i ≠ c • x j) →
    0 < minEig (gramInf x)

-- claim_2 (Lemma 3.2, lem:close_to_init_small_perturbation): as printed, WITHOUT unprinted
-- minEig(H(0)) >= 3*lam0/4 precondition on the second conclusion minEig(H) > lam0/2.
-- Refuted at n = 1, d = 1, m = 1, x = 1, delta = 1/4, W' = W0.
def claim_2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (δ : ℝ),
    0 < n → 0 < d → 0 < m → 0 < δ → δ ≤ 1 →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    0 < minEig (gramInf x) →
    let R := c * δ * minEig (gramInf x) / (n : ℝ) ^ 2
    (wInitLaw m d).real { W0 |
      ∀ W' : Fin m → Fin d → ℝ,
        (∀ r : Fin m, vecNorm (fun k => W0 r k - W' r k) ≤ R) →
        matOpNorm (gramMat x W' - gramMat x W0) < minEig (gramInf x) / 4 ∧
        minEig (gramMat x W') > minEig (gramInf x) / 2 } ≥ 1 - δ

-- claim_3 (Theorem 3.3, thm:main_gf_joint): preserves verbatim printed ODE
-- IsGFJointTransPrinted (repeating dw_r/dt = -dL/da_r).
def claim_3 : Prop :=
  ∀ C : ℝ, 0 ≤ C →
  ∃ c : ℝ, 0 < c ∧
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (δ : ℝ),
    0 < n → 0 < d → 0 < m → 0 < δ → δ ≤ 1 / 2 →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    (∀ i : Fin n, |y i| ≤ C) →
    0 < minEig (gramInf x) →
    (m : ℝ) ≥ c * (n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ) / ((minEig (gramInf x)) ^ 4 * δ ^ 3) →
    (initLaw m d).real { p | ∀ (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ),
      IsGFJointTransPrinted x y p.1 p.2 W a →
      ∀ t : ℝ, 0 ≤ t →
        vecNormSq (fun i => nnPred (W t) (a t) (x i) - y i) ≤
          Real.exp (-(minEig (gramInf x)) * t) *
            vecNormSq (fun i => nnPred p.1 p.2 (x i) - y i) } ≥ 1 - δ

-- claim_4 (Lemma A.2, lem:joint_linear_converge): preserves verbatim printed ODE
-- IsGFJointTransPrinted; output-layer Gram formula is preserved unsummed in gramMatGPrinted.
def claim_4 : Prop :=
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W0 : Fin m → Fin d → ℝ) (a0 : Fin m → ℝ)
    (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ) (t : ℝ),
    0 < n → 0 < d → 0 < m → 0 ≤ t →
    0 < minEig (gramInf x) →
    IsGFJointTransPrinted x y W0 a0 W a →
    (∀ s : ℝ, 0 ≤ s → s ≤ t → minEig (gramMatJoint x (W s) (a s)) ≥ minEig (gramInf x) / 2) →
    vecNormSq (fun i => y i - nnPred (W t) (a t) (x i)) ≤
      Real.exp (-(minEig (gramInf x)) * t) * vecNormSq (fun i => y i - nnPred W0 a0 (x i))

-- claim_5 (Lemma A.4, lem:perturb_w): preserves verbatim printed ODE IsGFJointTransPrinted.
def claim_5 : Prop :=
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W0 : Fin m → Fin d → ℝ) (a0 : Fin m → ℝ)
    (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ) (t : ℝ),
    0 < n → 0 < d → 0 < m → 0 ≤ t →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    (∀ r : Fin m, a0 r = -1 ∨ a0 r = 1) →
    0 < minEig (gramInf x) →
    IsGFJointTransPrinted x y W0 a0 W a →
    let lam0 := minEig (gramInf x)
    (∀ s : ℝ, 0 ≤ s → s ≤ t → minEig (gramMatJoint x (W s) (a s)) ≥ lam0 / 2) →
    (∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ r : Fin m, |a s r - a0 r| ≤ jointRa n lam0) →
    ∀ r : Fin m,
      vecNorm (fun k => W t r k - W0 r k) ≤
        jointRwPrime n m lam0 y (fun i => nnPred W0 a0 (x i))

-- claim_6 (Lemma A.5, lem:perturb_a): as printed, preserving |a(t) - a_r(0)| <= R'_a
-- (missing subscript r on a(t), modeled as unbound index j : Fin m) and randomizing the full
-- initialization (W0, a0) ~ initLaw m d for fixed data (x, y).
def claim_6 : Prop :=
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (δ : ℝ),
    0 < n → 0 < d → 0 < m → 0 < δ → δ ≤ 1 / 2 →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    0 < minEig (gramInf x) →
    let lam0 := minEig (gramInf x)
    (initLaw m d).real { p |
      ∀ (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ) (t : ℝ),
        0 ≤ t →
        IsGFJointTrans x y p.1 p.2 W a →
        (∀ s : ℝ, 0 ≤ s → s ≤ t → minEig (gramMatJoint x (W s) (a s)) ≥ lam0 / 2) →
        (∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ r : Fin m,
          vecNorm (fun k => W s r k - p.1 r k) ≤ jointRw n lam0 δ) →
        ∀ j : Fin m, ∀ r : Fin m,
          |a t j - p.2 r| ≤ jointRaPrime n m lam0 δ y (fun i => nnPred p.1 p.2 (x i)) } ≥ 1 - δ

-- claim_7 (Lemma A.6, lem:joint_continuous_induction): probabilistic initialization context
-- WITHOUT the three unprinted deterministic premises (H(0) >= 3*lam0/4, stability ball,
-- and max inner-product bound 3*sqrt(log(mn/delta))).
def claim_7 : Prop :=
  ∀ (n d m : ℕ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (δ : ℝ),
    0 < n → 0 < d → 0 < m → 0 < δ → δ ≤ 1 / 2 →
    (∀ i : Fin n, vecNormSq (x i) = 1) →
    0 < minEig (gramInf x) →
    let lam0 := minEig (gramInf x)
    (initLaw m d).real { p |
      ∀ (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ),
        let u0 := fun i => nnPred p.1 p.2 (x i)
        IsGFJointTrans x y p.1 p.2 W a →
        jointRwPrime n m lam0 y u0 < jointRw n lam0 δ →
        jointRaPrime n m lam0 δ y u0 < jointRa n lam0 →
        ∀ t : ℝ, 0 ≤ t →
          minEig (gramMatJoint x (W t) (a t)) ≥ lam0 / 2 ∧
          (∀ r : Fin m, vecNorm (fun k => W t r k - p.1 r k) ≤ jointRwPrime n m lam0 y u0) ∧
          (∀ r : Fin m, |a t r - p.2 r| ≤ jointRaPrime n m lam0 δ y u0) ∧
          vecNormSq (fun i => y i - nnPred (W t) (a t) (x i)) ≤
            Real.exp (-lam0 * t) * vecNormSq (fun i => y i - u0 i) } ≥ 1 - δ

-- === MODULE: M01_Helpers.lean ===
-- Euclidean vector and ReLU helpers

lemma vecDot_comm {d : ℕ} (x y : Fin d → ℝ) : vecDot x y = vecDot y x := by
  unfold vecDot
  exact Finset.sum_congr rfl fun k _ => mul_comm (x k) (y k)

lemma vecDot_self {d : ℕ} (x : Fin d → ℝ) : vecDot x x = vecNormSq x := by
  unfold vecDot vecNormSq
  exact Finset.sum_congr rfl fun k _ => (sq (x k)).symm

lemma vecNormSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun k _ => sq_nonneg (x k)

lemma vecNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ vecNorm x :=
  Real.sqrt_nonneg _

lemma vecNorm_sq {d : ℕ} (x : Fin d → ℝ) : (vecNorm x) ^ 2 = vecNormSq x :=
  Real.sq_sqrt (vecNormSq_nonneg x)

lemma vecDot_sq_le {d : ℕ} (x y : Fin d → ℝ) :
    (vecDot x y) ^ 2 ≤ vecNormSq x * vecNormSq y := by
  unfold vecDot vecNormSq
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

lemma abs_vecDot_le {d : ℕ} (x y : Fin d → ℝ) :
    |vecDot x y| ≤ vecNorm x * vecNorm y := by
  have hsq : (vecDot x y) ^ 2 ≤ (vecNorm x * vecNorm y) ^ 2 := by
    rw [mul_pow, vecNorm_sq, vecNorm_sq]
    exact vecDot_sq_le x y
  have hnn : 0 ≤ vecNorm x * vecNorm y := mul_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y)
  exact abs_le.mpr (abs_le_of_sq_le_sq hsq hnn |> abs_le.mp)

lemma vecNormSq_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) :
    vecNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext k
    have hk : (x k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp hk
  · intro h
    subst h
    simp [vecNormSq]

lemma vecNorm_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) :
    vecNorm x = 0 ↔ x = 0 := by
  unfold vecNorm
  rw [Real.sqrt_eq_zero (vecNormSq_nonneg x), vecNormSq_eq_zero_iff]

lemma vecNormSq_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    vecNormSq (fun k => c * x k) = c ^ 2 * vecNormSq x := by
  unfold vecNormSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma vecNorm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    vecNorm (fun k => c * x k) = |c| * vecNorm x := by
  unfold vecNorm
  rw [vecNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma vecNorm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    vecNorm (fun k => x k + y k) ≤ vecNorm x + vecNorm y := by
  have h1 : vecNormSq (fun k => x k + y k) ≤ (vecNorm x + vecNorm y) ^ 2 := by
    have hexp : vecNormSq (fun k => x k + y k) =
        vecNormSq x + 2 * vecDot x y + vecNormSq y := by
      unfold vecNormSq vecDot
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hexp]
    have hcs : vecDot x y ≤ vecNorm x * vecNorm y := (le_abs_self _).trans (abs_vecDot_le x y)
    nlinarith [vecNorm_sq x, vecNorm_sq y]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y), h1⟩

lemma vecNorm_sum_le {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Fin d → ℝ) :
    vecNorm (fun k => ∑ i ∈ s, f i k) ≤ ∑ i ∈ s, vecNorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [vecNorm, vecNormSq]
  | insert a s ha ih =>
    have heq : (fun k => ∑ i ∈ insert a s, f i k) =
        fun k => f a k + ∑ i ∈ s, f i k := by
      funext k
      exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (vecNorm_add_le _ _).trans (add_le_add_right ih _)

lemma sum_abs_le_sqrt_mul_vecNorm {n : ℕ} (v : Fin n → ℝ) :
    ∑ i : Fin n, |v i| ≤ Real.sqrt (n : ℝ) * vecNorm v := by
  have hsq : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * vecNormSq v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => |v i|)
    simpa [vecNormSq] using h
  have hnn : 0 ≤ Real.sqrt (n : ℝ) * vecNorm v :=
    mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _)
  have hsq2 : (Real.sqrt (n : ℝ) * vecNorm v) ^ 2 = (n : ℝ) * vecNormSq v := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), vecNorm_sq]
  nlinarith [sq_nonneg (∑ i : Fin n, |v i| - Real.sqrt (n : ℝ) * vecNorm v),
    Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (v i))]

lemma relu_sub_abs_le (a b : ℝ) : |relu a - relu b| ≤ |a - b| := by
  unfold relu
  rw [abs_le]
  constructor
  · cases le_total b 0 with
    | inl hb => rw [max_eq_right hb]; linarith [le_max_right a 0, abs_nonneg (a - b)]
    | inr hb => rw [max_eq_left hb]; linarith [le_max_left a 0, neg_abs_le (a - b)]
  · cases le_total a 0 with
    | inl ha => rw [max_eq_right ha]; linarith [le_max_right b 0, abs_nonneg (a - b)]
    | inr ha => rw [max_eq_left ha]; linarith [le_max_left b 0, le_abs_self (a - b)]

lemma reluInd_bounds (z : ℝ) : 0 ≤ reluInd z ∧ reluInd z ≤ 1 := by
  unfold reluInd
  split_ifs <;> norm_num

lemma gradW_vecNorm_le {n d m : ℕ} (hm : 0 < m)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (a : Fin m → ℝ)
    (W : Fin m → Fin d → ℝ) (r : Fin m)
    (hx : ∀ i : Fin n, vecNormSq (x i) = 1) :
    vecNorm (gradW x y a W r) ≤
      |a r| * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W a (x i)) / Real.sqrt (m : ℝ) := by
  have hm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have heq : gradW x y a W r =
      fun k => (Real.sqrt (m : ℝ))⁻¹ *
        ∑ i : Fin n, ((nnPred W a (x i) - y i) * a r * reluInd (vecDot (W r) (x i))) * x i k := by
    funext k; unfold gradW; congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq, vecNorm_smul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hm_pos))]
  have h1 : vecNorm (fun k => ∑ i : Fin n,
      ((nnPred W a (x i) - y i) * a r * reluInd (vecDot (W r) (x i))) * x i k) ≤
      ∑ i : Fin n, |a r| * |y i - nnPred W a (x i)| := by
    calc vecNorm _ ≤ ∑ i : Fin n, vecNorm (fun k =>
          ((nnPred W a (x i) - y i) * a r * reluInd (vecDot (W r) (x i))) * x i k) :=
          vecNorm_sum_le _ _
      _ ≤ ∑ i : Fin n, |a r| * |y i - nnPred W a (x i)| := by
          apply Finset.sum_le_sum; intro i _
          rw [vecNorm_smul, vecNorm, hx i, Real.sqrt_one, mul_one, abs_mul, abs_mul,
            abs_sub_comm (nnPred W a (x i)) (y i)]
          have hri := reluInd_bounds (vecDot (W r) (x i))
          rw [abs_of_nonneg hri.1]
          have hle : |a r| * |y i - nnPred W a (x i)| * reluInd (vecDot (W r) (x i)) ≤
              |a r| * |y i - nnPred W a (x i)| * 1 :=
            mul_le_mul_of_nonneg_left hri.2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          linarith
  calc (Real.sqrt (m : ℝ))⁻¹ * _ ≤
        (Real.sqrt (m : ℝ))⁻¹ * (∑ i : Fin n, |a r| * |y i - nnPred W a (x i)|) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hm_pos))
    _ = (Real.sqrt (m : ℝ))⁻¹ * (|a r| * ∑ i : Fin n, |y i - nnPred W a (x i)|) := by
        congr 1; exact (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.sqrt (m : ℝ))⁻¹ * (|a r| * (Real.sqrt (n : ℝ) *
          vecNorm (fun i => y i - nnPred W a (x i)))) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hm_pos))
        exact mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_vecNorm _) (abs_nonneg _)
    _ = |a r| * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W a (x i)) /
          Real.sqrt (m : ℝ) := by ring

-- Printed unsummed output-layer Gram matrix is positive semidefinite for every neuron r
lemma gramMatGPrinted_psd {n d m : ℕ} (x : Fin n → Fin d → ℝ)
    (W : Fin m → Fin d → ℝ) (r : Fin m) (v : Fin n → ℝ) :
    0 ≤ dotProduct v ((gramMatGPrinted x W r).mulVec v) := by
  have heq : dotProduct v ((gramMatGPrinted x W r).mulVec v) =
      (m : ℝ)⁻¹ * (∑ i : Fin n, v i * relu (vecDot (W r) (x i))) ^ 2 := by
    unfold dotProduct Matrix.mulVec gramMatGPrinted
    calc ∑ i : Fin n, v i * ∑ j : Fin n, (m : ℝ)⁻¹ * relu (vecDot (W r) (x i)) * relu (vecDot (W r) (x j)) * v j
        = (m : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
            (v i * relu (vecDot (W r) (x i))) * (v j * relu (vecDot (W r) (x j))) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = (m : ℝ)⁻¹ * (∑ i : Fin n, v i * relu (vecDot (W r) (x i))) ^ 2 := by
          congr 1; rw [sq, Finset.sum_mul_sum]
  rw [heq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (sq_nonneg _)

-- Operator norm and minimum eigenvalue helpers

lemma matOpNorm_set_bddAbove {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove { q : ℝ | ∃ v : Fin n → ℝ, vecNormSq v = 1 ∧ q = vecNorm (A.mulVec v) } := by
  refine ⟨Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2), ?_⟩
  rintro q ⟨v, hv, rfl⟩
  have hsq : vecNormSq (A.mulVec v) ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
    unfold vecNormSq
    apply Finset.sum_le_sum; intro i _
    have hcs : (A.mulVec v i) ^ 2 ≤ (∑ j : Fin n, (A i j) ^ 2) * vecNormSq v := by
      unfold Matrix.mulVec dotProduct vecNormSq
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) v
    rwa [hv, mul_one] at hcs
  exact Real.sqrt_le_sqrt hsq

lemma matOpNorm_set_nonempty {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    { q : ℝ | ∃ v : Fin n → ℝ, vecNormSq v = 1 ∧ q = vecNorm (A.mulVec v) }.Nonempty := by
  let e0 : Fin n → ℝ := fun k => if k = ⟨0, hn⟩ then 1 else 0
  refine ⟨vecNorm (A.mulVec e0), e0, ?_, rfl⟩
  unfold vecNormSq; simp [e0]

lemma matOpNorm_mulVec_le {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    vecNorm (A.mulVec v) ≤ matOpNorm A * vecNorm v := by
  by_cases hv : v = 0
  · subst hv; simp [vecNorm, vecNormSq]
  · have hpos : 0 < vecNorm v :=
      lt_of_le_of_ne (vecNorm_nonneg v) (Ne.symm (by rwa [ne_eq, vecNorm_eq_zero_iff]))
    let u : Fin n → ℝ := fun k => (vecNorm v)⁻¹ * v k
    have hu : vecNormSq u = 1 := by
      rw [vecNormSq_smul, ← vecNorm_sq v]; field_simp
    have hmem : vecNorm (A.mulVec u) ≤ matOpNorm A :=
      le_csSup (matOpNorm_set_bddAbove A) ⟨u, hu, rfl⟩
    have hscale : A.mulVec u = fun i => (vecNorm v)⁻¹ * A.mulVec v i := by
      funext i; unfold Matrix.mulVec dotProduct; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [u]; ring
    rw [hscale, vecNorm_smul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))] at hmem
    have := mul_le_mul_of_nonneg_right hmem (le_of_lt hpos)
    calc vecNorm (A.mulVec v) = (vecNorm v)⁻¹ * vecNorm (A.mulVec v) * vecNorm v := by field_simp
      _ ≤ matOpNorm A * vecNorm v := this

lemma abs_quad_le_matOpNorm {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    |dotProduct v (A.mulVec v)| ≤ matOpNorm A * vecNormSq v := by
  have hd : dotProduct v (A.mulVec v) = vecDot v (A.mulVec v) := rfl
  rw [hd]
  calc |vecDot v (A.mulVec v)|
      ≤ vecNorm v * vecNorm (A.mulVec v) := abs_vecDot_le _ _
    _ ≤ vecNorm v * (matOpNorm A * vecNorm v) :=
        mul_le_mul_of_nonneg_left (matOpNorm_mulVec_le hn A v) (vecNorm_nonneg v)
    _ = matOpNorm A * (vecNorm v) ^ 2 := by ring
    _ = matOpNorm A * vecNormSq v := by rw [vecNorm_sq]

lemma minEig_set_bddBelow {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow { q : ℝ | ∃ v : Fin n → ℝ, vecNormSq v = 1 ∧ q = dotProduct v (H.mulVec v) } := by
  refine ⟨-matOpNorm H, ?_⟩
  rintro q ⟨v, hv, rfl⟩
  have h := abs_quad_le_matOpNorm hn H v
  rw [hv, mul_one] at h
  exact (abs_le.mp h).1

lemma minEig_set_nonempty {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℝ) :
    { q : ℝ | ∃ v : Fin n → ℝ, vecNormSq v = 1 ∧ q = dotProduct v (H.mulVec v) }.Nonempty := by
  let e0 : Fin n → ℝ := fun k => if k = ⟨0, hn⟩ then 1 else 0
  refine ⟨dotProduct e0 (H.mulVec e0), e0, ?_, rfl⟩
  unfold vecNormSq; simp [e0]

lemma minEig_ge_iff {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    lam ≤ minEig H ↔ ∀ v : Fin n → ℝ, lam * vecNormSq v ≤ dotProduct v (H.mulVec v) := by
  constructor
  · intro h v
    by_cases hv : v = 0
    · subst hv; simp [vecNormSq]
    · have hpos : 0 < vecNorm v :=
        lt_of_le_of_ne (vecNorm_nonneg v) (Ne.symm (by rwa [ne_eq, vecNorm_eq_zero_iff]))
      let u : Fin n → ℝ := fun k => (vecNorm v)⁻¹ * v k
      have hu : vecNormSq u = 1 := by
        rw [vecNormSq_smul, ← vecNorm_sq v]; field_simp
      have hle : lam ≤ dotProduct u (H.mulVec u) :=
        h.trans (csInf_le (minEig_set_bddBelow hn H) ⟨u, hu, rfl⟩)
      have hquad : dotProduct u (H.mulVec u) = (vecNormSq v)⁻¹ * dotProduct v (H.mulVec v) := by
        have hvsq : (vecNorm v) ^ 2 = vecNormSq v := vecNorm_sq v
        have hstep : ∀ i : Fin n, u i * H.mulVec u i = (vecNormSq v)⁻¹ * (v i * H.mulVec v i) := fun i => by
          have hm1 : H.mulVec u i = (vecNorm v)⁻¹ * H.mulVec v i := by
            change ∑ j : Fin n, H i j * ((vecNorm v)⁻¹ * v j) = (vecNorm v)⁻¹ * ∑ j : Fin n, H i j * v j
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          rw [hm1]; simp only [u]; rw [← hvsq]; field_simp
        change ∑ i : Fin n, u i * H.mulVec u i = (vecNormSq v)⁻¹ * ∑ i : Fin n, v i * H.mulVec v i
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hstep i
      rw [hquad] at hle
      have hsq_pos : 0 < vecNormSq v := by rw [← vecNorm_sq v]; positivity
      have := mul_le_mul_of_nonneg_left hle (le_of_lt hsq_pos)
      calc lam * vecNormSq v = vecNormSq v * lam := mul_comm _ _
        _ ≤ vecNormSq v * ((vecNormSq v)⁻¹ * dotProduct v (H.mulVec v)) := this
        _ = dotProduct v (H.mulVec v) := by field_simp
  · intro h
    apply le_csInf (minEig_set_nonempty hn H)
    rintro q ⟨v, hv, rfl⟩
    have := h v
    rwa [hv, mul_one] at this

lemma minEig_le_diag {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    minEig H ≤ H i i := by
  let ei : Fin n → ℝ := fun k => if k = i then 1 else 0
  have hei : vecNormSq ei = 1 := by unfold vecNormSq; simp [ei]
  have h := csInf_le (minEig_set_bddBelow hn H) ⟨ei, hei, rfl⟩
  have hq : dotProduct ei (H.mulVec ei) = H i i := by
    simp [dotProduct, Matrix.mulVec, ei]
  rwa [hq] at h

-- Probability instances and Gaussian helpers

instance instIsProbStdGauss (d : ℕ) : IsProbabilityMeasure (stdGauss d) := by
  unfold stdGauss; infer_instance

instance instIsProbWInitLaw (m d : ℕ) : IsProbabilityMeasure (wInitLaw m d) := by
  unfold wInitLaw; infer_instance

instance instIsProbRademacher : IsProbabilityMeasure rademacherLaw := by
  constructor
  unfold rademacherLaw
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

instance instIsProbAInitLaw (m : ℕ) : IsProbabilityMeasure (aInitLaw m) := by
  unfold aInitLaw; infer_instance

instance instIsProbInitLaw (m d : ℕ) : IsProbabilityMeasure (initLaw m d) := by
  unfold initLaw; infer_instance

lemma gaussianReal_singleton_zero (z : ℝ) : (gaussianReal 0 1) {z} = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hmeas : AEMeasurable (gaussianPDF 0 1) volume :=
    (measurable_gaussianPDFReal 0 1).ennreal_ofReal.aemeasurable
  exact (withDensity_apply_eq_zero' hmeas).mpr (measure_mono_null Set.inter_subset_right Real.volume_singleton)

lemma gaussianReal_Iic_zero_eq_half : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
  have hsym : (gaussianReal 0 1).real (Set.Ici 0) = (gaussianReal 0 1).real (Set.Iic 0) := by
    have hneg_map : Measure.map Neg.neg (gaussianReal 0 1) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hm : Measure.real (gaussianReal 0 1) (Set.Iic 0) =
        Measure.real (Measure.map Neg.neg (gaussianReal 0 1)) (Set.Iic 0) := by rw [hneg_map]
    rw [hm]; unfold Measure.real; rw [Measure.map_apply measurable_neg measurableSet_Iic]
    have hpre : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext z; simp
    rw [hpre]
  have hsum : (gaussianReal 0 1).real (Set.Ici 0) + (gaussianReal 0 1).real (Set.Iic 0) = 1 := by
    have hunion : Set.Ici (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by ext z; simp [le_total]
    have hinter : Set.Ici (0 : ℝ) ∩ Set.Iic 0 = {0} := by ext z; simp [le_antisymm_iff, and_comm]
    have hadd := measureReal_union_add_inter (μ := gaussianReal 0 1)
      (s := Set.Ici (0 : ℝ)) (t := Set.Iic (0 : ℝ)) measurableSet_Iic
    rw [hunion, hinter, probReal_univ] at hadd
    have hz : (gaussianReal 0 1).real {0} = 0 := by
      simp [Measure.real, gaussianReal_singleton_zero]
    linarith
  linarith

lemma gaussianReal_Iio_zero_eq_half : (gaussianReal 0 1).real (Set.Iio 0) = 1 / 2 := by
  have hunion : Set.Iio (0 : ℝ) ∪ {0} = Set.Iic 0 := by ext z; simp [le_iff_lt_or_eq]
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) {0} := by
    rw [Set.disjoint_singleton_right]; simp
  have hadd := measureReal_union hdisj (measurableSet_singleton (0 : ℝ)) (μ := gaussianReal 0 1)
  rw [hunion, gaussianReal_Iic_zero_eq_half] at hadd
  have hz : (gaussianReal 0 1).real {0} = 0 := by
    simp [Measure.real, gaussianReal_singleton_zero]
  linarith

lemma measurable_vecDot_right {d : ℕ} (x : Fin d → ℝ) :
    Measurable (fun w : Fin d → ℝ => vecDot w x) :=
  meas_sum Finset.univ (f := fun (k : Fin d) (w : Fin d → ℝ) => w k * x k)
    fun k _ => (measurable_pi_apply k).mul_const _

lemma hasLaw_vecDot_stdGauss_var {d : ℕ} (x : Fin d → ℝ) :
    HasLaw (fun w : Fin d → ℝ => vecDot w x)
      (gaussianReal 0 ⟨vecNormSq x, vecNormSq_nonneg x⟩) (stdGauss d) := by
  have haux : ∀ s : Finset (Fin d),
      HasLaw (fun w : Fin d → ℝ => ∑ k ∈ s, w k * x k)
        (gaussianReal 0 ⟨∑ k ∈ s, (x k) ^ 2, Finset.sum_nonneg fun k _ => sq_nonneg _⟩)
        (stdGauss d) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hmap : Measure.map (fun _ : Fin d → ℝ => (0 : ℝ)) (stdGauss d) = Measure.dirac 0 := by
        rw [Measure.map_const, measure_univ, one_smul]
      exact { aemeasurable := measurable_const.aemeasurable
              map_eq := by
                change Measure.map (fun _ : Fin d → ℝ => (0 : ℝ)) (stdGauss d) = gaussianReal 0 0
                rw [hmap]; simp [gaussianReal] }
    | insert a s ha ih =>
      have hcoord : HasLaw (fun w : Fin d → ℝ => w a) (gaussianReal 0 1) (stdGauss d) :=
        { aemeasurable := (measurable_pi_apply a).aemeasurable
          map_eq := (measurePreserving_eval _ a).map_eq }
      have hterm : HasLaw (fun w : Fin d → ℝ => w a * x a)
          (gaussianReal 0 ⟨(x a) ^ 2, sq_nonneg _⟩) (stdGauss d) := by
        have hmap := gaussianReal_map_mul_const (μ := 0) (v := 1) (x a)
        have hm_term : Measurable (fun w : Fin d → ℝ => w a * x a) :=
          (measurable_pi_apply a).mul measurable_const
        exact { aemeasurable := hm_term.aemeasurable
                map_eq := by
                  have h1 : Measure.map (fun w : Fin d → ℝ => w a * x a) (stdGauss d) =
                      Measure.map (fun z : ℝ => z * x a)
                        (Measure.map (fun w : Fin d → ℝ => w a) (stdGauss d)) :=
                    (Measure.map_map (measurable_id.mul_const (x a)) (measurable_pi_apply a)).symm
                  rw [h1, hcoord.map_eq, hmap]
                  have hm0 : x a * 0 = 0 := by ring
                  rw [hm0]; congr 1; exact mul_one _ }
      have hindep_base : iIndepFun (fun k (w : Fin d → ℝ) => w k) (stdGauss d) :=
        iIndepFun_pi (fun _ => aemeasurable_id)
      have hindep_pair : IndepFun (fun w : Fin d → ℝ => w a * x a)
          (fun w : Fin d → ℝ => ∑ k ∈ s, w k * x k) (stdGauss d) := by
        have hdisj : Disjoint ({a} : Set (Fin d)) (s : Set (Fin d)) := by
          simpa [Set.disjoint_singleton_left] using ha
        have h := hindep_base.indepFun_finset {a} s (by simpa using hdisj)
          (fun k => measurable_pi_apply k)
        have hf : Measurable (fun g : ({a} : Finset (Fin d)) → ℝ =>
            g ⟨a, Finset.mem_singleton_self a⟩ * x a) :=
          (measurable_pi_apply _).mul_const _
        have hg : Measurable (fun g : s → ℝ => ∑ k : s, g k * x k.1) :=
          meas_sum Finset.univ fun k _ => (measurable_pi_apply k).mul_const _
        refine (h.comp hf hg).congr (ae_of_all _ fun _ => rfl) (ae_of_all _ fun w => ?_)
        change ∑ k : s, w k.1 * x k.1 = ∑ k ∈ s, w k * x k
        exact Finset.sum_coe_sort s (fun k => w k * x k)
      have hadd := gaussianReal_add_gaussianReal_of_indepFun hindep_pair hterm ih
      have hfeq : (fun w : Fin d → ℝ => ∑ k ∈ insert a s, w k * x k) =
          (fun w : Fin d → ℝ => w a * x a) + (fun w : Fin d → ℝ => ∑ k ∈ s, w k * x k) := by
        funext w; exact Finset.sum_insert ha
      rw [hfeq]
      have hpar : gaussianReal (0 + 0)
          (⟨(x a) ^ 2, sq_nonneg _⟩ + ⟨∑ k ∈ s, (x k) ^ 2, Finset.sum_nonneg fun k _ => sq_nonneg _⟩) =
          gaussianReal 0 ⟨∑ k ∈ insert a s, (x k) ^ 2, Finset.sum_nonneg fun k _ => sq_nonneg _⟩ := by
        rw [show (0 : ℝ) + 0 = 0 by ring]; congr 1; apply Subtype.ext; exact (Finset.sum_insert ha).symm
      rw [hpar] at hadd
      exact { aemeasurable := (hterm.aemeasurable.add ih.aemeasurable), map_eq := hadd }
  exact haux Finset.univ

lemma hasLaw_vecDot_stdGauss {d : ℕ} (x : Fin d → ℝ) (hx : vecNormSq x = 1) :
    HasLaw (fun w : Fin d → ℝ => vecDot w x) (gaussianReal 0 1) (stdGauss d) := by
  have h := hasLaw_vecDot_stdGauss_var x
  have hv : (⟨vecNormSq x, vecNormSq_nonneg x⟩ : ℝ≥0) = 1 := by ext; exact hx
  rwa [hv] at h

lemma stdGauss_prob_nonneg_eq_half {d : ℕ} (x : Fin d → ℝ) (hx : vecNormSq x = 1) :
    (stdGauss d).real { w | 0 ≤ vecDot w x } = 1 / 2 := by
  have hlaw := hasLaw_vecDot_stdGauss x hx
  have hpre : { w : Fin d → ℝ | 0 ≤ vecDot w x } = (fun w => vecDot w x) ⁻¹' Set.Ici 0 := rfl
  have heq : (stdGauss d).real { w | 0 ≤ vecDot w x } = (gaussianReal 0 1).real (Set.Ici 0) := by
    rw [hpre, Measure.real, ← Measure.map_apply (measurable_vecDot_right x) measurableSet_Ici,
      hlaw.map_eq]; rfl
  have hunion : Set.Ici (0 : ℝ) ∪ Set.Iio 0 = Set.univ := by ext z; simp [le_or_gt]
  have hdisj : Disjoint (Set.Ici (0 : ℝ)) (Set.Iio 0) :=
    Set.disjoint_left.mpr fun _ hz1 hz2 => not_lt_of_ge (Set.mem_Ici.mp hz1) (Set.mem_Iio.mp hz2)
  have hadd := measureReal_union hdisj measurableSet_Iio (μ := gaussianReal 0 1)
  rw [hunion, probReal_univ, gaussianReal_Iio_zero_eq_half] at hadd
  linarith

lemma stdGauss_prob_neg_eq_half {d : ℕ} (x : Fin d → ℝ) (hx : vecNormSq x = 1) :
    (stdGauss d).real { w | vecDot w x < 0 } = 1 / 2 := by
  have hlaw := hasLaw_vecDot_stdGauss x hx
  have hpre : { w : Fin d → ℝ | vecDot w x < 0 } = (fun w => vecDot w x) ⁻¹' Set.Iio 0 := rfl
  rw [hpre, Measure.real, ← Measure.map_apply (measurable_vecDot_right x) measurableSet_Iio,
    hlaw.map_eq]
  exact gaussianReal_Iio_zero_eq_half

lemma gramInf_diag {n d : ℕ} (x : Fin n → Fin d → ℝ) (i : Fin n)
    (hx : vecNormSq (x i) = 1) :
    gramInf x i i = 1 / 2 := by
  unfold gramInf
  have hsimp : (fun w : Fin d → ℝ =>
      vecDot (x i) (x i) * (if 0 ≤ vecDot w (x i) ∧ 0 ≤ vecDot w (x i) then (1 : ℝ) else 0)) =
      Set.indicator { w | 0 ≤ vecDot w (x i) } (fun _ => (1 : ℝ)) := by
    funext w; rw [vecDot_self, hx, one_mul]; simp [Set.indicator]
  rw [hsimp, show (fun _ : Fin d → ℝ => (1 : ℝ)) = 1 from rfl,
    integral_indicator_one (measurableSet_le measurable_const (measurable_vecDot_right (x i)))]
  exact stdGauss_prob_nonneg_eq_half (x i) hx

lemma minEig_gramInf_le_half {n d : ℕ} (hn : 0 < n)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i : Fin n, vecNormSq (x i) = 1) :
    minEig (gramInf x) ≤ 1 / 2 :=
  (minEig_le_diag hn (gramInf x) ⟨0, hn⟩).trans_eq (gramInf_diag x ⟨0, hn⟩ (hx ⟨0, hn⟩))

lemma ce_gramInf_eq :
    gramInf (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) = fun _ _ => (1 / 2 : ℝ) := by
  ext i j; fin_cases i; fin_cases j
  exact gramInf_diag _ 0 (by simp [vecNormSq])

lemma ce_minEig_gramInf :
    minEig (gramInf (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))) = 1 / 2 := by
  rw [ce_gramInf_eq]
  apply le_antisymm
  · exact minEig_le_diag Nat.one_pos _ 0
  · refine (minEig_ge_iff Nat.one_pos (fun _ _ => (1 / 2 : ℝ)) (1 / 2)).mpr fun v => ?_
    simp [dotProduct, Matrix.mulVec, vecNormSq, sq]; linarith

lemma ce_minEig_const (c : ℝ) :
    minEig (fun (_ _ : Fin 1) => c) = c := by
  apply le_antisymm
  · exact minEig_le_diag Nat.one_pos _ 0
  · refine (minEig_ge_iff Nat.one_pos (fun _ _ => c) c).mpr fun v => ?_
    simp [dotProduct, Matrix.mulVec, vecNormSq, sq]; linarith

-- Nonsmooth right-derivative and monotonicity helpers

lemma hasDerivWithinAt_relu_comp {f : ℝ → ℝ} {t v : ℝ}
    (hf : HasDerivWithinAt f v (Set.Ici t) t) :
    ∃ g : ℝ, (g = 0 ∨ g = 1) ∧ (f t ≠ 0 → g = reluInd (f t)) ∧
      HasDerivWithinAt (fun s => relu (f s)) (g * v) (Set.Ici t) t := by
  by_cases hp : 0 < f t
  · refine ⟨1, Or.inr rfl, fun _ => by simp [reluInd, le_of_lt hp], ?_⟩
    rw [one_mul]
    have hev : ∀ᶠ s in nhdsWithin t (Set.Ici t), 0 < f s :=
      hf.continuousWithinAt.eventually (lt_mem_nhds hp)
    refine hf.congr_of_eventuallyEq ?_ (by simp [relu, max_eq_left (le_of_lt hp)])
    filter_upwards [hev] with s hs
    simp [relu, max_eq_left (le_of_lt hs)]
  · by_cases hn : f t < 0
    · refine ⟨0, Or.inl rfl, fun _ => by simp [reluInd, not_le_of_gt hn], ?_⟩
      rw [zero_mul]
      have hev : ∀ᶠ s in nhdsWithin t (Set.Ici t), f s < 0 :=
        hf.continuousWithinAt.eventually (gt_mem_nhds hn)
      refine (hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)).congr_of_eventuallyEq ?_
        (by simp [relu, max_eq_right (le_of_lt hn)])
      filter_upwards [hev] with s hs
      simp [relu, max_eq_right (le_of_lt hs)]
    · have h0 : f t = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
      by_cases hv_pos : 0 < v
      · refine ⟨1, Or.inr rfl, fun h => absurd h0 h, ?_⟩
        rw [one_mul]
        have hslope : Filter.Tendsto (slope f t) (nhdsWithin t (Set.Ioi t)) (nhds v) :=
          (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ (Set.mem_Ioi.mp h))).mp
            (hf.mono Set.Ioi_subset_Ici_self)
        have hev_oi : ∀ᶠ s in nhdsWithin t (Set.Ioi t), 0 < f s := by
          filter_upwards [hslope.eventually (lt_mem_nhds hv_pos), self_mem_nhdsWithin] with s hs hst
          have hst_pos : 0 < s - t := sub_pos.mpr hst
          simp only [slope_def_field, h0, sub_zero] at hs
          exact (div_pos_iff_of_pos_right hst_pos).mp hs
        have hev : ∀ᶠ s in nhdsWithin t (Set.Ici t), relu (f s) = f s :=
          mem_nhdsWithin_Ici_of_Ioi (by simp [relu, h0])
            (by filter_upwards [hev_oi] with s hs; simp [relu, max_eq_left (le_of_lt hs)])
        exact hf.congr_of_eventuallyEq hev (by simp [relu, h0])
      · by_cases hv_neg : v < 0
        · refine ⟨0, Or.inl rfl, fun h => absurd h0 h, ?_⟩
          rw [zero_mul]
          have hslope : Filter.Tendsto (slope f t) (nhdsWithin t (Set.Ioi t)) (nhds v) :=
            (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ (Set.mem_Ioi.mp h))).mp
              (hf.mono Set.Ioi_subset_Ici_self)
          have hev_oi : ∀ᶠ s in nhdsWithin t (Set.Ioi t), f s < 0 := by
            filter_upwards [hslope.eventually (gt_mem_nhds hv_neg), self_mem_nhdsWithin] with s hs hst
            have hst_pos : 0 < s - t := sub_pos.mpr hst
            simp only [slope_def_field, h0, sub_zero] at hs
            exact (div_neg_iff.mp hs).resolve_left (fun h => not_lt_of_ge (le_of_lt hst_pos) h.2) |>.1
          have hev : ∀ᶠ s in nhdsWithin t (Set.Ici t), relu (f s) = 0 :=
            mem_nhdsWithin_Ici_of_Ioi (by simp [relu, h0])
              (by filter_upwards [hev_oi] with s hs; simp [relu, max_eq_right (le_of_lt hs)])
          exact (hasDerivWithinAt_const t (Set.Ici t) (0 : ℝ)).congr_of_eventuallyEq hev
            (by simp [relu, h0])
        · have hv0 : v = 0 := le_antisymm (le_of_not_gt hv_pos) (le_of_not_gt hv_neg)
          refine ⟨0, Or.inl rfl, fun h => absurd h0 h, ?_⟩
          rw [zero_mul]; rw [hv0] at hf
          rw [hasDerivWithinAt_iff_isLittleO] at hf ⊢
          simp only [relu, h0, max_self, sub_zero, zero_smul, smul_zero] at hf ⊢
          have hbig : (fun s => relu (f s)) =O[nhdsWithin t (Set.Ici t)] (fun s => f s) :=
            Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun s => by
              simp only [one_mul, Real.norm_eq_abs]
              simpa [relu] using relu_sub_abs_le (f s) 0⟩
          exact hbig.trans_isLittleO hf

lemma antitoneOn_of_right_deriv_nonpos_countable {g : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (hS : S.Countable) (hcont : ContinuousOn g (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ico a b, t ∉ S →
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivWithinAt g d (Set.Ici t) t) :
    ∀ t ∈ Set.Icc a b, g t ≤ g a := by
  intro t ht
  by_contra hlt
  push_neg at hlt
  let ε : ℝ := (g t - g a) / (2 * (t - a))
  have hta : 0 < t - a := by
    by_contra h
    have : t = a := le_antisymm (by linarith) ht.1
    subst this; linarith
  have hε_pos : 0 < ε := by positivity
  let h : ℝ → ℝ := fun s => g s - ε * (s - a)
  have hcont_h : ContinuousOn h (Set.Icc a t) :=
    (hcont.mono (Set.Icc_subset_Icc_right ht.2)).sub
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hdiff : h a < h t := by
    simp only [h, sub_self, mul_zero, sub_zero]
    have : ε * (t - a) = (g t - g a) / 2 := by simp only [ε]; field_simp
    linarith
  have hbad_ct : (h '' (S ∩ Set.Ico a t)).Countable :=
    (hS.mono Set.inter_subset_left).image h
  have hunc : ¬ (Set.Ioo (h a) (h t)).Countable := real_not_countable_Ioo hdiff
  have hne : (Set.Ioo (h a) (h t) \ (h '' (S ∩ Set.Ico a t))).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    exact hunc (hbad_ct.mono hemp)
  obtain ⟨y, ⟨hya, hyt⟩, hynot⟩ := hne
  let F : Set ℝ := { s ∈ Set.Icc a t | h s ≤ y }
  have hF_ne : F.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, le_of_lt hya⟩
  have hF_bdd : BddAbove F := ⟨t, fun s hs => hs.1.2⟩
  let s1 : ℝ := sSup F
  have hF_closed : IsClosed F :=
    hcont_h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hs1_mem : s1 ∈ F := hF_closed.csSup_mem hF_ne hF_bdd
  have hs1_eq : h s1 = y := by
    apply le_antisymm hs1_mem.2
    by_contra hlt1
    push_neg at hlt1
    have hs1_lt : s1 < t := lt_of_le_of_ne hs1_mem.1.2 fun heq => by rw [heq] at hlt1; linarith
    have hc : ContinuousWithinAt h (Set.Icc s1 t) s1 :=
      (hcont_h.mono (Set.Icc_subset_Icc_left hs1_mem.1.1)).continuousWithinAt ⟨le_rfl, le_of_lt hs1_lt⟩
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨δ, hδ_pos, hδ⟩ := hc (y - h s1) (sub_pos.mpr hlt1)
    let s' := min t (s1 + δ / 2)
    have hs'_gt : s1 < s' := lt_min hs1_lt (by linarith)
    have hd := hδ ⟨le_of_lt hs'_gt, min_le_left _ _⟩ (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hs'_gt))]
      linarith [min_le_right t (s1 + δ / 2)])
    rw [Real.dist_eq] at hd
    have hs'F : s' ∈ F := ⟨⟨le_trans hs1_mem.1.1 (le_of_lt hs'_gt), min_le_left _ _⟩,
      by linarith [(abs_lt.mp hd).2]⟩
    linarith [le_csSup hF_bdd hs'F]
  have hs1_lt_t : s1 < t := lt_of_le_of_ne hs1_mem.1.2 fun heq => by rw [heq] at hs1_eq; linarith
  have hs1_notS : s1 ∉ S := fun hS1 => hynot ⟨s1, ⟨hS1, hs1_mem.1.1, hs1_lt_t⟩, hs1_eq⟩
  obtain ⟨d1, hd1_le, hd1g⟩ := hderiv s1 ⟨hs1_mem.1.1, lt_of_lt_of_le hs1_lt_t ht.2⟩ hs1_notS
  have hd1h : HasDerivWithinAt h (d1 - ε) (Set.Ici s1) s1 :=
    hd1g.sub (((hasDerivWithinAt_id s1 (Set.Ici s1)).sub_const a).const_mul ε |>.congr_deriv (by ring))
  have hslope1 : Filter.Tendsto (slope h s1) (nhdsWithin s1 (Set.Ioi s1)) (nhds (d1 - ε)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ (Set.mem_Ioi.mp h))).mp
      (hd1h.mono Set.Ioi_subset_Ici_self)
  have hev1 : ∀ᶠ s in nhdsWithin s1 (Set.Ioi s1), h s < y := by
    filter_upwards [hslope1.eventually (gt_mem_nhds (by linarith : d1 - ε < 0)), self_mem_nhdsWithin]
      with s hs hsgt
    simp only [slope_def_field, hs1_eq] at hs
    have hsp : 0 < s - s1 := sub_pos.mpr hsgt
    have := mul_lt_mul_of_pos_right hs hsp
    have hsimp : (h s - y) / (s - s1) * (s - s1) = h s - y := div_mul_cancel₀ _ (ne_of_gt hsp)
    linarith
  have hev1_lt : ∀ᶠ s in nhdsWithin s1 (Set.Ioi s1), s < t :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs1_lt_t)
  have hself : ∀ᶠ s in nhdsWithin s1 (Set.Ioi s1), s1 < s := self_mem_nhdsWithin
  have hall : ∀ᶠ s in nhdsWithin s1 (Set.Ioi s1), s < t ∧ s1 < s ∧ h s < y :=
    hev1_lt.and (hself.and hev1)
  obtain ⟨s', hs'_lt, hs'_gt, hs'_hy⟩ := hall.exists
  have hs'F : s' ∈ F := ⟨⟨le_trans hs1_mem.1.1 (le_of_lt hs'_gt), le_of_lt hs'_lt⟩, le_of_lt hs'_hy⟩
  linarith [le_csSup hF_bdd hs'F]

lemma antitoneOn_of_right_deriv_nonpos {g : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn g (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ico a b, ∃ d : ℝ, d ≤ 0 ∧ HasDerivWithinAt g d (Set.Ici t) t) :
    ∀ t ∈ Set.Icc a b, g t ≤ g a :=
  antitoneOn_of_right_deriv_nonpos_countable Set.countable_empty hcont fun t ht _ => hderiv t ht

lemma countable_neg_crossings {f : ℝ → ℝ} {f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.Ico a b, HasDerivWithinAt f (f' t) (Set.Ici t) t) :
    { t ∈ Set.Ico a b | f t = 0 ∧ f' t < 0 }.Countable := by
  let S := { t ∈ Set.Ico a b | f t = 0 ∧ f' t < 0 }
  have hright : ∀ t ∈ S, ∃ δ > 0, ∀ s, t < s → s < t + δ → f s < 0 := by
    intro t ⟨ht, hft, hfp⟩
    have hslope : Filter.Tendsto (slope f t) (nhdsWithin t (Set.Ioi t)) (nhds (f' t)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ (Set.mem_Ioi.mp h))).mp
        ((hf t ht).mono Set.Ioi_subset_Ici_self)
    have hev_r : ∀ᶠ s in nhdsWithin t (Set.Ioi t), f s < 0 := by
      filter_upwards [hslope.eventually (gt_mem_nhds hfp), self_mem_nhdsWithin] with s hs hst
      simp only [slope_def_field, hft, sub_zero] at hs
      have hsp : 0 < s - t := sub_pos.mpr hst
      have := mul_lt_mul_of_pos_right hs hsp
      have hsimp : f s / (s - t) * (s - t) = f s := div_mul_cancel₀ _ (ne_of_gt hsp)
      linarith
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_r
    obtain ⟨δ, hδ_pos, hδ⟩ := hev_r
    refine ⟨δ, hδ_pos, fun s h1 h2 => hδ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h1)]; linarith) h1⟩
  choose δ hδ_pos hδ_neg using hright
  have hq : ∀ t : S, ∃ q : ℚ, t.1 < (q : ℝ) ∧ (q : ℝ) < t.1 + δ t.1 t.2 :=
    fun t => exists_rat_btwn (by linarith [hδ_pos t.1 t.2])
  choose q hq_gt hq_lt using hq
  have hinj : Function.Injective q := by
    intro t1 t2 hqeq
    by_contra hne
    have hval_ne : t1.1 ≠ t2.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hlt2 : t2.1 < t1.1 + δ t1.1 t1.2 := by
        linarith [hq_lt t1, hq_gt t2, congrArg (fun r : ℚ => (r : ℝ)) hqeq]
      linarith [hδ_neg t1.1 t1.2 t2.1 hlt hlt2, t2.2.2.1]
    · have hlt1 : t1.1 < t2.1 + δ t2.1 t2.2 := by
        linarith [hq_lt t2, hq_gt t1, congrArg (fun r : ℚ => (r : ℝ)) hqeq]
      linarith [hδ_neg t2.1 t2.2 t1.1 hgt hlt1, t1.2.2.1]
  haveI : Countable S := hinj.countable
  exact Set.to_countable S

lemma vecNorm_sub_le_of_deriv_exp_clean {d : ℕ} {f f' : ℝ → Fin d → ℝ} {t A lam : ℝ}
    (ht : 0 ≤ t) (hA : 0 ≤ A) (hlam : 0 < lam)
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt f (f' s) (Set.Ici 0) s)
    (hbd : ∀ s ∈ Set.Icc 0 t, vecNorm (f' s) ≤ A * Real.exp (-lam * s)) :
    vecNorm (fun k => f t k - f 0 k) ≤ A / lam := by
  have hε : ∀ ε : ℝ, 0 < ε →
      Real.sqrt (vecNormSq (fun k => f t k - f 0 k) + ε ^ 2) ≤ ε + A / lam := by
    intro ε hε_pos
    let g : ℝ → ℝ := fun s =>
      Real.sqrt (vecNormSq (fun k => f s k - f 0 k) + ε ^ 2) -
        (A / lam) * (1 - Real.exp (-lam * s))
    have hcont_g : ContinuousOn g (Set.Icc 0 t) := by
      have hf_cont : ∀ k : Fin d, ContinuousOn (fun s => f s k) (Set.Icc 0 t) := fun k s hs =>
        ((hasDerivWithinAt_pi.mp (hf s hs)) k).continuousWithinAt.mono Set.Icc_subset_Ici_self
      have hsq_cont : ContinuousOn (fun s => vecNormSq (fun k => f s k - f 0 k) + ε ^ 2) (Set.Icc 0 t) :=
        (contOn_sum Finset.univ fun k _ => ((hf_cont k).sub continuousOn_const).pow 2).add continuousOn_const
      exact (Real.continuous_sqrt.comp_continuousOn hsq_cont).sub
        ((continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)))).continuousOn)
    have hderiv_g : ∀ s ∈ Set.Ico 0 t,
        ∃ d0 : ℝ, d0 ≤ 0 ∧ HasDerivWithinAt g d0 (Set.Ici s) s := by
      intro s hs
      have hsIcc : s ∈ Set.Icc 0 t := ⟨hs.1, le_of_lt hs.2⟩
      have hfs : HasDerivWithinAt f (f' s) (Set.Ici s) s :=
        (hf s hsIcc).mono (Set.Ici_subset_Ici.mpr hs.1)
      have hsub : ∀ k : Fin d, HasDerivWithinAt (fun τ => f τ k - f 0 k) (f' s k) (Set.Ici s) s :=
        fun k => ((hasDerivWithinAt_pi.mp hfs) k).sub_const (f 0 k)
      have hsq : HasDerivWithinAt (fun τ => vecNormSq (fun k => f τ k - f 0 k) + ε ^ 2)
          (2 * vecDot (fun k => f s k - f 0 k) (f' s)) (Set.Ici s) s := by
        unfold vecNormSq vecDot
        refine ((hd_sum Finset.univ fun k _ => (hsub k).pow 2).add_const (ε ^ 2)).congr_deriv ?_
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      have hpos_sq : 0 < vecNormSq (fun k => f s k - f 0 k) + ε ^ 2 := by
        linarith [vecNormSq_nonneg (fun k => f s k - f 0 k), sq_pos_of_pos hε_pos]
      have hsqrt_d : HasDerivWithinAt (fun τ => Real.sqrt (vecNormSq (fun k => f τ k - f 0 k) + ε ^ 2))
          (vecDot (fun k => f s k - f 0 k) (f' s) /
            Real.sqrt (vecNormSq (fun k => f s k - f 0 k) + ε ^ 2)) (Set.Ici s) s :=
        (hsq.sqrt (ne_of_gt hpos_sq)).congr_deriv (by field_simp)
      have hB_d : HasDerivWithinAt (fun τ => (A / lam) * (1 - Real.exp (-lam * τ)))
          (A * Real.exp (-lam * s)) (Set.Ici s) s := by
        have h1 : HasDerivWithinAt (fun τ => -lam * τ) (-lam) (Set.Ici s) s :=
          ((hasDerivWithinAt_id s (Set.Ici s)).const_mul (-lam)).congr_deriv (by ring)
        have h2 := ((hasDerivWithinAt_const s (Set.Ici s) (1 : ℝ)).sub h1.exp).const_mul (A / lam)
        refine h2.congr_deriv ?_
        field_simp; ring
      refine ⟨_, ?_, hsqrt_d.sub hB_d⟩
      have hden_pos : 0 < Real.sqrt (vecNormSq (fun k => f s k - f 0 k) + ε ^ 2) :=
        Real.sqrt_pos.mpr hpos_sq
      have hcs : vecDot (fun k => f s k - f 0 k) (f' s) ≤
          vecNorm (fun k => f s k - f 0 k) * vecNorm (f' s) :=
        (le_abs_self _).trans (abs_vecDot_le _ _)
      have hle_den : vecNorm (fun k => f s k - f 0 k) ≤
          Real.sqrt (vecNormSq (fun k => f s k - f 0 k) + ε ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hnum : vecDot (fun k => f s k - f 0 k) (f' s) ≤
          Real.sqrt (vecNormSq (fun k => f s k - f 0 k) + ε ^ 2) * (A * Real.exp (-lam * s)) :=
        hcs.trans (mul_le_mul hle_den (hbd s hsIcc) (vecNorm_nonneg _) (le_of_lt hden_pos))
      have hdiv : vecDot (fun k => f s k - f 0 k) (f' s) /
          Real.sqrt (vecNormSq (fun k => f s k - f 0 k) + ε ^ 2) ≤ A * Real.exp (-lam * s) :=
        (div_le_iff₀ hden_pos).mpr (by linarith)
      linarith
    have hgt := antitoneOn_of_right_deriv_nonpos hcont_g hderiv_g t ⟨ht, le_rfl⟩
    have hg0 : g 0 = ε := by simp [g, vecNormSq, Real.sqrt_sq (le_of_lt hε_pos)]
    have hBt : (A / lam) * (1 - Real.exp (-lam * t)) ≤ A / lam := by
      nlinarith [div_nonneg hA (le_of_lt hlam), Real.exp_pos (-lam * t)]
    linarith
  by_contra hlt
  push_neg at hlt
  let ε := vecNorm (fun k => f t k - f 0 k) - A / lam
  have hε_pos : 0 < ε := sub_pos.mpr hlt
  have h := hε (ε / 2) (by linarith)
  have hle : vecNorm (fun k => f t k - f 0 k) ≤
      Real.sqrt (vecNormSq (fun k => f t k - f 0 k) + (ε / 2) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε / 2)])
  linarith

-- === MODULE: M02_Refutations.lean ===
-- ============================================================================
-- Refutation of claim_1 (Theorem 3.1, without unprinted x_i ≠ 0 hypothesis)
-- ============================================================================

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hres := h 1 1 (fun _ _ => 0) Nat.one_pos Nat.one_pos
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hgm : gramInf (fun (_ : Fin 1) (_ : Fin 1) => (0 : ℝ)) = fun _ _ => 0 := by
    ext i j; simp [gramInf, vecDot]
  rw [hgm, ce_minEig_const] at hres
  linarith

-- ============================================================================
-- Refutation of claim_2 (Lemma 3.2, without unprinted minEig(H(0)) >= 3*lam0/4)
-- ============================================================================

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  obtain ⟨c, hc_pos, hfor⟩ := h
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  have hres := hfor 1 1 1 x (1 / 4) Nat.one_pos Nat.one_pos Nat.one_pos
    (by norm_num) (by norm_num)
    (fun _ => by simp [x, vecNormSq])
    (by rw [show x = fun _ _ => 1 from rfl, ce_minEig_gramInf]; norm_num)
  let Good : Set (Fin 1 → Fin 1 → ℝ) :=
    { W0 | ∀ W' : Fin 1 → Fin 1 → ℝ,
      (∀ r : Fin 1, vecNorm (fun k => W0 r k - W' r k) ≤
        c * (1 / 4) * minEig (gramInf x) / (1 : ℝ) ^ 2) →
      matOpNorm (gramMat x W' - gramMat x W0) < minEig (gramInf x) / 4 ∧
      minEig (gramMat x W') > minEig (gramInf x) / 2 }
  have hsub : Good ⊆ { W0 : Fin 1 → Fin 1 → ℝ | 0 ≤ vecDot (W0 0) (x 0) } := by
    intro W0 hW0
    by_contra hneg
    have hneg' : vecDot (W0 0) (x 0) < 0 := lt_of_not_ge hneg
    have hclose : ∀ r : Fin 1, vecNorm (fun k => W0 r k - W0 r k) ≤
        c * (1 / 4) * minEig (gramInf x) / (1 : ℝ) ^ 2 := fun r => by
      have hlam : 0 < minEig (gramInf x) := by
        rw [show x = fun _ _ => 1 from rfl, ce_minEig_gramInf]; norm_num
      have hnn : 0 ≤ c * (1 / 4) * minEig (gramInf x) / (1 : ℝ) ^ 2 := by positivity
      simpa [vecNorm, vecNormSq] using hnn
    have hgt := (hW0 W0 hclose).2
    have hgm : gramMat x W0 = fun _ _ => (0 : ℝ) := by
      ext i j; fin_cases i; fin_cases j
      unfold gramMat
      have hnle : ¬ (0 ≤ vecDot (W0 0) (x 0)) := not_le_of_gt hneg'
      have hite : (if 0 ≤ vecDot (W0 0) (x ⟨0, Nat.one_pos⟩) ∧ 0 ≤ vecDot (W0 0) (x ⟨0, Nat.one_pos⟩) then (1 : ℝ) else 0) = 0 :=
        if_neg fun h => hnle h.1
      rw [Fin.sum_univ_one, hite, mul_zero]
    rw [hgm, ce_minEig_const, show x = fun _ _ => 1 from rfl, ce_minEig_gramInf] at hgt
    linarith
  have hmeas_ge : (wInitLaw 1 1).real { W0 : Fin 1 → Fin 1 → ℝ | 0 ≤ vecDot (W0 0) (x 0) } = 1 / 2 := by
    have hmp := measurePreserving_eval (fun _ : Fin 1 => stdGauss 1) (0 : Fin 1)
    have hms : MeasurableSet { w : Fin 1 → ℝ | 0 ≤ vecDot w (x 0) } :=
      measurableSet_le measurable_const (measurable_vecDot_right (x 0))
    change (wInitLaw 1 1).real ((Function.eval (0 : Fin 1)) ⁻¹' { w : Fin 1 → ℝ | 0 ≤ vecDot w (x 0) }) = 1 / 2
    rw [Measure.real, ← Measure.map_apply hmp.measurable hms,
      show Measure.map (Function.eval (0 : Fin 1)) (wInitLaw 1 1) = stdGauss 1 from hmp.map_eq]
    exact stdGauss_prob_nonneg_eq_half (x 0) (by simp [x, vecNormSq])
  have hle := (measureReal_mono hsub (μ := wInitLaw 1 1)).trans_eq hmeas_ge
  have hge : 1 - (1 / 4 : ℝ) ≤ (wInitLaw 1 1).real Good := hres
  linarith

-- ============================================================================
-- Refutation of claim_6 (Lemma A.5, printed |a(t) - a_r(0)| <= R'_a, full initLaw)
-- Counterexample: n = 1, d = 1, m = 2, x = 1, y = 1/(2*sqrt 2), delta = 1/2000.
-- On a0 = (1, -1), W0 0 0 in [15/32, 1/2), W0 1 0 < 0 (prob >= 1/1536 > delta),
-- an explicit global C^inf solution (W, a) of IsGFJointTrans exists via the
-- inverse of T(theta) = integral_{theta0}^{theta} du / g(u), and at t = 0 we
-- have |a 0 1 - a0 0| = 2 > 3/4 > R'_a while minEig(H(0)) = 1/2 >= 1/4 = lam0/2.
-- ============================================================================

private lemma exists_joint_gf_1d_inc (w0 : ℝ) (hw0_pos : 0 < w0) (hw0_lt : w0 < 1 / 2) :
    ∀ W0 : Fin 2 → Fin 1 → ℝ, ∀ a0 : Fin 2 → ℝ,
      W0 0 0 = w0 → a0 0 = 1 → a0 1 = -1 → W0 1 0 < 0 →
      ∃ (W' : ℝ → Fin 2 → Fin 1 → ℝ) (a' : ℝ → Fin 2 → ℝ),
        IsGFJointTrans (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
          (fun _ => 1 / (2 * Real.sqrt 2)) W0 a0 W' a' := by
  let c : ℝ := Real.sqrt (1 - w0 ^ 2)
  have hc_sq : c ^ 2 = 1 - w0 ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  let θ0 : ℝ := Real.arsinh (w0 / c)
  have hsinh0 : c * Real.sinh θ0 = w0 := by
    rw [Real.sinh_arsinh]; field_simp
  have hcosh0 : c * Real.cosh θ0 = 1 := by
    have hsq : (c * Real.cosh θ0) ^ 2 = 1 := by
      have hid := Real.cosh_sq_sub_sinh_sq θ0
      nlinarith [sq_nonneg (c * Real.sinh θ0)]
    have hnn : 0 ≤ c * Real.cosh θ0 := mul_nonneg (le_of_lt hc_pos) (le_of_lt (Real.cosh_pos θ0))
    nlinarith
  have hθ0_pos : 0 < θ0 := by
    have h1 : 0 < w0 / c := div_pos hw0_pos hc_pos
    have h2 : Real.sinh 0 < Real.sinh θ0 := by rw [Real.sinh_zero, Real.sinh_arsinh]; exact h1
    by_contra hle; push_neg at hle
    linarith [Real.sinh_le_sinh.mpr hle]
  let g : ℝ → ℝ := fun θ => 1 / 4 - (c ^ 2 / 4) * Real.sinh (2 * θ)
  have hg_cont : Continuous g := by
    unfold g
    exact continuous_const.sub (continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_id)))
  have hg_anti : StrictAnti g := by
    intro u v huv
    unfold g
    have hsh : Real.sinh (2 * u) < Real.sinh (2 * v) := Real.sinh_lt_sinh.mpr (by linarith)
    have hk_pos : 0 < c ^ 2 / 4 := by positivity
    nlinarith
  have hg0_pos : 0 < g θ0 := by
    have hs2 : c ^ 2 * Real.sinh (2 * θ0) = 2 * w0 := by
      rw [Real.sinh_two_mul]
      calc c ^ 2 * (2 * Real.sinh θ0 * Real.cosh θ0)
          = 2 * (c * Real.sinh θ0) * (c * Real.cosh θ0) := by ring
        _ = 2 * w0 * 1 := by rw [hsinh0, hcosh0]
        _ = 2 * w0 := mul_one _
    have hval : g θ0 = 1 / 4 - w0 / 2 := by
      unfold g
      have : c ^ 2 / 4 * Real.sinh (2 * θ0) = (c ^ 2 * Real.sinh (2 * θ0)) / 4 := by ring
      rw [this, hs2]; ring
    rw [hval]; linarith
  have h1_neg : ∃ θ1 : ℝ, θ0 < θ1 ∧ g θ1 < 0 := by
    let θ1 : ℝ := max (θ0 + 1) (Real.arsinh (2 / c ^ 2) / 2 + 1)
    refine ⟨θ1, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    have h2θ : Real.arsinh (2 / c ^ 2) < 2 * θ1 := by
      linarith [le_max_right (θ0 + 1) (Real.arsinh (2 / c ^ 2) / 2 + 1)]
    have hsh : 2 / c ^ 2 < Real.sinh (2 * θ1) := by
      rw [← Real.sinh_arsinh (2 / c ^ 2)]
      exact Real.sinh_lt_sinh.mpr h2θ
    unfold g
    have hprod : 1 / 2 < (c ^ 2 / 4) * Real.sinh (2 * θ1) := by
      have hk : 0 < c ^ 2 / 4 := by positivity
      have := mul_lt_mul_of_pos_left hsh hk
      have heq : (c ^ 2 / 4) * (2 / c ^ 2) = 1 / 2 := by field_simp; ring
      linarith
    linarith
  obtain ⟨θ1, hθ01, hg1_neg⟩ := h1_neg
  have hex_root : ∃ θs ∈ Set.Ioo θ0 θ1, g θs = 0 := by
    have hiv := intermediate_value_Icc' (le_of_lt hθ01) hg_cont.continuousOn
    obtain ⟨θs, hmem, hgs⟩ := hiv ⟨le_of_lt hg1_neg, le_of_lt hg0_pos⟩
    have hne0 : θs ≠ θ0 := fun h => by rw [h] at hgs; linarith
    have hne1 : θs ≠ θ1 := fun h => by rw [h] at hgs; linarith
    exact ⟨θs, ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hne1⟩, hgs⟩
  obtain ⟨θs, ⟨hθ0s, _⟩, hgs⟩ := hex_root
  have hg_pos_on : ∀ u ∈ Set.Ico θ0 θs, 0 < g u := fun u hu => by
    rw [← hgs]; exact hg_anti hu.2
  have hg_upper : ∀ u ∈ Set.Ico θ0 θs,
      g u ≤ (c ^ 2 / 2) * Real.cosh (2 * θs) * (θs - u) := by
    intro u hu
    have hder : ∀ v : ℝ, HasDerivAt g (-(c ^ 2 / 2) * Real.cosh (2 * v)) v := fun v => by
      unfold g
      have h1 : HasDerivAt (fun x => Real.sinh (2 * x)) (Real.cosh (2 * v) * 2) v :=
        (Real.hasDerivAt_sinh (2 * v)).comp v ((hasDerivAt_id v).const_mul 2 |>.congr_deriv (by ring))
      exact ((hasDerivAt_const v (1 / 4 : ℝ)).sub (h1.const_mul (c ^ 2 / 4))).congr_deriv
        (by ring)
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g (fun v => -(c ^ 2 / 2) * Real.cosh (2 * v))
      hu.2 hg_cont.continuousOn (fun v _ => hder v)
    have hsh_le : Real.cosh (2 * ξ) ≤ Real.cosh (2 * θs) := by
      have h1 : 0 ≤ 2 * ξ := by linarith [hθ0_pos, hu.1, hξ.1]
      have h2 : 2 * ξ ≤ 2 * θs := by linarith [hξ.2]
      exact (Real.cosh_le_cosh).mpr (by rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]; exact h2)
    have hneg_ge : -(c ^ 2 / 2) * Real.cosh (2 * θs) ≤
        -(c ^ 2 / 2) * Real.cosh (2 * ξ) := by
      have hk : 0 ≤ c ^ 2 / 2 := by positivity
      nlinarith
    have hsub_pos : 0 < θs - u := sub_pos.mpr hu.2
    rw [hgs, zero_sub] at hmv
    have := mul_le_mul_of_nonneg_right hneg_ge (le_of_lt hsub_pos)
    have hcancel : (-g u) / (θs - u) * (θs - u) = -g u := div_mul_cancel₀ _ (ne_of_gt hsub_pos)
    rw [hmv, hcancel] at this
    linarith
  let M : ℝ := (c ^ 2 / 2) * Real.cosh (2 * θs)
  have hM_pos : 0 < M := mul_pos (by positivity) (Real.cosh_pos _)
  let T : ℝ → ℝ := fun θ => ∫ u in θ0..θ, (g u)⁻¹
  have hT_deriv : ∀ θ ∈ Set.Ico θ0 θs, HasDerivAt T (g θ)⁻¹ θ := fun θ hθ => by
    have hc_on : ContinuousOn (fun u => (g u)⁻¹) (Set.Icc θ0 θ) :=
      (hg_cont.continuousOn.inv₀ fun u hu => ne_of_gt (hg_pos_on u ⟨hu.1, lt_of_le_of_lt hu.2 hθ.2⟩))
    have hc_at : ContinuousAt (fun u => (g u)⁻¹) θ :=
      (hg_cont.continuousAt.inv₀ (ne_of_gt (hg_pos_on θ hθ)))
    have hsm : StronglyMeasurableAtFilter (fun u => (g u)⁻¹) (nhds θ) volume :=
      (hg_cont.measurable.inv.stronglyMeasurable).stronglyMeasurableAtFilter
    exact intervalIntegral.integral_hasDerivAt_right (hc_on.intervalIntegrable_of_Icc hθ.1) hsm hc_at
  have hT_0 : T θ0 = 0 := intervalIntegral.integral_same
  have hT_strictMono : StrictMonoOn T (Set.Ico θ0 θs) := by
    intro u hu v hv huv
    have hpos : ∀ x ∈ Set.Icc u v, 0 < (g x)⁻¹ := fun x hx =>
      inv_pos.mpr (hg_pos_on x ⟨le_trans hu.1 hx.1, lt_of_le_of_lt hx.2 hv.2⟩)
    have hcont_uv : ContinuousOn (fun x => (g x)⁻¹) (Set.Icc u v) :=
      hg_cont.continuousOn.inv₀ fun x hx => ne_of_gt (hg_pos_on x ⟨le_trans hu.1 hx.1, lt_of_le_of_lt hx.2 hv.2⟩)
    have hcont_0u : ContinuousOn (fun x => (g x)⁻¹) (Set.Icc θ0 u) :=
      hg_cont.continuousOn.inv₀ fun x hx => ne_of_gt (hg_pos_on x ⟨hx.1, lt_of_le_of_lt hx.2 hu.2⟩)
    have hsplit : T v - T u = ∫ x in u..v, (g x)⁻¹ := by
      unfold T
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_0u.intervalIntegrable_of_Icc hu.1) (hcont_uv.intervalIntegrable_of_Icc (le_of_lt huv))
      linarith
    have hint_pos : 0 < ∫ x in u..v, (g x)⁻¹ :=
      intervalIntegral.integral_pos huv hcont_uv (fun x hx => le_of_lt (hpos x ⟨le_of_lt hx.1, hx.2⟩))
        ⟨u, ⟨le_rfl, le_of_lt huv⟩, hpos u ⟨le_rfl, le_of_lt huv⟩⟩
    linarith
  have hT_surj : ∀ t : ℝ, 0 ≤ t → ∃ θ ∈ Set.Ico θ0 θs, T θ = t := by
    intro t ht
    have hlog_ex : ∃ θ ∈ Set.Ico θ0 θs, t ≤ T θ := by
      let δ : ℝ := (θs - θ0) * Real.exp (-(M * t))
      have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hθ0s) (Real.exp_pos _)
      have hδ_le : δ ≤ θs - θ0 := by
        have hexp1 : Real.exp (-(M * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith : -(M * t) ≤ 0)
        have hpos : 0 ≤ θs - θ0 := by linarith
        calc δ = (θs - θ0) * Real.exp (-(M * t)) := rfl
          _ ≤ (θs - θ0) * 1 := mul_le_mul_of_nonneg_left hexp1 hpos
          _ = θs - θ0 := mul_one _
      let θ : ℝ := θs - δ
      have hθ_mem : θ ∈ Set.Ico θ0 θs := ⟨by linarith, by linarith⟩
      refine ⟨θ, hθ_mem, ?_⟩
      have hc1 : ContinuousOn (fun u => (g u)⁻¹) (Set.Icc θ0 θ) :=
        hg_cont.continuousOn.inv₀ fun u hu => ne_of_gt (hg_pos_on u ⟨hu.1, lt_of_le_of_lt hu.2 hθ_mem.2⟩)
      have hc2 : ContinuousOn (fun u => (M * (θs - u))⁻¹) (Set.Icc θ0 θ) :=
        (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.inv₀
          fun u hu => ne_of_gt (mul_pos hM_pos (sub_pos.mpr (lt_of_le_of_lt hu.2 hθ_mem.2)))
      have hle_int : ∫ u in θ0..θ, (M * (θs - u))⁻¹ ≤ ∫ u in θ0..θ, (g u)⁻¹ :=
        intervalIntegral.integral_mono_on hθ_mem.1
          (hc2.intervalIntegrable_of_Icc hθ_mem.1) (hc1.intervalIntegrable_of_Icc hθ_mem.1)
          fun u hu => inv_anti₀ (hg_pos_on u ⟨hu.1, lt_of_le_of_lt hu.2 hθ_mem.2⟩)
            (hg_upper u ⟨hu.1, lt_of_le_of_lt hu.2 hθ_mem.2⟩)
      have hlog_eq : ∫ u in θ0..θ, (M * (θs - u))⁻¹ = M⁻¹ * Real.log ((θs - θ0) / (θs - θ)) := by
        have hF : ∀ u ∈ Set.uIcc θ0 θ,
            HasDerivAt (fun x => -M⁻¹ * Real.log (θs - x)) (M * (θs - u))⁻¹ u := by
          intro u hu
          rw [Set.uIcc_of_le hθ_mem.1] at hu
          have hpos : 0 < θs - u := by linarith [hu.2, hθ_mem.2]
          have h1 : HasDerivAt (fun x => θs - x) (-1) u :=
            ((hasDerivAt_const u θs).sub (hasDerivAt_id u)).congr_deriv (by ring)
          have h2 : HasDerivAt (fun x => Real.log (θs - x)) (-1 / (θs - u)) u :=
            h1.log (ne_of_gt hpos)
          exact (h2.const_mul (-M⁻¹)).congr_deriv (by field_simp)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc2.intervalIntegrable_of_Icc hθ_mem.1)]
        have hp1 : 0 < θs - θ0 := sub_pos.mpr hθ0s
        have hp2 : 0 < θs - θ := sub_pos.mpr hθ_mem.2
        rw [Real.log_div (ne_of_gt hp1) (ne_of_gt hp2)]; ring
      have hcalc : M⁻¹ * Real.log ((θs - θ0) / (θs - θ)) = t := by
        have hdiv : (θs - θ0) / (θs - θ) = Real.exp (M * t) := by
          have : θs - θ = δ := by simp [θ]
          rw [this]; simp only [δ]
          rw [Real.exp_neg]; field_simp [ne_of_gt (sub_pos.mpr hθ0s)]
        rw [hdiv, Real.log_exp]; field_simp
      linarith
    obtain ⟨θhi, hθhi_mem, hθhi_ge⟩ := hlog_ex
    have hc_T : ContinuousOn T (Set.Icc θ0 θhi) := fun u hu =>
      (hT_deriv u ⟨hu.1, lt_of_le_of_lt hu.2 hθhi_mem.2⟩).continuousAt.continuousWithinAt
    have hiv := intermediate_value_Icc hθhi_mem.1 hc_T
    obtain ⟨θ, hθ_sub, hTθ⟩ := hiv ⟨by rw [hT_0]; exact ht, hθhi_ge⟩
    exact ⟨θ, ⟨hθ_sub.1, lt_of_le_of_lt hθ_sub.2 hθhi_mem.2⟩, hTθ⟩
  intro W0 a0 hW00 ha00 ha01 hW01
  let θ : ℝ → ℝ := fun t => if h : 0 ≤ t then (hT_surj t h).choose else θ0
  have hθ_mem : ∀ t : ℝ, 0 ≤ t → θ t ∈ Set.Ico θ0 θs := fun t ht => by
    simp only [θ, dif_pos ht]; exact (hT_surj t ht).choose_spec.1
  have hTθ : ∀ t : ℝ, 0 ≤ t → T (θ t) = t := fun t ht => by
    simp only [θ, dif_pos ht]; exact (hT_surj t ht).choose_spec.2
  have hθ_0 : θ 0 = θ0 :=
    hT_strictMono.injOn (hθ_mem 0 le_rfl) ⟨le_rfl, hθ0s⟩ (by rw [hTθ 0 le_rfl, hT_0])
  have hθ_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt θ (g (θ t)) (Set.Ici 0) t := by
    intro t ht
    have hm := hθ_mem t ht
    have hinv_d : HasDerivAt T (g (θ t))⁻¹ (θ t) := hT_deriv (θ t) hm
    have hne : (g (θ t))⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (hg_pos_on (θ t) hm))
    have hcont_inv : ContinuousWithinAt θ (Set.Ici 0) t := by
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let u1 : ℝ := max θ0 (θ t - ε / 2)
      let u2 : ℝ := min ((θ t + θs) / 2) (θ t + ε / 2)
      have hu1_mem : u1 ∈ Set.Ico θ0 θs := ⟨le_max_left _ _, max_lt hθ0s (by linarith [hm.2])⟩
      have hu2_mem : u2 ∈ Set.Ico θ0 θs := ⟨le_min (by linarith [hm.1, hm.2]) (by linarith [hm.1]),
        lt_of_le_of_lt (min_le_left _ _) (by linarith [hm.2])⟩
      have hTu2 : t < T u2 := by
        rw [← hTθ t ht]
        exact hT_strictMono hm hu2_mem (lt_min (by linarith [hm.2]) (by linarith))
      by_cases ht0 : θ t = θ0
      · refine ⟨T u2 - t, sub_pos.mpr hTu2, fun s hs hdist => ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist
        have hs_lt : T (θ s) < T u2 := by rw [hTθ s hs]; linarith
        have hθs_lt : θ s < u2 := by
          by_contra hge; push_neg at hge
          linarith [hT_strictMono.monotoneOn hu2_mem (hθ_mem s hs) hge]
        rw [Real.dist_eq, abs_lt]
        have hlo : θ0 ≤ θ s := (hθ_mem s hs).1
        have hhi : u2 ≤ θ t + ε / 2 := min_le_right _ _
        constructor <;> linarith
      · have hu1_lt : u1 < θ t := max_lt (lt_of_le_of_ne hm.1 (Ne.symm ht0)) (by linarith)
        have hTu1 : T u1 < t := by
          rw [← hTθ t ht]; exact hT_strictMono hu1_mem hm hu1_lt
        refine ⟨min (t - T u1) (T u2 - t), lt_min (sub_pos.mpr hTu1) (sub_pos.mpr hTu2), fun s hs hdist => ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist
        have hs_gt : T u1 < T (θ s) := by
          rw [hTθ s hs]; linarith [min_le_left (t - T u1) (T u2 - t)]
        have hs_lt : T (θ s) < T u2 := by
          rw [hTθ s hs]; linarith [min_le_right (t - T u1) (T u2 - t)]
        have hθs_gt : u1 < θ s := by
          by_contra hle; push_neg at hle
          linarith [hT_strictMono.monotoneOn (hθ_mem s hs) hu1_mem hle]
        have hθs_lt : θ s < u2 := by
          by_contra hge; push_neg at hge
          linarith [hT_strictMono.monotoneOn hu2_mem (hθ_mem s hs) hge]
        rw [Real.dist_eq, abs_lt]
        have hlo : θ t - ε / 2 ≤ u1 := le_max_right _ _
        have hhi : u2 ≤ θ t + ε / 2 := min_le_right _ _
        constructor <;> linarith
    have hcomp : HasDerivWithinAt θ (g (θ t)) (Set.Ici 0) t := by
      have hsub_slope : Filter.Tendsto (slope θ t)
          (nhdsWithin t (Set.Ici 0 \ {t})) (nhds (g (θ t))) := by
        have hθ_ne : ∀ᶠ s in nhdsWithin t (Set.Ici 0 \ {t}), θ s ≠ θ t := by
          filter_upwards [self_mem_nhdsWithin] with s ⟨hs0, hst⟩ heq
          exact hst (Set.mem_singleton_iff.mpr (by rw [← hTθ s hs0, heq, hTθ t ht]))
        have hθ_tend : Filter.Tendsto θ (nhdsWithin t (Set.Ici 0 \ {t})) (nhdsWithin (θ t) {θ t}ᶜ) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within θ ?_ hθ_ne
          exact (hcont_inv.mono (by intro s hs; exact hs.1)).tendsto
        have hT_sl : Filter.Tendsto (slope T (θ t)) (nhdsWithin (θ t) {θ t}ᶜ) (nhds (g (θ t))⁻¹) :=
          (hasDerivAt_iff_tendsto_slope).mp hinv_d
        have hinv_lim : Filter.Tendsto (fun s => (slope T (θ t) (θ s))⁻¹)
            (nhdsWithin t (Set.Ici 0 \ {t})) (nhds (g (θ t))) := by
          have := (hT_sl.comp hθ_tend).inv₀ hne
          simpa [inv_inv] using this
        refine hinv_lim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s ⟨hs0, _⟩
        simp only [slope_def_field, hTθ s hs0, hTθ t ht, inv_div]
      exact (hasDerivWithinAt_iff_tendsto_slope).mpr hsub_slope
    exact hcomp
  let W' : ℝ → Fin 2 → Fin 1 → ℝ := fun t r _ => if r = 0 then c * Real.sinh (θ t) else W0 1 0
  let a' : ℝ → Fin 2 → ℝ := fun t r => if r = 0 then c * Real.cosh (θ t) else -1
  refine ⟨W', a', ?_, ?_, ?_⟩
  · ext r k; fin_cases r <;> fin_cases k <;> simp [W', hθ_0, hsinh0, hW00]
  · ext r; fin_cases r <;> simp [a', hθ_0, hcosh0, ha00, ha01]
  · intro t ht r
    have hθ_t := hθ_deriv t ht
    have hpred : nnPred (W' t) (a' t) (fun _ : Fin 1 => (1 : ℝ)) =
        (Real.sqrt 2)⁻¹ * ((c * Real.cosh (θ t)) * (c * Real.sinh (θ t))) := by
      unfold nnPred vecDot relu
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, mul_one, W', a',
        ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      have hp0 : 0 ≤ c * Real.sinh (θ t) := by
        have h0_lt : 0 ≤ θ t := le_trans (le_of_lt hθ0_pos) (hθ_mem t ht).1
        exact mul_nonneg (le_of_lt hc_pos) (Real.sinh_nonneg_iff.mpr h0_lt)
      rw [max_eq_left hp0, max_eq_right (le_of_lt hW01), mul_zero, add_zero]
      norm_num
    have hres_eq : (Real.sqrt 2)⁻¹ * (nnPred (W' t) (a' t) (fun _ : Fin 1 => (1 : ℝ)) -
        1 / (2 * Real.sqrt 2)) = -g (θ t) := by
      rw [hpred]
      have hs2 : Real.sinh (2 * θ t) = 2 * Real.sinh (θ t) * Real.cosh (θ t) := Real.sinh_two_mul (θ t)
      unfold g
      rw [hs2]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [ne_of_gt hsq2_pos]
      ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hres_mul : -(Real.sqrt 2)⁻¹ * (nnPred (W' t) (a' t) (fun _ : Fin 1 => (1 : ℝ)) - 1 / (2 * Real.sqrt 2)) = g (θ t) := by
      linarith [hres_eq]
    fin_cases r
    · constructor
      · refine hasDerivWithinAt_pi.mpr fun k => ?_; fin_cases k
        have hd : HasDerivWithinAt (fun s => c * Real.sinh (θ s))
            (c * Real.cosh (θ t) * g (θ t)) (Set.Ici 0) t :=
          (((Real.hasDerivAt_sinh (θ t)).comp_hasDerivWithinAt t hθ_t).const_mul c).congr_deriv (by ring)
        refine (show HasDerivWithinAt (fun s => W' s 0 0) _ (Set.Ici 0) t by simpa [W'] using hd).congr_deriv ?_
        unfold gradW
        simp only [Fin.sum_univ_one, mul_one, W', a', ite_true, vecDot, Nat.cast_ofNat]
        have hp0 : 0 ≤ c * Real.sinh (θ t) :=
          mul_nonneg (le_of_lt hc_pos) (Real.sinh_nonneg_iff.mpr (le_trans (le_of_lt hθ0_pos) (hθ_mem t ht).1))
        simp only [reluInd, hp0, ite_true, mul_one]
        calc c * Real.cosh (θ t) * g (θ t)
            = c * Real.cosh (θ t) * (-(Real.sqrt 2)⁻¹ * (nnPred (W' t) (a' t) (fun _ => 1) - 1 / (2 * Real.sqrt 2))) := by
              rw [hres_mul]
          _ = _ := by
              dsimp only [W', a']
              have hz : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
              rw [if_pos hz, if_pos hz, if_pos hp0]; ring
      · have hd : HasDerivWithinAt (fun s => c * Real.cosh (θ s))
            (c * Real.sinh (θ t) * g (θ t)) (Set.Ici 0) t :=
          (((Real.hasDerivAt_cosh (θ t)).comp_hasDerivWithinAt t hθ_t).const_mul c).congr_deriv (by ring)
        refine (show HasDerivWithinAt (fun s => a' s 0) _ (Set.Ici 0) t by simpa [a'] using hd).congr_deriv ?_
        unfold gradA
        simp only [Fin.sum_univ_one, mul_one, W', ite_true, vecDot, relu, Nat.cast_ofNat]
        have hp0 : 0 ≤ c * Real.sinh (θ t) :=
          mul_nonneg (le_of_lt hc_pos) (Real.sinh_nonneg_iff.mpr (le_trans (le_of_lt hθ0_pos) (hθ_mem t ht).1))
        change c * Real.sinh (θ t) * g (θ t) =
          -((Real.sqrt 2)⁻¹ * ((nnPred (W' t) (a' t) (fun _ => 1) - 1 / (2 * Real.sqrt 2)) * max (c * Real.sinh (θ t)) 0))
        rw [max_eq_left hp0]
        calc c * Real.sinh (θ t) * g (θ t)
            = c * Real.sinh (θ t) * (-(Real.sqrt 2)⁻¹ * (nnPred (W' t) (a' t) (fun _ => 1) - 1 / (2 * Real.sqrt 2))) := by
              rw [hres_mul]
          _ = _ := by dsimp only [W', a']; ring
    · constructor
      · refine hasDerivWithinAt_pi.mpr fun k => ?_; fin_cases k
        have hd : HasDerivWithinAt (fun s => W' s 1 0) 0 (Set.Ici 0) t := by
          have : (fun s => W' s 1 0) = fun _ => W0 1 0 := funext fun _ => by simp [W']
          rw [this]; exact hasDerivWithinAt_const t _ _
        refine hd.congr_deriv ?_
        unfold gradW; simp [W', vecDot, reluInd, not_le_of_gt hW01]
      · have hd : HasDerivWithinAt (fun s => a' s 1) 0 (Set.Ici 0) t := by
          have : (fun s => a' s 1) = fun _ => (-1 : ℝ) := funext fun _ => by simp [a']
          rw [this]; exact hasDerivWithinAt_const t _ _
        refine hd.congr_deriv ?_
        unfold gradA; simp [W', vecDot, relu, max_eq_right (le_of_lt hW01)]

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  let y : Fin 1 → ℝ := fun _ => 1 / (2 * Real.sqrt 2)
  let δ : ℝ := 1 / 2000
  have hlam : minEig (gramInf x) = 1 / 2 := ce_minEig_gramInf
  have hres := h 1 1 2 x y δ Nat.one_pos Nat.one_pos (by norm_num)
    (by norm_num [δ]) (by norm_num [δ])
    (fun _ => by simp [x, vecNormSq])
    (by rw [hlam]; norm_num)
  let SW : Set (Fin 2 → Fin 1 → ℝ) :=
    { W0 | W0 0 0 ∈ Set.Ico (15 / 32 : ℝ) (1 / 2) ∧ W0 1 0 < 0 }
  let SA : Set (Fin 2 → ℝ) := { a0 | a0 0 = 1 ∧ a0 1 = -1 }
  let Bad := SW ×ˢ SA
  have hSW_meas : MeasurableSet SW := by
    have hm0 : Measurable (fun W0 : Fin 2 → Fin 1 → ℝ => W0 0 0) :=
      (measurable_pi_apply (a := (0 : Fin 1))).comp (measurable_pi_apply (a := (0 : Fin 2)))
    have hm1 : Measurable (fun W0 : Fin 2 → Fin 1 → ℝ => W0 1 0) :=
      (measurable_pi_apply (a := (0 : Fin 1))).comp (measurable_pi_apply (a := (1 : Fin 2)))
    exact (hm0 measurableSet_Ico).inter (hm1 measurableSet_Iio)
  have hSA_meas : MeasurableSet SA :=
    ((measurable_pi_apply (0 : Fin 2)) (measurableSet_singleton 1)).inter
      ((measurable_pi_apply (1 : Fin 2)) (measurableSet_singleton (-1)))
  have hBad_meas : MeasurableSet Bad := hSW_meas.prod hSA_meas
  let Good : Set ((Fin 2 → Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
    { p | ∀ (W : ℝ → Fin 2 → Fin 1 → ℝ) (a : ℝ → Fin 2 → ℝ) (t : ℝ),
        0 ≤ t → IsGFJointTrans x y p.1 p.2 W a →
        (∀ s : ℝ, 0 ≤ s → s ≤ t → minEig (gramMatJoint x (W s) (a s)) ≥ minEig (gramInf x) / 2) →
        (∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ r : Fin 2,
          vecNorm (fun k => W s r k - p.1 r k) ≤ jointRw 1 (minEig (gramInf x)) δ) →
        ∀ j : Fin 2, ∀ r : Fin 2,
          |a t j - p.2 r| ≤ jointRaPrime 1 2 (minEig (gramInf x)) δ y (fun i => nnPred p.1 p.2 (x i)) }
  have hsub : Good ⊆ Badᶜ := by
    intro p hp hbad
    obtain ⟨⟨hw0_mem, hw1_neg⟩, ⟨ha00, ha01⟩⟩ := hbad
    have hw0_pos : 0 < p.1 0 0 := lt_of_lt_of_le (by norm_num) hw0_mem.1
    obtain ⟨W, a, hode⟩ := exists_joint_gf_1d_inc (p.1 0 0) hw0_pos hw0_mem.2 p.1 p.2 rfl ha00 ha01 hw1_neg
    have hH0 : gramMatJoint x p.1 p.2 = fun _ _ => (1 / 2 : ℝ) := by
      ext i j; fin_cases i; fin_cases j
      unfold gramMatJoint
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, x, vecDot, mul_one, ha00,
        le_of_lt hw0_pos, and_self, ite_true, not_le_of_gt hw1_neg, ite_false]
      norm_num
    have hviol := hp W a 0 le_rfl hode
      (fun s hs1 hs2 => by
        have hs0 : s = 0 := le_antisymm hs2 hs1
        subst hs0; rw [hode.1, hode.2.1, hH0, ce_minEig_const, hlam]; norm_num)
      (fun s hs1 hs2 r => by
        have hs0 : s = 0 := le_antisymm hs2 hs1
        subst hs0; rw [hode.1, hlam]; unfold jointRw
        have : 0 ≤ Real.sqrt (2 * Real.pi) * (1 / 2) * δ / (32 * (1 : ℝ) ^ 2) := by positivity
        simpa [vecNorm, vecNormSq] using this)
      1 0
    rw [hode.2.1, ha00, ha01] at hviol
    have hlhs : |(-1 : ℝ) - 1| = 2 := by norm_num
    rw [hlhs] at hviol
    have hu0 : nnPred p.1 p.2 (x 0) = (Real.sqrt 2)⁻¹ * p.1 0 0 := by
      unfold nnPred vecDot relu
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, x, mul_one, ha00, ha01,
        max_eq_left (le_of_lt hw0_pos), max_eq_right (le_of_lt hw1_neg)]
      norm_num
    have hdiff : vecNorm (fun i => y i - nnPred p.1 p.2 (x i)) ≤ 1 / (32 * Real.sqrt 2) := by
      unfold vecNorm vecNormSq
      simp only [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, y, hu0]
      have heq : 1 / (2 * Real.sqrt 2) - (Real.sqrt 2)⁻¹ * p.1 0 0 =
          (1 / 2 - p.1 0 0) / Real.sqrt 2 := by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      rw [heq, abs_of_nonneg (div_nonneg (by linarith [hw0_mem.2]) (Real.sqrt_nonneg 2))]
      have hnum : 1 / 2 - p.1 0 0 ≤ 1 / 32 := by linarith [hw0_mem.1]
      calc (1 / 2 - p.1 0 0) / Real.sqrt 2
          ≤ (1 / 32) / Real.sqrt 2 := div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg 2)
        _ = 1 / (32 * Real.sqrt 2) := by ring
    have hlog_lt : Real.log ((2 * 1 : ℝ) / δ) < 9 := by
      have harg : (2 * 1 : ℝ) / δ = 4000 := by norm_num [δ]
      rw [harg]
      refine (Real.log_lt_iff_lt_exp (by norm_num)).mpr ?_
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2.7 : ℝ) ^ 9 < (Real.exp 1) ^ 9 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have hsqrt_log : Real.sqrt (Real.log ((2 * 1 : ℝ) / δ)) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    have hRa_lt : jointRaPrime 1 2 (minEig (gramInf x)) δ y (fun i => nnPred p.1 p.2 (x i)) < 3 / 4 := by
      unfold jointRaPrime
      rw [hlam]
      have hsq2 : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      have hsimp : 8 * Real.sqrt (1 : ℝ) * vecNorm (fun i => y i - nnPred p.1 p.2 (x i)) *
          Real.sqrt (Real.log ((2 * 1 : ℝ) / δ)) / (Real.sqrt (2 : ℝ) * (1 / 2)) =
          16 * (vecNorm (fun i => y i - nnPred p.1 p.2 (x i)) * Real.sqrt 2) *
            Real.sqrt (Real.log ((2 * 1 : ℝ) / δ)) / 2 := by
        rw [Real.sqrt_one, mul_one]
        have hsq2_eq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        field_simp [ne_of_gt hsq2]
        ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      change 8 * Real.sqrt (1 : ℝ) * vecNorm (fun i => y i - nnPred p.1 p.2 (x i)) *
        Real.sqrt (Real.log ((2 * 1 : ℝ) / δ)) / (Real.sqrt (2 : ℝ) * (1 / 2)) < 3 / 4
      rw [hsimp]
      have h1 : vecNorm (fun i => y i - nnPred p.1 p.2 (x i)) * Real.sqrt 2 ≤ 1 / 32 := by
        have := mul_le_mul_of_nonneg_right hdiff (le_of_lt hsq2)
        have hcanc : 1 / (32 * Real.sqrt 2) * Real.sqrt 2 = 1 / 32 := by field_simp [ne_of_gt hsq2]
        linarith
      have h2 : 0 ≤ vecNorm (fun i => y i - nnPred p.1 p.2 (x i)) * Real.sqrt 2 :=
        mul_nonneg (vecNorm_nonneg _) (le_of_lt hsq2)
      have hprod : (vecNorm (fun i => y i - nnPred p.1 p.2 (x i)) * Real.sqrt 2) *
          Real.sqrt (Real.log ((2 * 1 : ℝ) / δ)) < (1 / 32) * 3 := by
        calc (vecNorm (fun i => y i - nnPred p.1 p.2 (x i)) * Real.sqrt 2) *
              Real.sqrt (Real.log ((2 * 1 : ℝ) / δ))
            ≤ (1 / 32) * Real.sqrt (Real.log ((2 * 1 : ℝ) / δ)) :=
              mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ < (1 / 32) * 3 := by linarith
      linarith
    linarith
  have hpdf_lb : ∀ z ∈ Set.Ico (15 / 32 : ℝ) (1 / 2), (1 / 6 : ℝ) ≤ gaussianPDFReal 0 1 z := by
    intro z hz
    unfold gaussianPDFReal
    have hsq_le : z ^ 2 ≤ 1 / 4 := by nlinarith [hz.1, hz.2]
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0))) := by
      have : -(1 / 2 : ℝ) ≤ -(z - 0) ^ 2 / (2 * (1 : ℝ≥0)) := by push_cast; linarith
      have h1 : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0))) :=
        Real.exp_le_exp.mpr this
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
      linarith
    have hcoef_ge : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by
      push_cast; rw [mul_one, le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))]
      have : Real.sqrt (2 * Real.pi) ≤ 3 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
      linarith
    nlinarith
  have hIco_prob : (1 / 192 : ℝ) ≤ (gaussianReal 0 1).real (Set.Ico (15 / 32 : ℝ) (1 / 2)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, Measure.real,
      withDensity_apply _ measurableSet_Ico]
    have hle : ∫⁻ _ in Set.Ico (15 / 32 : ℝ) (1 / 2), ENNReal.ofReal (1 / 6) ≤
        ∫⁻ z in Set.Ico (15 / 32 : ℝ) (1 / 2), gaussianPDF 0 1 z := by
      refine setLIntegral_mono' measurableSet_Ico fun z hz => ?_
      exact ENNReal.ofReal_le_ofReal (hpdf_lb z hz)
    have hconst : ∫⁻ _ in Set.Ico (15 / 32 : ℝ) (1 / 2), ENNReal.ofReal (1 / 6) =
        ENNReal.ofReal (1 / 192) := by
      rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; norm_num
    have hfin : (∫⁻ z in Set.Ico (15 / 32 : ℝ) (1 / 2), gaussianPDF 0 1 z) ≠ ⊤ := by
      have hprob : (volume.withDensity (gaussianPDF 0 1)) (Set.Ico (15 / 32 : ℝ) (1 / 2)) ≤ 1 := by
        rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
        exact prob_le_one
      rw [withDensity_apply _ measurableSet_Ico] at hprob
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hprob
    have hreal := ENNReal.toReal_mono hfin (hconst ▸ hle)
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 192)] using hreal
  have hSW_prob : (1 / 384 : ℝ) ≤ (wInitLaw 2 1).real SW := by
    have hset : SW = Set.univ.pi (fun r : Fin 2 =>
        Set.univ.pi (fun _ : Fin 1 => if r = 0 then Set.Ico (15 / 32 : ℝ) (1 / 2) else Set.Iio 0)) := by
      ext W0; simp only [SW, Set.mem_setOf_eq, Set.mem_univ_pi, Fin.forall_fin_two, Fin.forall_fin_one]
      simp
    rw [hset]; unfold wInitLaw
    rw [Measure.real, Measure.pi_pi, Fin.prod_univ_two]
    have h0 : (stdGauss 1) (Set.univ.pi fun _ : Fin 1 => Set.Ico (15 / 32 : ℝ) (1 / 2)) =
        (gaussianReal 0 1) (Set.Ico (15 / 32 : ℝ) (1 / 2)) := by
      unfold stdGauss; rw [Measure.pi_pi, Fin.prod_univ_one]
    have h1 : (stdGauss 1) (Set.univ.pi fun _ : Fin 1 => Set.Iio (0 : ℝ)) =
        (gaussianReal 0 1) (Set.Iio 0) := by
      unfold stdGauss; rw [Measure.pi_pi, Fin.prod_univ_one]
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, h0, h1, ENNReal.toReal_mul]
    have h0r : (1 / 192 : ℝ) ≤ ((gaussianReal 0 1) (Set.Ico (15 / 32 : ℝ) (1 / 2))).toReal := hIco_prob
    have h1r : ((gaussianReal 0 1) (Set.Iio 0)).toReal = 1 / 2 := gaussianReal_Iio_zero_eq_half
    rw [h1r]; linarith
  have hSA_prob : (aInitLaw 2).real SA = 1 / 4 := by
    have hset : SA = Set.univ.pi (fun r : Fin 2 => if r = 0 then ({1} : Set ℝ) else {-1}) := by
      ext a0; simp only [SA, Set.mem_setOf_eq, Set.mem_univ_pi, Fin.forall_fin_two]; simp
    rw [hset]; unfold aInitLaw
    rw [Measure.real, Measure.pi_pi, Fin.prod_univ_two]
    have hr1 : rademacherLaw {1} = (1 / 2 : ℝ≥0∞) := by
      unfold rademacherLaw
      simp [Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)), show (1 : ℝ) ≠ -1 by norm_num]
    have hr2 : rademacherLaw {-1} = (1 / 2 : ℝ≥0∞) := by
      unfold rademacherLaw
      simp [Measure.dirac_apply' _ (measurableSet_singleton (-1 : ℝ)), show (-1 : ℝ) ≠ 1 by norm_num]
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, hr1, hr2, ENNReal.toReal_mul]
    norm_num
  have hBad_prob : (1 / 1536 : ℝ) ≤ (initLaw 2 1).real Bad := by
    unfold initLaw Bad
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    change (1 / 1536 : ℝ) ≤ (wInitLaw 2 1).real SW * (aInitLaw 2).real SA
    rw [hSA_prob]; linarith
  have hcompl : (initLaw 2 1).real Badᶜ ≤ 1 - 1 / 1536 := by
    rw [probReal_compl_eq_one_sub hBad_meas]; linarith
  have hgood_le := (measureReal_mono hsub (μ := initLaw 2 1)).trans hcompl
  have : (initLaw 2 1).real Good ≥ 1 - δ := hres
  norm_num [δ] at hgood_le this
  linarith

-- ============================================================================
-- Refutation of claim_7 (Lemma A.6, probabilistic context without extra
-- deterministic premises H(0) >= 3*lam0/4, stability ball, max inner product)
-- ============================================================================

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  let y : Fin 1 → ℝ := fun _ => 0
  let δ : ℝ := 1 / 4
  have hlam : minEig (gramInf x) = 1 / 2 := ce_minEig_gramInf
  have hres := h 1 1 1 x y δ Nat.one_pos Nat.one_pos Nat.one_pos
    (by norm_num [δ]) (by norm_num [δ])
    (fun _ => by simp [x, vecNormSq])
    (by rw [hlam]; norm_num)
  let Good : Set ((Fin 1 → Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    { p | ∀ (W : ℝ → Fin 1 → Fin 1 → ℝ) (a : ℝ → Fin 1 → ℝ),
        let u0 := fun i => nnPred p.1 p.2 (x i)
        IsGFJointTrans x y p.1 p.2 W a →
        jointRwPrime 1 1 (minEig (gramInf x)) y u0 < jointRw 1 (minEig (gramInf x)) δ →
        jointRaPrime 1 1 (minEig (gramInf x)) δ y u0 < jointRa 1 (minEig (gramInf x)) →
        ∀ t : ℝ, 0 ≤ t →
          minEig (gramMatJoint x (W t) (a t)) ≥ minEig (gramInf x) / 2 ∧
          (∀ r : Fin 1, vecNorm (fun k => W t r k - p.1 r k) ≤
            jointRwPrime 1 1 (minEig (gramInf x)) y u0) ∧
          (∀ r : Fin 1, |a t r - p.2 r| ≤ jointRaPrime 1 1 (minEig (gramInf x)) δ y u0) ∧
          vecNormSq (fun i => y i - nnPred (W t) (a t) (x i)) ≤
            Real.exp (-minEig (gramInf x) * t) * vecNormSq (fun i => y i - u0 i) }
  have hsub : Good ⊆ { p : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → ℝ) | 0 ≤ vecDot (p.1 0) (x 0) } := by
    intro p hp
    by_contra hneg
    have hneg' : vecDot (p.1 0) (x 0) < 0 := lt_of_not_ge hneg
    have hpred0 : nnPred p.1 p.2 (x 0) = 0 := by
      unfold nnPred relu
      simp [Fin.sum_univ_one, max_eq_right (le_of_lt hneg')]
    have hode : IsGFJointTrans x y p.1 p.2 (fun _ => p.1) (fun _ => p.2) := by
      refine ⟨rfl, rfl, fun t _ r => ?_⟩
      fin_cases r
      constructor
      · refine (hasDerivWithinAt_const t (Set.Ici 0) (p.1 0)).congr_deriv ?_
        funext k; unfold gradW; simp [Fin.sum_univ_one, hpred0, y]
      · refine (hasDerivWithinAt_const t (Set.Ici 0) (p.2 0)).congr_deriv ?_
        unfold gradA; simp [Fin.sum_univ_one, hpred0, y]
    have hRw_lt : jointRwPrime 1 1 (minEig (gramInf x)) y (fun i => nnPred p.1 p.2 (x i)) <
        jointRw 1 (minEig (gramInf x)) δ := by
      unfold jointRwPrime jointRw
      have hu : (fun i : Fin 1 => y i - nnPred p.1 p.2 (x i)) = 0 := by
        funext i; fin_cases i; simp [y, hpred0]
      rw [hu, show vecNorm (0 : Fin 1 → ℝ) = 0 by simp [vecNorm, vecNormSq], hlam]
      norm_num [δ]; positivity
    have hRa_lt : jointRaPrime 1 1 (minEig (gramInf x)) δ y (fun i => nnPred p.1 p.2 (x i)) <
        jointRa 1 (minEig (gramInf x)) := by
      unfold jointRaPrime jointRa
      have hu : (fun i : Fin 1 => y i - nnPred p.1 p.2 (x i)) = 0 := by
        funext i; fin_cases i; simp [y, hpred0]
      rw [hu, show vecNorm (0 : Fin 1 → ℝ) = 0 by simp [vecNorm, vecNormSq], hlam]
      norm_num [δ]
    have hmin := (hp (fun _ => p.1) (fun _ => p.2) hode hRw_lt hRa_lt 0 le_rfl).1
    have hgm : gramMatJoint x p.1 p.2 = fun _ _ => (0 : ℝ) := by
      ext i j; fin_cases i; fin_cases j
      unfold gramMatJoint; simp [not_le_of_gt hneg']
    rw [hgm, ce_minEig_const, hlam] at hmin
    linarith
  have hmeas : (initLaw 1 1).real { p : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → ℝ) | 0 ≤ vecDot (p.1 0) (x 0) } = 1 / 2 := by
    have hprod : { p : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → ℝ) | 0 ≤ vecDot (p.1 0) (x 0) } =
        { W0 : Fin 1 → Fin 1 → ℝ | 0 ≤ vecDot (W0 0) (x 0) } ×ˢ Set.univ := by
      ext p; simp
    rw [hprod]; unfold initLaw
    rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]
    have hmp := measurePreserving_eval (fun _ : Fin 1 => stdGauss 1) (0 : Fin 1)
    have hms : MeasurableSet { w : Fin 1 → ℝ | 0 ≤ vecDot w (x 0) } :=
      measurableSet_le measurable_const (measurable_vecDot_right (x 0))
    change (wInitLaw 1 1).real ((Function.eval (0 : Fin 1)) ⁻¹' { w : Fin 1 → ℝ | 0 ≤ vecDot w (x 0) }) = 1 / 2
    rw [Measure.real, ← Measure.map_apply hmp.measurable hms,
      show Measure.map (Function.eval (0 : Fin 1)) (wInitLaw 1 1) = stdGauss 1 from hmp.map_eq]
    exact stdGauss_prob_nonneg_eq_half (x 0) (by simp [x, vecNormSq])
  have hle := (measureReal_mono hsub (μ := initLaw 1 1)).trans_eq hmeas
  have : (initLaw 1 1).real Good ≥ 1 - δ := hres
  norm_num [δ] at hle this
  linarith

-- === MODULE: M03_Claim3.lean ===
-- Pointwise algebraic consequence of unique right-derivative at any t >= 0:
-- gradW(x, y, a t, W t, r, k) = gradA(x, y, W t, a t, r) for all r and k.
lemma printed_ode_grad_eq {n d m : ℕ} {x : Fin n → Fin d → ℝ} {y : Fin n → ℝ}
    {W0 : Fin m → Fin d → ℝ} {a0 : Fin m → ℝ}
    {W : ℝ → Fin m → Fin d → ℝ} {a : ℝ → Fin m → ℝ}
    (hode : IsGFJointTransPrinted x y W0 a0 W a)
    {t : ℝ} (ht : 0 ≤ t) (r : Fin m) (k : Fin d) :
    gradW x y (a t) (W t) r k = gradA x y (W t) (a t) r := by
  have ⟨h1, h2⟩ := hode.2.2.2 t ht r
  have h1k := (hasDerivWithinAt_pi.mp h1) k
  have h2k := (hasDerivWithinAt_pi.mp h2) k
  have huniq : UniqueDiffWithinAt ℝ (Set.Ici 0) t :=
    (uniqueDiffOn_Ici (0 : ℝ)) t ht
  have h1eq := h1k.derivWithin huniq
  have h2eq := h2k.derivWithin huniq
  linarith

-- Define gVec(W, a, x, y, r, k) = sum_i (u_i - y_i) * x_{i,k} * 1{W_r · x_i >= 0}
noncomputable def gVec {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W : Fin m → Fin d → ℝ) (a : Fin m → ℝ) (r : Fin m) (k : Fin d) : ℝ :=
  ∑ i : Fin n, (nnPred W a (x i) - y i) * x i k * reluInd (vecDot (W r) (x i))

lemma gradW_eq_gVec {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W : Fin m → Fin d → ℝ) (a : Fin m → ℝ) (r : Fin m) (k : Fin d) :
    gradW x y a W r k = (Real.sqrt (m : ℝ))⁻¹ * (a r * gVec x y W a r k) := by
  unfold gradW gVec
  congr 1; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

lemma gradA_eq_dot_gVec {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W : Fin m → Fin d → ℝ) (a : Fin m → ℝ) (r : Fin m) :
    gradA x y W a r = (Real.sqrt (m : ℝ))⁻¹ * vecDot (W r) (gVec x y W a r) := by
  unfold gradA vecDot gVec
  congr 1
  calc ∑ i : Fin n, (nnPred W a (x i) - y i) * relu (vecDot (W r) (x i))
      = ∑ i : Fin n, ∑ k : Fin d, W r k * ((nnPred W a (x i) - y i) * x i k * reluInd (vecDot (W r) (x i))) := by
        apply Finset.sum_congr rfl; intro i _
        have hrelu : relu (vecDot (W r) (x i)) = vecDot (W r) (x i) * reluInd (vecDot (W r) (x i)) := by
          unfold relu reluInd
          by_cases h : 0 ≤ vecDot (W r) (x i)
          · simp [max_eq_left h, h]
          · simp [max_eq_right (le_of_not_ge h), h]
        rw [hrelu]; unfold vecDot
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
    _ = ∑ k : Fin d, W r k * ∑ i : Fin n, (nnPred W a (x i) - y i) * x i k * reluInd (vecDot (W r) (x i)) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]

-- If vecDot (W t r) (gVec ... r) ≠ 0, then a t r = sum_k W t r k is forced!
lemma printed_ode_a_eq_sum_w {n d m : ℕ} (hm : 0 < m)
    {x : Fin n → Fin d → ℝ} {y : Fin n → ℝ}
    {W0 : Fin m → Fin d → ℝ} {a0 : Fin m → ℝ}
    {W : ℝ → Fin m → Fin d → ℝ} {a : ℝ → Fin m → ℝ}
    (hode : IsGFJointTransPrinted x y W0 a0 W a)
    {t : ℝ} (ht : 0 ≤ t) (r : Fin m)
    (hne : vecDot (W t r) (gVec x y (W t) (a t) r) ≠ 0) :
    a t r = ∑ k : Fin d, W t r k := by
  have hm_ne : (Real.sqrt (m : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)))
  have hcoord : ∀ k : Fin d, a t r * gVec x y (W t) (a t) r k =
      vecDot (W t r) (gVec x y (W t) (a t) r) := fun k => by
    have h := printed_ode_grad_eq hode ht r k
    rw [gradW_eq_gVec, gradA_eq_dot_gVec] at h
    exact mul_left_cancel₀ hm_ne h
  have har_ne : a t r ≠ 0 := by
    intro h0
    have hd : 0 < d := by
      by_contra hdz
      have : d = 0 := Nat.eq_zero_of_not_pos hdz
      subst this; exact hne (by simp [vecDot])
    have := hcoord ⟨0, hd⟩
    rw [h0, zero_mul] at this
    exact hne this.symm
  have hconst : ∀ k : Fin d, gVec x y (W t) (a t) r k =
      vecDot (W t r) (gVec x y (W t) (a t) r) / a t r := fun k =>
    (eq_div_iff har_ne).mpr (by linarith [hcoord k])
  have hdot : vecDot (W t r) (gVec x y (W t) (a t) r) =
      (∑ k : Fin d, W t r k) * (vecDot (W t r) (gVec x y (W t) (a t) r) / a t r) := by
    unfold vecDot
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; rw [hconst k]; rfl
  have h1 : vecDot (W t r) (gVec x y (W t) (a t) r) * a t r =
      vecDot (W t r) (gVec x y (W t) (a t) r) * ∑ k : Fin d, W t r k := by
    have := congrArg (· * a t r) hdot
    simp only [mul_assoc, div_mul_cancel₀ _ har_ne] at this
    calc vecDot (W t r) (gVec x y (W t) (a t) r) * a t r
        = (∑ k : Fin d, W t r k) * vecDot (W t r) (gVec x y (W t) (a t) r) := this
      _ = vecDot (W t r) (gVec x y (W t) (a t) r) * ∑ k : Fin d, W t r k := mul_comm _ _
  exact mul_left_cancel₀ hne h1

lemma continuous_vecDot_right {d : ℕ} (x : Fin d → ℝ) :
    Continuous (fun w : Fin d → ℝ => vecDot w x) :=
  cont_sum Finset.univ (f := fun (k : Fin d) (w : Fin d → ℝ) => w k * x k)
    fun k _ => (continuous_apply k).mul continuous_const

private lemma quad_zero_set_measure_zero {A B C : ℝ} (hA : A ≠ 0) :
    (gaussianReal 0 1) { t : ℝ | A * t ^ 2 + B * t + C = 0 } = 0 := by
  have hfin : { t : ℝ | A * t ^ 2 + B * t + C = 0 }.Finite := by
    let p : Polynomial ℝ :=
      Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hc2 := congrArg (fun q : Polynomial ℝ => q.coeff 2) hp0
      simp [p] at hc2
      exact hA hc2
    refine (p.roots.toFinset.finite_toSet).subset ?_
    intro t ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot]
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact ht
  have hsing : ∀ z ∈ { t : ℝ | A * t ^ 2 + B * t + C = 0 }, (gaussianReal 0 1) {z} = 0 :=
    fun z _ => gaussianReal_singleton_zero z
  have hsub_u : { t : ℝ | A * t ^ 2 + B * t + C = 0 } = ⋃ z : { t : ℝ | A * t ^ 2 + B * t + C = 0 }, ({z.1} : Set ℝ) := by
    ext t; simp
  haveI : Countable { t : ℝ | A * t ^ 2 + B * t + C = 0 } := hfin.countable.to_subtype
  rw [hsub_u]
  exact measure_iUnion_null fun z => hsing z.1 z.2

private lemma stdGauss_quad_cone_null {n d m : ℕ} (hm : 0 < m)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (a0 : Fin m → ℝ) (r : Fin m) (ha : a0 r ≠ 0)
    (Wrest : Fin m → Fin d → ℝ)
    (S : Finset (Fin n)) (i0 : Fin n) (hi0 : i0 ∈ S)
    (k0 : Fin d) (hxk0 : x i0 k0 ≠ 0) :
    (stdGauss d) { w : Fin d → ℝ |
      let W' : Fin m → Fin d → ℝ := Function.update Wrest r w
      (∀ i : Fin n, 0 < vecDot w (x i) ↔ i ∈ S) ∧
      (∀ i : Fin n, vecDot w (x i) ≠ 0) ∧
      vecDot w (gVec x y W' a0 r) = a0 r * gVec x y W' a0 r k0 } = 0 := by
  let b : Fin n → ℝ := fun i =>
    (Real.sqrt (m : ℝ))⁻¹ * ∑ r' ∈ Finset.univ.erase r, a0 r' * relu (vecDot (Wrest r') (x i)) - y i
  let gLin : (Fin d → ℝ) → Fin d → ℝ := fun w k =>
    ∑ i ∈ S, (b i + (Real.sqrt (m : ℝ))⁻¹ * a0 r * vecDot w (x i)) * x i k
  let Q : (Fin d → ℝ) → ℝ := fun w => vecDot w (gLin w) - a0 r * gLin w k0
  have hsub : { w : Fin d → ℝ |
      let W' : Fin m → Fin d → ℝ := Function.update Wrest r w
      (∀ i : Fin n, 0 < vecDot w (x i) ↔ i ∈ S) ∧
      (∀ i : Fin n, vecDot w (x i) ≠ 0) ∧
      vecDot w (gVec x y W' a0 r) = a0 r * gVec x y W' a0 r k0 } ⊆
      { w : Fin d → ℝ | Q w = 0 } := by
    intro w ⟨hS, hnz, heq⟩
    have hg_eq : ∀ k : Fin d, gVec x y (Function.update Wrest r w) a0 r k = gLin w k := by
      intro k
      unfold gVec gLin
      have hterm : ∀ i : Fin n,
          (nnPred (Function.update Wrest r w) a0 (x i) - y i) * x i k *
            reluInd (vecDot (Function.update Wrest r w r) (x i)) =
          if i ∈ S then (b i + (Real.sqrt (m : ℝ))⁻¹ * a0 r * vecDot w (x i)) * x i k else 0 := by
        intro i
        simp only [Function.update_self]
        by_cases hi : i ∈ S
        · have hpos : 0 < vecDot w (x i) := (hS i).mpr hi
          rw [reluInd, if_pos (le_of_lt hpos), if_pos hi, mul_one]
          congr 1
          unfold nnPred b
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
          simp only [Function.update_self, relu, max_eq_left (le_of_lt hpos)]
          have hrest : ∑ r' ∈ Finset.univ.erase r,
              a0 r' * max (vecDot (Function.update Wrest r w r') (x i)) 0 =
              ∑ r' ∈ Finset.univ.erase r, a0 r' * relu (vecDot (Wrest r') (x i)) := by
            apply Finset.sum_congr rfl; intro r' hr'
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]; rfl
          rw [hrest]; unfold relu; ring
        · have hnle : ¬ (0 ≤ vecDot w (x i)) := by
            intro hle
            exact hi ((hS i).mp (lt_of_le_of_ne hle (Ne.symm (hnz i))))
          simp only [hi, ite_false, reluInd, hnle, mul_zero]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    show vecDot w (gLin w) - a0 r * gLin w k0 = 0
    have h1 : vecDot w (gLin w) = vecDot w (gVec x y (Function.update Wrest r w) a0 r) := by
      unfold vecDot; apply Finset.sum_congr rfl; intro k _; rw [hg_eq k]
    rw [h1, ← hg_eq k0, heq, sub_self]
  refine measure_mono_null hsub ?_
  obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, (Nat.succ_pred_eq_of_pos (Fin.pos k0)).symm⟩
  subst hd'
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) k0
  have hmp : Measure.map e (stdGauss (d' + 1)) = (gaussianReal 0 1).prod (stdGauss d') := by
    unfold stdGauss
    exact (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (d' + 1) => gaussianReal 0 1) k0).map_eq
  have hQ_cont : Continuous Q := by
    have hgl : ∀ k : Fin (d' + 1), Continuous (fun w => gLin w k) := fun k =>
      cont_sum S fun i _ =>
        (continuous_const.add (continuous_const.mul (continuous_vecDot_right (x i)))).mul continuous_const
    exact (cont_sum Finset.univ fun k _ => (continuous_apply k).mul (hgl k)).sub
      (continuous_const.mul (hgl k0))
  have hQ_meas : MeasurableSet (e.symm ⁻¹' { w | Q w = 0 }) :=
    e.symm.measurable (hQ_cont.measurable (measurableSet_singleton 0))
  have hpre : e ⁻¹' (e.symm ⁻¹' { w | Q w = 0 }) = { w | Q w = 0 } := by ext w; simp
  rw [← hpre, ← Measure.map_apply e.measurable hQ_meas, hmp, Measure.prod_apply_symm hQ_meas]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w' => ?_)
  let ins : ℝ → Fin (d' + 1) → ℝ := fun t => k0.insertNth t w'
  let A : ℝ := (Real.sqrt (m : ℝ))⁻¹ * a0 r * ∑ i ∈ S, (x i k0) ^ 2
  have hA_ne : A ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)))) ha) ?_
    exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hxk0)
      (Finset.single_le_sum (fun i _ => sq_nonneg (x i k0)) hi0))
  let w0 : Fin (d' + 1) → ℝ := ins 0
  let B : ℝ := ∑ i ∈ S, ((b i + (Real.sqrt (m : ℝ))⁻¹ * a0 r * vecDot w0 (x i)) * x i k0 +
    (Real.sqrt (m : ℝ))⁻¹ * a0 r * x i k0 * vecDot w0 (x i)) -
    a0 r * ∑ i ∈ S, (Real.sqrt (m : ℝ))⁻¹ * a0 r * (x i k0) ^ 2
  let C : ℝ := Q w0
  have hpoly : ∀ t : ℝ, Q (ins t) = A * t ^ 2 + B * t + C := by
    intro t
    have hdot_ins : ∀ i : Fin (d' + 1) → ℝ, vecDot (ins t) i = vecDot w0 i + t * i k0 := by
      intro i; unfold vecDot
      have h1 : ∀ k : Fin (d' + 1), ins t k * i k = w0 k * i k + if k = k0 then t * i k0 else 0 := by
        intro k
        by_cases hk : k = k0
        · subst hk; simp [ins, w0, Fin.insertNth_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
          simp [ins, w0, Fin.insertNth_apply_succAbove, hk]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hgl_ins : ∀ k : Fin (d' + 1), gLin (ins t) k =
        gLin w0 k + t * ∑ i ∈ S, (Real.sqrt (m : ℝ))⁻¹ * a0 r * x i k0 * x i k := by
      intro k; unfold gLin
      simp_rw [hdot_ins (x _)]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hw_ins : vecDot (ins t) (gLin (ins t)) =
        vecDot w0 (gLin w0) +
        t * (∑ i ∈ S, (b i + (Real.sqrt (m : ℝ))⁻¹ * a0 r * vecDot w0 (x i)) * x i k0 +
          ∑ i ∈ S, (Real.sqrt (m : ℝ))⁻¹ * a0 r * x i k0 * vecDot w0 (x i)) +
        t ^ 2 * A := by
      rw [hdot_ins (gLin (ins t))]
      have h1 : vecDot w0 (gLin (ins t)) = vecDot w0 (gLin w0) +
          t * ∑ i ∈ S, (Real.sqrt (m : ℝ))⁻¹ * a0 r * x i k0 * vecDot w0 (x i) := by
        unfold vecDot
        simp_rw [hgl_ins, mul_add, Finset.sum_add_distrib]
        congr 1
        calc ∑ k : Fin (d' + 1), w0 k * (t * ∑ i ∈ S, (Real.sqrt (m : ℝ))⁻¹ * a0 r * x i k0 * x i k)
            = t * ∑ k : Fin (d' + 1), ∑ i ∈ S, w0 k * ((Real.sqrt (m : ℝ))⁻¹ * a0 r * x i k0 * x i k) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
              calc w0 k * (t * ∑ i ∈ S, (Real.sqrt (m : ℝ))⁻¹ * a0 r * x i k0 * x i k)
                  = t * (w0 k * ∑ i ∈ S, (Real.sqrt (m : ℝ))⁻¹ * a0 r * x i k0 * x i k) := by ring
                _ = t * ∑ i ∈ S, w0 k * ((Real.sqrt (m : ℝ))⁻¹ * a0 r * x i k0 * x i k) := by
                    rw [Finset.mul_sum]
          _ = t * ∑ i ∈ S, ∑ k : Fin (d' + 1), (Real.sqrt (m : ℝ))⁻¹ * a0 r * x i k0 * (w0 k * x i k) := by
              congr 1; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro k _; ring
          _ = t * ∑ i ∈ S, (Real.sqrt (m : ℝ))⁻¹ * a0 r * x i k0 * ∑ k : Fin (d' + 1), w0 k * x i k := by
              congr 1; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      rw [h1, hgl_ins k0]
      unfold gLin A
      have h2 : ∑ i ∈ S, (Real.sqrt (m : ℝ))⁻¹ * a0 r * x i k0 * x i k0 =
          (Real.sqrt (m : ℝ))⁻¹ * a0 r * ∑ i ∈ S, (x i k0) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [h2]; ring
    show vecDot (ins t) (gLin (ins t)) - a0 r * gLin (ins t) k0 = A * t ^ 2 + B * t + C
    rw [hw_ins, hgl_ins k0]
    simp only [C, B, Q]
    rw [Finset.sum_add_distrib]
    have hsq : ∑ i ∈ S, (Real.sqrt (m : ℝ))⁻¹ * a0 r * x i k0 * x i k0 =
        ∑ i ∈ S, (Real.sqrt (m : ℝ))⁻¹ * a0 r * (x i k0) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsq]
    ring
  change (gaussianReal 0 1) ((fun t => (t, w')) ⁻¹' (e.symm ⁻¹' { w | Q w = 0 })) = 0
  have hslice2 : (fun t => (t, w')) ⁻¹' (e.symm ⁻¹' { w | Q w = 0 }) =
      { t : ℝ | A * t ^ 2 + B * t + C = 0 } := by
    ext t; change Q (e.symm (t, w')) = 0 ↔ _
    have he : e.symm (t, w') = ins t := rfl
    rw [he, hpoly t]; rfl
  rw [hslice2]
  exact quad_zero_set_measure_zero hA_ne

private lemma stdGauss_hyperplane_null {d : ℕ} (x : Fin d → ℝ) (hx : vecNormSq x = 1) :
    (stdGauss d) { w : Fin d → ℝ | vecDot w x = 0 } = 0 := by
  have hlaw := hasLaw_vecDot_stdGauss x hx
  have hpre : { w : Fin d → ℝ | vecDot w x = 0 } = (fun w => vecDot w x) ⁻¹' {0} := rfl
  rw [hpre, ← Measure.map_apply (measurable_vecDot_right x) (measurableSet_singleton 0), hlaw.map_eq]
  exact gaussianReal_singleton_zero 0

private lemma measurableSet_badGrad {n d m : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (i0 : Fin n) (k0 : Fin d) :
    MeasurableSet ({ p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) |
      (∃ r : Fin m, 0 < vecDot (p.1 r) (x i0)) ∧
      (∀ r : Fin m, ∀ i : Fin n, vecDot (p.1 r) (x i) ≠ 0) ∧
      (∀ r : Fin m, vecDot (p.1 r) (gVec x y p.1 p.2 r) = p.2 r * gVec x y p.1 p.2 r k0) } ∩
      (Set.univ ×ˢ { a0 : Fin m → ℝ | ∀ r : Fin m, a0 r = 1 ∨ a0 r = -1 })) := by
  have hm_w : ∀ r : Fin m, Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => p.1 r) :=
    fun r => (measurable_pi_apply (a := r)).comp measurable_fst
  have hm_a : ∀ r : Fin m, Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => p.2 r) :=
    fun r => (measurable_pi_apply (a := r)).comp measurable_snd
  have hm_dot : ∀ r : Fin m, ∀ i : Fin n,
      Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => vecDot (p.1 r) (x i)) :=
    fun r i => (measurable_vecDot_right (x i)).comp (hm_w r)
  have hm1 : MeasurableSet { p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) |
      ∃ r : Fin m, 0 < vecDot (p.1 r) (x i0) } := by
    have : { p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) | ∃ r : Fin m, 0 < vecDot (p.1 r) (x i0) } =
        ⋃ r : Fin m, { p | 0 < vecDot (p.1 r) (x i0) } := by ext p; simp
    rw [this]; exact MeasurableSet.iUnion fun r => measurableSet_lt measurable_const (hm_dot r i0)
  have hm2 : MeasurableSet { p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) |
      ∀ r : Fin m, ∀ i : Fin n, vecDot (p.1 r) (x i) ≠ 0 } := by
    have : { p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) | ∀ r : Fin m, ∀ i : Fin n, vecDot (p.1 r) (x i) ≠ 0 } =
        ⋂ r : Fin m, ⋂ i : Fin n, { p | vecDot (p.1 r) (x i) = 0 }ᶜ := by ext p; simp
    rw [this]; exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun i =>
      (hm_dot r i (measurableSet_singleton (0 : ℝ))).compl
  have hm3 : MeasurableSet { p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) |
      ∀ r : Fin m, vecDot (p.1 r) (gVec x y p.1 p.2 r) = p.2 r * gVec x y p.1 p.2 r k0 } := by
    have : { p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) |
        ∀ r : Fin m, vecDot (p.1 r) (gVec x y p.1 p.2 r) = p.2 r * gVec x y p.1 p.2 r k0 } =
        ⋂ r : Fin m, { p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) |
          vecDot (p.1 r) (gVec x y p.1 p.2 r) = p.2 r * gVec x y p.1 p.2 r k0 } := by ext p; simp
    rw [this]; exact MeasurableSet.iInter fun r => by
      have hpr : ∀ i : Fin n, Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => nnPred p.1 p.2 (x i)) :=
        fun i => measurable_const.mul (meas_sum Finset.univ fun r' _ =>
          (hm_a r').mul ((continuous_id.max continuous_const).measurable.comp (hm_dot r' i)))
      have hri : ∀ i : Fin n, Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => reluInd (vecDot (p.1 r) (x i))) :=
        fun i => Measurable.ite (measurableSet_le measurable_const (hm_dot r i)) measurable_const measurable_const
      have hgm : ∀ k : Fin d, Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => gVec x y p.1 p.2 r k) :=
        fun k => meas_sum Finset.univ fun i _ => (((hpr i).sub measurable_const).mul measurable_const).mul (hri i)
      exact measurableSet_eq_fun
        (meas_sum Finset.univ fun k _ => ((measurable_pi_apply (a := k)).comp (hm_w r)).mul (hgm k))
        ((hm_a r).mul (hgm k0))
  have hmA : MeasurableSet (Set.univ ×ˢ { a0 : Fin m → ℝ | ∀ r : Fin m, a0 r = 1 ∨ a0 r = -1 } :
      Set ((Fin m → Fin d → ℝ) × (Fin m → ℝ))) :=
    MeasurableSet.univ.prod (by
      have : { a0 : Fin m → ℝ | ∀ r : Fin m, a0 r = 1 ∨ a0 r = -1 } =
          Set.univ.pi (fun _ : Fin m => ({1, -1} : Set ℝ)) := by ext a0; simp
      rw [this]; exact MeasurableSet.univ_pi fun _ => (measurableSet_singleton 1).union (measurableSet_singleton (-1)))
  exact (hm1.inter (hm2.inter hm3)).inter hmA

-- Theorem 3.3 under verbatim printed ODE IsGFJointTransPrinted
theorem prove_claim_3 : claim_3 := by
  intro C _
  refine ⟨1, by norm_num, ?_⟩
  intro n d m x y δ hn hd hm hδ0 hδ1 hx _ hlam hm_ge
  let lam0 := minEig (gramInf x)
  have hlam_le : lam0 ≤ 1 / 2 := minEig_gramInf_le_half hn x hx
  let i0 : Fin n := ⟨0, hn⟩
  have hxi0_nz : ∃ k0 : Fin d, x i0 k0 ≠ 0 := by
    by_contra hall; push_neg at hall
    have : vecNormSq (x i0) = 0 := by unfold vecNormSq; simp [hall]
    linarith [hx i0]
  obtain ⟨k0, hxk0⟩ := hxi0_nz
  let AllNeg : Set (Fin m → Fin d → ℝ) := { W0 | ∀ r : Fin m, vecDot (W0 r) (x i0) < 0 }
  let ZeroHyp : Set (Fin m → Fin d → ℝ) := ⋃ r : Fin m, ⋃ i : Fin n, { W0 | vecDot (W0 r) (x i) = 0 }
  let Aset : Set (Fin m → ℝ) := { a0 | ∀ r : Fin m, a0 r = 1 ∨ a0 r = -1 }
  let BadGrad : Set ((Fin m → Fin d → ℝ) × (Fin m → ℝ)) :=
    { p | (∃ r : Fin m, 0 < vecDot (p.1 r) (x i0)) ∧
      (∀ r : Fin m, ∀ i : Fin n, vecDot (p.1 r) (x i) ≠ 0) ∧
      (∀ r : Fin m, vecDot (p.1 r) (gVec x y p.1 p.2 r) = p.2 r * gVec x y p.1 p.2 r k0) }
  have hAllNeg_prob : (wInitLaw m d).real AllNeg ≤ δ := by
    have hset : AllNeg = Set.univ.pi (fun _ : Fin m => { w : Fin d → ℝ | vecDot w (x i0) < 0 }) := by
      ext W0; simp [AllNeg]
    rw [hset]; unfold wInitLaw
    rw [Measure.real, Measure.pi_pi]
    have hterm : ∀ _ : Fin m, (stdGauss d) { w : Fin d → ℝ | vecDot w (x i0) < 0 } = (1 / 2 : ℝ≥0∞) := by
      intro _
      have hr := stdGauss_prob_neg_eq_half (x i0) (hx i0)
      rw [Measure.real] at hr
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hr]
      have : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [this, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [Finset.prod_congr rfl fun r _ => hterm r, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have htoReal : ((1 / 2 : ℝ≥0∞) ^ m).toReal = (1 / 2 : ℝ) ^ m := by
      rw [ENNReal.toReal_pow]; norm_num
    rw [htoReal]
    have hm_log : Real.log (1 / δ) ≤ (m : ℝ) * Real.log 2 := by
      have h1 : Real.log (1 / δ) ≤ Real.log ((m : ℝ) / δ) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hm) (le_of_lt hδ0))
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hn)
      have h3 : lam0 ^ 4 * δ ^ 3 ≤ (1 / 2 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ (le_of_lt hlam) hlam_le 4)
          (pow_le_pow_left₀ (le_of_lt hδ0) hδ1 3) (by positivity) (by positivity)
      have h4 : 128 * Real.log ((m : ℝ) / δ) ≤ (m : ℝ) := by
        have hpos_d : 0 < lam0 ^ 4 * δ ^ 3 := by positivity
        have hlog_nn : 0 ≤ Real.log ((m : ℝ) / δ) :=
          Real.log_nonneg (by rw [one_le_div hδ0]; linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])
        have hnum : Real.log ((m : ℝ) / δ) ≤ 1 * (n : ℝ) ^ 6 * Real.log ((m : ℝ) / δ) := by nlinarith
        have hden : lam0 ^ 4 * δ ^ 3 ≤ 1 / 128 := by norm_num at h3; linarith
        linarith [div_le_div₀ (by positivity) hnum hpos_d hden]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    calc (1 / 2 : ℝ) ^ m = Real.exp (-((m : ℝ) * Real.log 2)) := by
          rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num,
            ← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, div_one]
  have hZero_null : (wInitLaw m d) ZeroHyp = 0 := by
    refine measure_iUnion_null fun r => measure_iUnion_null fun i => ?_
    have hmp := measurePreserving_eval (fun _ : Fin m => stdGauss d) r
    have hms : MeasurableSet { w : Fin d → ℝ | vecDot w (x i) = 0 } :=
      measurable_vecDot_right (x i) (measurableSet_singleton 0)
    change (wInitLaw m d) ((Function.eval r) ⁻¹' { w : Fin d → ℝ | vecDot w (x i) = 0 }) = 0
    rw [← Measure.map_apply hmp.measurable hms,
      show Measure.map (Function.eval r) (wInitLaw m d) = stdGauss d from hmp.map_eq]
    exact stdGauss_hyperplane_null (x i) (hx i)
  have hAset_ae : (aInitLaw m) Asetᶜ = 0 := by
    have hset : Aset = Set.univ.pi (fun _ : Fin m => ({1, -1} : Set ℝ)) := by ext a0; simp [Aset]
    have hm_A : MeasurableSet Aset := by
      rw [hset]; exact MeasurableSet.univ_pi fun _ => (measurableSet_singleton 1).union (measurableSet_singleton (-1))
    rw [prob_compl_eq_zero_iff hm_A, hset]; unfold aInitLaw
    rw [Measure.pi_pi]
    have hr : rademacherLaw ({1, -1} : Set ℝ) = 1 := by
      unfold rademacherLaw
      have hms : MeasurableSet ({1, -1} : Set ℝ) := (measurableSet_singleton 1).union (measurableSet_singleton (-1))
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hms,
        Set.indicator_of_mem (Set.mem_insert _ _),
        Set.indicator_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _)), Pi.one_apply, mul_one]
      exact ENNReal.add_halves 1
    simp [hr]
  have hBadGrad_null : ∀ a0 : Fin m → ℝ, (∀ r : Fin m, a0 r ≠ 0) →
      (wInitLaw m d) { W0 | (W0, a0) ∈ BadGrad } = 0 := by
    intro a0 ha0
    have hcov : { W0 | (W0, a0) ∈ BadGrad } ⊆
        ⋃ r : Fin m, ⋃ S : Finset (Fin n), ⋃ (_ : i0 ∈ S),
          { W0 | (∀ i : Fin n, 0 < vecDot (W0 r) (x i) ↔ i ∈ S) ∧
            (∀ i : Fin n, vecDot (W0 r) (x i) ≠ 0) ∧
            vecDot (W0 r) (gVec x y W0 a0 r) = a0 r * gVec x y W0 a0 r k0 } := by
      intro W0 ⟨⟨r, hr⟩, hnz, hgrad⟩
      let S : Finset (Fin n) := Finset.univ.filter (fun i => 0 < vecDot (W0 r) (x i))
      exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr
        ⟨by simp [S, hr], fun i => by simp [S], hnz r, hgrad r⟩⟩⟩
    refine measure_mono_null hcov (measure_iUnion_null fun r => measure_iUnion_null fun S =>
      measure_iUnion_null fun hi0 => ?_)
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
    subst hm'
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => Fin d → ℝ) r
    have hmp : Measure.map e (wInitLaw (m' + 1) d) = (stdGauss d).prod (wInitLaw m' d) := by
      unfold wInitLaw
      exact (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) => stdGauss d) r).map_eq
    let E : Set (Fin (m' + 1) → Fin d → ℝ) :=
      { W0 | (∀ i : Fin n, 0 < vecDot (W0 r) (x i) ↔ i ∈ S) ∧
        (∀ i : Fin n, vecDot (W0 r) (x i) ≠ 0) ∧
        vecDot (W0 r) (gVec x y W0 a0 r) = a0 r * gVec x y W0 a0 r k0 }
    have hE_meas : MeasurableSet E := by
      have hm1 : MeasurableSet { W0 : Fin (m' + 1) → Fin d → ℝ | ∀ i : Fin n, 0 < vecDot (W0 r) (x i) ↔ i ∈ S } := by
        have : { W0 : Fin (m' + 1) → Fin d → ℝ | ∀ i : Fin n, 0 < vecDot (W0 r) (x i) ↔ i ∈ S } =
            ⋂ i : Fin n, if i ∈ S then { W0 | 0 < vecDot (W0 r) (x i) } else { W0 | vecDot (W0 r) (x i) ≤ 0 } := by
          ext W0; simp only [Set.mem_setOf_eq, Set.mem_iInter]
          exact forall_congr' fun i => by by_cases hi : i ∈ S <;> simp [hi]
        rw [this]; exact MeasurableSet.iInter fun i => by
          split_ifs
          · exact measurableSet_lt measurable_const ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r))
          · exact measurableSet_le ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r)) measurable_const
      have hm2 : MeasurableSet { W0 : Fin (m' + 1) → Fin d → ℝ | ∀ i : Fin n, vecDot (W0 r) (x i) ≠ 0 } := by
        have : { W0 : Fin (m' + 1) → Fin d → ℝ | ∀ i : Fin n, vecDot (W0 r) (x i) ≠ 0 } =
            ⋂ i : Fin n, { W0 | vecDot (W0 r) (x i) = 0 }ᶜ := by ext W0; simp
        rw [this]; exact MeasurableSet.iInter fun i =>
          ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r) (measurableSet_singleton 0)).compl
      have hm3 : MeasurableSet { W0 : Fin (m' + 1) → Fin d → ℝ |
          vecDot (W0 r) (gVec x y W0 a0 r) = a0 r * gVec x y W0 a0 r k0 } := by
        have hgm : ∀ k : Fin d, Measurable (fun W0 : Fin (m' + 1) → Fin d → ℝ => gVec x y W0 a0 r k) := fun k =>
          meas_sum Finset.univ fun i _ => by
            have hpr : Measurable (fun W0 : Fin (m' + 1) → Fin d → ℝ => nnPred W0 a0 (x i)) :=
              measurable_const.mul (meas_sum Finset.univ fun r' _ =>
                measurable_const.mul ((continuous_id.max continuous_const).measurable.comp
                  ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r'))))
            have hri : Measurable (fun W0 : Fin (m' + 1) → Fin d → ℝ => reluInd (vecDot (W0 r) (x i))) :=
              Measurable.ite (measurableSet_le measurable_const
                ((measurable_vecDot_right (x i)).comp (measurable_pi_apply r)))
                measurable_const measurable_const
            exact ((hpr.sub measurable_const).mul measurable_const).mul hri
        have hm_wr : Measurable (fun W0 : Fin (m' + 1) → Fin d → ℝ => W0 r) := measurable_pi_apply (a := r)
        exact measurableSet_eq_fun
          (meas_sum Finset.univ fun k _ => ((measurable_pi_apply (a := k)).comp hm_wr).mul (hgm k))
          (measurable_const.mul (hgm k0))
      exact hm1.inter (hm2.inter hm3)
    have heE : MeasurableSet (e.symm ⁻¹' E) := e.symm.measurable hE_meas
    have hpre : e ⁻¹' (e.symm ⁻¹' E) = E := by ext W0; simp
    change (wInitLaw (m' + 1) d) E = 0
    rw [← hpre, ← Measure.map_apply e.measurable heE, hmp, Measure.prod_apply_symm heE]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun Wrest => ?_)
    dsimp only
    let W0rest : Fin (m' + 1) → Fin d → ℝ := Fin.insertNth (α := fun _ => Fin d → ℝ) r (0 : Fin d → ℝ) Wrest
    have hslice : (fun w => (w, Wrest)) ⁻¹' (e.symm ⁻¹' E) =
        { w : Fin d → ℝ |
          let W' : Fin (m' + 1) → Fin d → ℝ := Function.update W0rest r w
          (∀ i : Fin n, 0 < vecDot w (x i) ↔ i ∈ S) ∧
          (∀ i : Fin n, vecDot w (x i) ≠ 0) ∧
          vecDot w (gVec x y W' a0 r) = a0 r * gVec x y W' a0 r k0 } := by
      ext w
      have hupd : Function.update W0rest r w = r.insertNth w Wrest := by
        ext r' k
        by_cases hrr : r' = r
        · subst hrr; simp [W0rest, Fin.insertNth_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hrr
          simp [W0rest, Function.update_of_ne hrr, Fin.insertNth_apply_succAbove]
      change e.symm (w, Wrest) ∈ E ↔ _
      have he : e.symm (w, Wrest) = r.insertNth w Wrest := rfl
      rw [he, ← hupd]; simp [E]
    rw [hslice]
    exact stdGauss_quad_cone_null hm x y a0 r (ha0 r) W0rest S i0 hi0 k0 hxk0
  let TotalBad := (AllNeg ×ˢ Set.univ) ∪ (ZeroHyp ×ˢ Set.univ) ∪ (Set.univ ×ˢ Asetᶜ) ∪ (BadGrad ∩ (Set.univ ×ˢ Aset))
  have hm_BG : MeasurableSet (BadGrad ∩ (Set.univ ×ˢ Aset)) := measurableSet_badGrad x y i0 k0
  have hm_TB : MeasurableSet TotalBad := by
    have hm1 : MeasurableSet AllNeg := by
      have : AllNeg = ⋂ r : Fin m, { W0 | vecDot (W0 r) (x i0) < 0 } := by ext W0; simp [AllNeg]
      rw [this]; exact MeasurableSet.iInter fun r =>
        measurableSet_lt ((measurable_vecDot_right (x i0)).comp (measurable_pi_apply (a := r))) measurable_const
    have hm2 : MeasurableSet ZeroHyp := MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun i =>
      (measurable_vecDot_right (x i)).comp (measurable_pi_apply (a := r)) (measurableSet_singleton 0)
    have hm3 : MeasurableSet Asetᶜ := by
      refine MeasurableSet.compl ?_
      have : Aset = Set.univ.pi (fun _ : Fin m => ({1, -1} : Set ℝ)) := by ext a0; simp [Aset]
      rw [this]; exact MeasurableSet.univ_pi fun _ => (measurableSet_singleton 1).union (measurableSet_singleton (-1))
    exact (((hm1.prod MeasurableSet.univ).union (hm2.prod MeasurableSet.univ)).union
      (MeasurableSet.univ.prod hm3)).union hm_BG
  have hTB_le : (initLaw m d).real TotalBad ≤ δ := by
    have h1 : (initLaw m d).real (AllNeg ×ˢ Set.univ) ≤ δ := by
      unfold initLaw; rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]; exact hAllNeg_prob
    have h2 : (initLaw m d).real (ZeroHyp ×ˢ Set.univ) = 0 := by
      unfold initLaw; rw [Measure.real, Measure.prod_prod, hZero_null, zero_mul, ENNReal.toReal_zero]
    have h3 : (initLaw m d).real (Set.univ ×ˢ Asetᶜ) = 0 := by
      unfold initLaw; rw [Measure.real, Measure.prod_prod, hAset_ae, mul_zero, ENNReal.toReal_zero]
    have h4 : (initLaw m d).real (BadGrad ∩ (Set.univ ×ˢ Aset)) = 0 := by
      have h0 : (initLaw m d) (BadGrad ∩ (Set.univ ×ˢ Aset)) = 0 := by
        unfold initLaw; rw [Measure.prod_apply_symm hm_BG]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun a0 => ?_)
        dsimp only
        by_cases ha : a0 ∈ Aset
        · have hs : (fun W0 => (W0, a0)) ⁻¹' (BadGrad ∩ (Set.univ ×ˢ Aset)) = { W0 | (W0, a0) ∈ BadGrad } := by
            ext W0; simp [ha]
          rw [hs]; exact hBadGrad_null a0 fun r => by rcases ha r with h | h <;> linarith
        · have hs : (fun W0 => (W0, a0)) ⁻¹' (BadGrad ∩ (Set.univ ×ˢ Aset)) = ∅ := by
            ext W0; simp [ha]
          rw [hs, measure_empty]; rfl
      simp [Measure.real, h0]
    have hle1 := measureReal_union_le (μ := initLaw m d)
      ((AllNeg ×ˢ Set.univ) ∪ (ZeroHyp ×ˢ Set.univ) ∪ (Set.univ ×ˢ Asetᶜ)) (BadGrad ∩ (Set.univ ×ˢ Aset))
    have hle2 := measureReal_union_le (μ := initLaw m d)
      ((AllNeg ×ˢ Set.univ) ∪ (ZeroHyp ×ˢ Set.univ)) (Set.univ ×ˢ Asetᶜ)
    have hle3 := measureReal_union_le (μ := initLaw m d) (AllNeg ×ˢ Set.univ) (ZeroHyp ×ˢ Set.univ)
    linarith
  have hsub : TotalBadᶜ ⊆ { p : (Fin m → Fin d → ℝ) × (Fin m → ℝ) |
      ∀ (W : ℝ → Fin m → Fin d → ℝ) (a : ℝ → Fin m → ℝ),
        IsGFJointTransPrinted x y p.1 p.2 W a →
        ∀ t : ℝ, 0 ≤ t →
          vecNormSq (fun i => nnPred (W t) (a t) (x i) - y i) ≤
            Real.exp (-lam0 * t) * vecNormSq (fun i => nnPred p.1 p.2 (x i) - y i) } := by
    intro p hp W a hode
    exfalso
    simp only [TotalBad, Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_univ, and_true, true_and, not_or] at hp
    obtain ⟨⟨⟨hnotNeg, hnotZero⟩, haMem⟩, hnotBG⟩ := hp
    have hex_pos : ∃ r : Fin m, 0 < vecDot (p.1 r) (x i0) := by
      simp only [AllNeg, Set.mem_setOf_eq, not_forall, not_lt] at hnotNeg
      obtain ⟨r, hr⟩ := hnotNeg
      exact ⟨r, lt_of_le_of_ne hr (Ne.symm fun h0 =>
        hnotZero (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨i0, h0⟩⟩))⟩
    have hnz : ∀ r : Fin m, ∀ i : Fin n, vecDot (p.1 r) (x i) ≠ 0 := fun r i h0 =>
      hnotZero (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨i, h0⟩⟩)
    have hgrad : ∀ r : Fin m, vecDot (p.1 r) (gVec x y p.1 p.2 r) = p.2 r * gVec x y p.1 p.2 r k0 := fun r => by
      have h := printed_ode_grad_eq hode le_rfl r k0
      rw [hode.1, hode.2.1, gradW_eq_gVec, gradA_eq_dot_gVec] at h
      exact (mul_left_cancel₀ (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)))) h).symm
    exact hnotBG ⟨⟨hex_pos, hnz, hgrad⟩, not_not.mp haMem⟩
  have hge : 1 - δ ≤ (initLaw m d).real TotalBadᶜ := by
    rw [probReal_compl_eq_one_sub hm_TB]; linarith
  exact hge.trans (measureReal_mono hsub)

-- === MODULE: M04_Claim45.lean ===
private lemma tendsto_sum_fin {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun x => Finset.sum_insert hi
    rw [h1, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

-- ============================================================================
-- Proof of claim_4 (Lemma A.2, verbatim printed ODE IsGFJointTransPrinted)
-- Uses ||e(tau)||^2 - ||e(s)||^2 = (e(tau) + e(s)) · (u(tau) - u(s)) and the
-- algebraic identity a_r(tau) = sum_k W(tau, r, k) whenever w_r · g_r ≠ 0,
-- handling non-differentiable continuous a_r with zero extra regularity.
-- Note: the printed unsummed output-layer Gram matrix gramMatGPrinted is
-- defined verbatim in M00_Defs and proved PSD in M01_Helpers.gramMatGPrinted_psd.
-- ============================================================================

theorem prove_claim_4 : claim_4 := by
  intro n d m x y W0 a0 W a t hn _ hm ht hlam hode hmin
  let lam0 := minEig (gramInf x)
  let L : ℝ → ℝ := fun s =>
    Real.exp (lam0 * s) * vecNormSq (fun i => y i - nnPred (W s) (a s) (x i))
  have hcont_W : ∀ r k, ContinuousOn (fun s => W s r k) (Set.Icc 0 t) := fun r k s hs =>
    ((hasDerivWithinAt_pi.mp (hode.2.2.2 s hs.1 r).1) k).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hcont_a : ∀ r, ContinuousOn (fun s => a s r) (Set.Icc 0 t) := fun r =>
    (hode.2.2.1 r).mono Set.Icc_subset_Ici_self
  have hcont_u : ∀ i, ContinuousOn (fun s => nnPred (W s) (a s) (x i)) (Set.Icc 0 t) := fun i => by
    unfold nnPred vecDot
    exact continuousOn_const.mul (contOn_sum Finset.univ fun r _ =>
      (hcont_a r).mul (continuous_max.comp_continuousOn
        ((contOn_sum Finset.univ fun k _ => (hcont_W r k).mul continuousOn_const).prodMk continuousOn_const)))
  have hcont_L : ContinuousOn L (Set.Icc 0 t) := by
    unfold L vecNormSq
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (contOn_sum Finset.univ fun i _ => (continuousOn_const.sub (hcont_u i)).pow 2)
  let S : Set ℝ := ⋃ r : Fin m, ⋃ i : Fin n,
    { s ∈ Set.Ico 0 t | vecDot (W s r) (x i) = 0 ∧
      vecDot (fun k => -gradW x y (a s) (W s) r k) (x i) < 0 }
  have hS_ct : S.Countable := Set.countable_iUnion fun r => Set.countable_iUnion fun i =>
    countable_neg_crossings fun s hs => by
      unfold vecDot
      exact hd_sum Finset.univ fun k _ =>
        (((hasDerivWithinAt_pi.mp (hode.2.2.2 s hs.1 r).1) k).mono (Set.Ici_subset_Ici.mpr hs.1)).mul_const (x i k)
  have hderiv_L : ∀ s ∈ Set.Ico 0 t, s ∉ S →
      ∃ d0 : ℝ, d0 ≤ 0 ∧ HasDerivWithinAt L d0 (Set.Ici s) s := by
    intro s hs hs_not
    have hrelu_d : ∀ r i, HasDerivWithinAt (fun τ => relu (vecDot (W τ r) (x i)))
        (reluInd (vecDot (W s r) (x i)) * vecDot (fun k => -gradW x y (a s) (W s) r k) (x i))
        (Set.Ici s) s := by
      intro r i
      have hdot_d : HasDerivWithinAt (fun τ => vecDot (W τ r) (x i))
          (vecDot (fun k => -gradW x y (a s) (W s) r k) (x i)) (Set.Ici s) s := by
        unfold vecDot
        exact hd_sum Finset.univ fun k _ =>
          (((hasDerivWithinAt_pi.mp (hode.2.2.2 s hs.1 r).1) k).mono (Set.Ici_subset_Ici.mpr hs.1)).mul_const (x i k)
      obtain ⟨g, _, hgne, hgd⟩ := hasDerivWithinAt_relu_comp hdot_d
      by_cases hz : vecDot (W s r) (x i) = 0
      · have hnot_neg : ¬ vecDot (fun k => -gradW x y (a s) (W s) r k) (x i) < 0 := fun hlt =>
          hs_not (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨i, hs, hz, hlt⟩⟩)
        have hv_nn : 0 ≤ vecDot (fun k => -gradW x y (a s) (W s) r k) (x i) := le_of_not_gt hnot_neg
        by_cases hv0 : vecDot (fun k => -gradW x y (a s) (W s) r k) (x i) = 0
        · simpa [hv0] using hgd
        · have hv_pos : 0 < vecDot (fun k => -gradW x y (a s) (W s) r k) (x i) :=
            lt_of_le_of_ne hv_nn (Ne.symm hv0)
          have hslope : Filter.Tendsto (slope (fun τ => vecDot (W τ r) (x i)) s)
              (nhdsWithin s (Set.Ioi s)) (nhds (vecDot (fun k => -gradW x y (a s) (W s) r k) (x i))) :=
            (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ (Set.mem_Ioi.mp h))).mp
              (hdot_d.mono Set.Ioi_subset_Ici_self)
          have hev_oi : ∀ᶠ τ in nhdsWithin s (Set.Ioi s), 0 < vecDot (W τ r) (x i) := by
            filter_upwards [hslope.eventually (lt_mem_nhds hv_pos), self_mem_nhdsWithin] with τ hτ hτs
            simp only [slope_def_field, hz, sub_zero] at hτ
            exact (div_pos_iff_of_pos_right (sub_pos.mpr hτs)).mp hτ
          have hev : ∀ᶠ τ in nhdsWithin s (Set.Ici s), relu (vecDot (W τ r) (x i)) = vecDot (W τ r) (x i) :=
            mem_nhdsWithin_Ici_of_Ioi (by simp [relu, hz])
              (by filter_upwards [hev_oi] with τ hτ; simp [relu, max_eq_left (le_of_lt hτ)])
          simpa [reluInd, hz] using hdot_d.congr_of_eventuallyEq hev (by simp [relu, hz])
      · rwa [hgne hz] at hgd
    let err : ℝ → Fin n → ℝ := fun τ i => nnPred (W τ) (a τ) (x i) - y i
    have hcont_err : ∀ i : Fin n, ContinuousWithinAt (fun τ => err τ i) (Set.Ici s) s := fun i =>
      (((hcont_u i).continuousWithinAt ⟨hs.1, le_of_lt hs.2⟩).sub continuousWithinAt_const).mono_of_mem_nhdsWithin
        (by
          by_cases hs0 : s = 0
          · subst hs0
            exact Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hs.2))
              fun τ hτ => ⟨hτ.1, le_of_lt hτ.2⟩
          · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_ne hs.1 (Ne.symm hs0)) hs.2))
    let q : ℝ → Fin m → ℝ := fun τ r => vecDot (W τ r) (gVec x y (W τ) (a τ) r)
    have hq_eq_err : ∀ τ r, q τ r = ∑ i : Fin n, err τ i * relu (vecDot (W τ r) (x i)) := by
      intro τ r
      have h := gradA_eq_dot_gVec x y (W τ) (a τ) r
      unfold gradA at h
      exact (mul_left_cancel₀ (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)))) h).symm
    have hcont_q : ∀ r : Fin m, ContinuousWithinAt (fun τ => q τ r) (Set.Ici s) s := fun r => by
      have heq : (fun τ => q τ r) = fun τ => ∑ i : Fin n, err τ i * relu (vecDot (W τ r) (x i)) :=
        funext fun τ => hq_eq_err τ r
      rw [heq]
      exact tendsto_sum_fin Finset.univ fun i _ => (hcont_err i).mul (hrelu_d r i).continuousWithinAt
    let dW : ℝ := -2 * dotProduct (fun i => y i - nnPred (W s) (a s) (x i))
      ((gramMatJoint x (W s) (a s)).mulVec (fun i => y i - nnPred (W s) (a s) (x i)))
    let da_term : Fin m → ℝ := fun r => -2 * (d : ℝ) * (gradA x y (W s) (a s) r) ^ 2
    let dL_err : ℝ := dW + ∑ r : Fin m, da_term r
    have hderiv_sq : HasDerivWithinAt (fun τ => vecNormSq (fun i => y i - nnPred (W τ) (a τ) (x i)))
        dL_err (Set.Ici s) s := by
      have hsq_m : (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ))⁻¹ = (m : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]
      have hW_part : Filter.Tendsto (fun τ =>
          (τ - s)⁻¹ * ∑ i : Fin n, (err τ i + err s i) *
            ((Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a τ r *
              (relu (vecDot (W τ r) (x i)) - relu (vecDot (W s r) (x i)))))
          (nhdsWithin s (Set.Ioi s)) (nhds dW) := by
        have hsum : Filter.Tendsto (fun τ =>
            ∑ i : Fin n, (err τ i + err s i) *
              ((Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a τ r *
                slope (fun σ => relu (vecDot (W σ r) (x i))) s τ))
            (nhdsWithin s (Set.Ioi s))
            (nhds (∑ i : Fin n, (2 * err s i) *
              ((Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a s r *
                (reluInd (vecDot (W s r) (x i)) * vecDot (fun k => -gradW x y (a s) (W s) r k) (x i))))) := by
          refine tendsto_sum_fin Finset.univ fun i _ => ?_
          have h1 : Filter.Tendsto (fun τ => err τ i + err s i) (nhdsWithin s (Set.Ioi s)) (nhds (2 * err s i)) := by
            have := ((hcont_err i).mono Set.Ioi_subset_Ici_self).tendsto.add (tendsto_const_nhds (x := err s i))
            rwa [show err s i + err s i = 2 * err s i by ring] at this
          refine h1.mul (tendsto_const_nhds.mul (tendsto_sum_fin Finset.univ fun r _ => ?_))
          have ha_t : Filter.Tendsto (fun τ => a τ r) (nhdsWithin s (Set.Ioi s)) (nhds (a s r)) :=
            ((((hode.2.2.1 r).mono (Set.Ici_subset_Ici.mpr hs.1)).continuousWithinAt (Set.mem_Ici.mpr le_rfl)).mono
              Set.Ioi_subset_Ici_self).tendsto
          have hsl := (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ (Set.mem_Ioi.mp h))).mp
            ((hrelu_d r i).mono Set.Ioi_subset_Ici_self)
          exact ha_t.mul hsl
        have hval : (∑ i : Fin n, (2 * err s i) *
            ((Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a s r *
              (reluInd (vecDot (W s r) (x i)) * vecDot (fun k => -gradW x y (a s) (W s) r k) (x i)))) = dW := by
          unfold dW dotProduct Matrix.mulVec gramMatJoint
          have hpart : ∀ i : Fin n,
              (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a s r *
                (reluInd (vecDot (W s r) (x i)) * vecDot (fun k => -gradW x y (a s) (W s) r k) (x i)) =
              ∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) *
                ((m : ℝ)⁻¹ * vecDot (x i) (x j) * ∑ r : Fin m, (a s r) ^ 2 *
                  (if 0 ≤ vecDot (W s r) (x i) ∧ 0 ≤ vecDot (W s r) (x j) then (1 : ℝ) else 0)) := fun i => by
            calc _ = (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, ∑ j : Fin n,
                    (Real.sqrt (m : ℝ))⁻¹ * ((y j - nnPred (W s) (a s) (x j)) *
                      ((a s r) ^ 2 * (if 0 ≤ vecDot (W s r) (x i) ∧ 0 ≤ vecDot (W s r) (x j) then (1 : ℝ) else 0)) *
                      vecDot (x i) (x j)) := by
                  congr 1; apply Finset.sum_congr rfl; intro r _
                  have hinner : vecDot (fun k => -gradW x y (a s) (W s) r k) (x i) =
                      ∑ j : Fin n, (Real.sqrt (m : ℝ))⁻¹ * ((y j - nnPred (W s) (a s) (x j)) * a s r *
                        reluInd (vecDot (W s r) (x j)) * vecDot (x i) (x j)) := by
                    change ∑ k : Fin d, -gradW x y (a s) (W s) r k * x i k = _
                    unfold gradW
                    simp_rw [neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
                    rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl; intro j _
                    change _ = (Real.sqrt (m : ℝ))⁻¹ * ((y j - nnPred (W s) (a s) (x j)) * a s r *
                      reluInd (vecDot (W s r) (x j)) * ∑ k : Fin d, x i k * x j k)
                    rw [Finset.mul_sum, Finset.mul_sum]
                    apply Finset.sum_congr rfl; intro k _; ring
                  rw [hinner, Finset.mul_sum, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro j _
                  have hri_mul : reluInd (vecDot (W s r) (x i)) * reluInd (vecDot (W s r) (x j)) =
                      if 0 ≤ vecDot (W s r) (x i) ∧ 0 ≤ vecDot (W s r) (x j) then (1 : ℝ) else 0 := by
                    unfold reluInd
                    by_cases hi : 0 ≤ vecDot (W s r) (x i) <;> by_cases hj : 0 ≤ vecDot (W s r) (x j) <;> simp [hi, hj]
                  rw [← hri_mul]; ring
              _ = _ := by
                  rw [Finset.sum_comm, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro j _
                  rw [← Finset.mul_sum, ← mul_assoc, hsq_m]
                  calc (m : ℝ)⁻¹ * ∑ r : Fin m, (y j - nnPred (W s) (a s) (x j)) *
                          ((a s r) ^ 2 * (if 0 ≤ vecDot (W s r) (x i) ∧ 0 ≤ vecDot (W s r) (x j) then (1 : ℝ) else 0)) *
                          vecDot (x i) (x j)
                      = ∑ r : Fin m, (y j - nnPred (W s) (a s) (x j)) *
                          ((m : ℝ)⁻¹ * vecDot (x i) (x j) * ((a s r) ^ 2 *
                            (if 0 ≤ vecDot (W s r) (x i) ∧ 0 ≤ vecDot (W s r) (x j) then (1 : ℝ) else 0))) := by
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
                    _ = (y j - nnPred (W s) (a s) (x j)) *
                          ((m : ℝ)⁻¹ * vecDot (x i) (x j) * ∑ r : Fin m, (a s r) ^ 2 *
                            (if 0 ≤ vecDot (W s r) (x i) ∧ 0 ≤ vecDot (W s r) (x j) then (1 : ℝ) else 0)) := by
                        rw [Finset.mul_sum, Finset.mul_sum]
          calc ∑ i : Fin n, (2 * err s i) *
                  ((Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a s r *
                    (reluInd (vecDot (W s r) (x i)) * vecDot (fun k => -gradW x y (a s) (W s) r k) (x i)))
              = ∑ i : Fin n, (2 * err s i) *
                  ∑ j : Fin n, (y j - nnPred (W s) (a s) (x j)) *
                    ((m : ℝ)⁻¹ * vecDot (x i) (x j) * ∑ r : Fin m, (a s r) ^ 2 *
                      (if 0 ≤ vecDot (W s r) (x i) ∧ 0 ≤ vecDot (W s r) (x j) then (1 : ℝ) else 0)) := by
                apply Finset.sum_congr rfl; intro i _; rw [hpart i]
            _ = -2 * ∑ i : Fin n, (y i - nnPred (W s) (a s) (x i)) *
                  ∑ j : Fin n, ((m : ℝ)⁻¹ * vecDot (x i) (x j) * ∑ r : Fin m, (a s r) ^ 2 *
                    (if 0 ≤ vecDot (W s r) (x i) ∧ 0 ≤ vecDot (W s r) (x j) then (1 : ℝ) else 0)) *
                    (y j - nnPred (W s) (a s) (x j)) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _
                unfold err; ring
        rw [hval] at hsum
        refine hsum.congr' (Filter.Eventually.of_forall fun τ => ?_)
        simp only [slope_def_field]
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [show (τ - s)⁻¹ * ((err τ i + err s i) * ((Real.sqrt (m : ℝ))⁻¹ *
              ∑ r : Fin m, a τ r * (relu (vecDot (W τ r) (x i)) - relu (vecDot (W s r) (x i))))) =
            (err τ i + err s i) * ((Real.sqrt (m : ℝ))⁻¹ *
              ((τ - s)⁻¹ * ∑ r : Fin m, a τ r * (relu (vecDot (W τ r) (x i)) - relu (vecDot (W s r) (x i))))) by ring]
        congr 2; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
      have ha_part : ∀ r : Fin m, Filter.Tendsto (fun τ =>
          (τ - s)⁻¹ * ((Real.sqrt (m : ℝ))⁻¹ * (a τ r - a s r) *
            ∑ i : Fin n, (err τ i + err s i) * relu (vecDot (W s r) (x i))))
          (nhdsWithin s (Set.Ioi s)) (nhds (da_term r)) := fun r => by
        have hsum_w_d : HasDerivWithinAt (fun τ => ∑ k : Fin d, W τ r k)
            (-(d : ℝ) * gradA x y (W s) (a s) r) (Set.Ici s) s := by
          refine (hd_sum Finset.univ fun k _ =>
            ((hasDerivWithinAt_pi.mp (hode.2.2.2 s hs.1 r).2) k).mono (Set.Ici_subset_Ici.mpr hs.1)).congr_deriv ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have hsum_w_sl : Filter.Tendsto (slope (fun τ => ∑ k : Fin d, W τ r k) s)
            (nhdsWithin s (Set.Ioi s)) (nhds (-(d : ℝ) * gradA x y (W s) (a s) r)) :=
          (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ (Set.mem_Ioi.mp h))).mp
            (hsum_w_d.mono Set.Ioi_subset_Ici_self)
        by_cases hqs : q s r ≠ 0
        · have hev_q : ∀ᶠ τ in nhdsWithin s (Set.Ioi s), q τ r ≠ 0 :=
            ((hcont_q r).mono Set.Ioi_subset_Ici_self).eventually (isOpen_ne.mem_nhds hqs)
          have ha_s : a s r = ∑ k : Fin d, W s r k := printed_ode_a_eq_sum_w hm hode hs.1 r hqs
          have hda_t : Filter.Tendsto (fun τ => (τ - s)⁻¹ * (a τ r - a s r))
              (nhdsWithin s (Set.Ioi s)) (nhds (-(d : ℝ) * gradA x y (W s) (a s) r)) := by
            refine hsum_w_sl.congr' ?_
            filter_upwards [hev_q, self_mem_nhdsWithin] with τ hqτ hτs
            have ha_τ : a τ r = ∑ k : Fin d, W τ r k :=
              printed_ode_a_eq_sum_w hm hode (le_trans hs.1 (le_of_lt hτs)) r hqτ
            simp only [slope_def_field, ha_τ, ha_s]; ring
          have hfac : Filter.Tendsto (fun τ => (Real.sqrt (m : ℝ))⁻¹ *
              ∑ i : Fin n, (err τ i + err s i) * relu (vecDot (W s r) (x i)))
              (nhdsWithin s (Set.Ioi s)) (nhds (2 * gradA x y (W s) (a s) r)) := by
            have h1 : Filter.Tendsto (fun τ => ∑ i : Fin n, (err τ i + err s i) * relu (vecDot (W s r) (x i)))
                (nhdsWithin s (Set.Ioi s)) (nhds (∑ i : Fin n, (2 * err s i) * relu (vecDot (W s r) (x i)))) :=
              tendsto_sum_fin Finset.univ fun i _ => by
                have := ((hcont_err i).mono Set.Ioi_subset_Ici_self).tendsto.add (tendsto_const_nhds (x := err s i))
                rw [show err s i + err s i = 2 * err s i by ring] at this
                exact this.mul tendsto_const_nhds
            have h2 := h1.const_mul (Real.sqrt (m : ℝ))⁻¹
            have hv : (Real.sqrt (m : ℝ))⁻¹ * ∑ i : Fin n, (2 * err s i) * relu (vecDot (W s r) (x i)) =
                2 * gradA x y (W s) (a s) r := by
              unfold gradA err
              rw [show (2 : ℝ) * ((Real.sqrt (m : ℝ))⁻¹ * ∑ i : Fin n, (nnPred (W s) (a s) (x i) - y i) * relu (vecDot (W s r) (x i))) =
                  (Real.sqrt (m : ℝ))⁻¹ * (2 * ∑ i : Fin n, (nnPred (W s) (a s) (x i) - y i) * relu (vecDot (W s r) (x i))) by ring]
              congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
            rwa [hv] at h2
          have hmul := hda_t.mul hfac
          have hlim_eq : (-(d : ℝ) * gradA x y (W s) (a s) r) * (2 * gradA x y (W s) (a s) r) = da_term r := by
            unfold da_term; ring
          rw [hlim_eq] at hmul
          exact hmul.congr' (Filter.Eventually.of_forall fun τ => by ring)
        · push_neg at hqs
          have hgradA0 : gradA x y (W s) (a s) r = 0 := by
            rw [gradA_eq_dot_gVec]; change (Real.sqrt (m : ℝ))⁻¹ * q s r = 0; rw [hqs, mul_zero]
          have hda_term0 : da_term r = 0 := by unfold da_term; rw [hgradA0]; ring
          rw [hda_term0]
          have hpart_b : Filter.Tendsto (fun τ =>
              -((Real.sqrt (m : ℝ))⁻¹ * (a τ r - a s r) *
                ∑ i : Fin n, err τ i * slope (fun σ => relu (vecDot (W σ r) (x i))) s τ))
              (nhdsWithin s (Set.Ioi s)) (nhds 0) := by
            have hda0 : Filter.Tendsto (fun τ => a τ r - a s r) (nhdsWithin s (Set.Ioi s)) (nhds 0) := by
              have hca := (((hode.2.2.1 r).mono (Set.Ici_subset_Ici.mpr hs.1)).continuousWithinAt (Set.mem_Ici.mpr le_rfl)).mono
                Set.Ioi_subset_Ici_self
              have := hca.tendsto.sub (tendsto_const_nhds (x := a s r))
              rwa [sub_self] at this
            have hsum_b : Filter.Tendsto (fun τ =>
                ∑ i : Fin n, err τ i * slope (fun σ => relu (vecDot (W σ r) (x i))) s τ)
                (nhdsWithin s (Set.Ioi s))
                (nhds (∑ i : Fin n, err s i * (reluInd (vecDot (W s r) (x i)) *
                  vecDot (fun k => -gradW x y (a s) (W s) r k) (x i)))) :=
              tendsto_sum_fin Finset.univ fun i _ =>
                ((hcont_err i).mono Set.Ioi_subset_Ici_self).tendsto.mul
                  ((hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ (Set.mem_Ioi.mp h))).mp
                    ((hrelu_d r i).mono Set.Ioi_subset_Ici_self))
            simpa using ((hda0.const_mul (Real.sqrt (m : ℝ))⁻¹).mul hsum_b).neg
          have hpart_a : Filter.Tendsto (fun τ =>
              (Real.sqrt (m : ℝ))⁻¹ * (((τ - s)⁻¹ * (a τ r - a s r)) * q τ r))
              (nhdsWithin s (Set.Ioi s)) (nhds 0) := by
            let Tr : Set ℝ := { τ ∈ Set.Ioi s | q τ r ≠ 0 }
            by_cases hcl : s ∈ closure Tr
            · have ha_s : a s r = ∑ k : Fin d, W s r k := by
                obtain ⟨u, huTr, hu_t⟩ := mem_closure_iff_seq_limit.mp hcl
                have hu_ici : Filter.Tendsto u Filter.atTop (nhdsWithin s (Set.Ici s)) :=
                  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_t
                    (Filter.Eventually.of_forall fun k => Set.mem_Ici.mpr (le_of_lt (huTr k).1))
                have ha_t : Filter.Tendsto (fun k => a (u k) r) Filter.atTop (nhds (a s r)) :=
                  (((hode.2.2.1 r).mono (Set.Ici_subset_Ici.mpr hs.1)).continuousWithinAt (Set.mem_Ici.mpr le_rfl)).tendsto.comp hu_ici
                have hw_t : Filter.Tendsto (fun k => ∑ j : Fin d, W (u k) r j) Filter.atTop (nhds (∑ j : Fin d, W s r j)) :=
                  hsum_w_d.continuousWithinAt.tendsto.comp hu_ici
                have heq_u : (fun k => a (u k) r) = fun k => ∑ j : Fin d, W (u k) r j := funext fun k =>
                  printed_ode_a_eq_sum_w hm hode (le_trans hs.1 (le_of_lt (huTr k).1)) r (huTr k).2
                rw [heq_u] at ha_t
                exact tendsto_nhds_unique ha_t hw_t
              have hq_t : Filter.Tendsto (fun τ => q τ r) (nhdsWithin s (Set.Ioi s)) (nhds 0) := by
                have := ((hcont_q r).mono Set.Ioi_subset_Ici_self).tendsto
                rwa [hqs] at this
              have hprod_t : Filter.Tendsto (fun τ => (Real.sqrt (m : ℝ))⁻¹ *
                  (slope (fun σ => ∑ k : Fin d, W σ r k) s τ * q τ r))
                  (nhdsWithin s (Set.Ioi s)) (nhds 0) := by
                simpa using (hsum_w_sl.mul hq_t).const_mul (Real.sqrt (m : ℝ))⁻¹
              rw [Metric.tendsto_nhds] at hprod_t ⊢
              intro ε hε
              filter_upwards [hprod_t ε hε, self_mem_nhdsWithin] with τ hτ hτs
              by_cases hqτ : q τ r = 0
              · simp [hqτ, hε]
              · have ha_τ : a τ r = ∑ k : Fin d, W τ r k :=
                  printed_ode_a_eq_sum_w hm hode (le_trans hs.1 (le_of_lt hτs)) r hqτ
                have heq : (τ - s)⁻¹ * (a τ r - a s r) = slope (fun σ => ∑ k : Fin d, W σ r k) s τ := by
                  simp only [slope_def_field, ha_τ, ha_s]; ring
                rwa [heq]
            · rw [mem_closure_iff_nhds] at hcl; push_neg at hcl
              obtain ⟨U, hU, hUdisj⟩ := hcl
              have hev0 : ∀ᶠ τ in nhdsWithin s (Set.Ioi s), q τ r = 0 := by
                filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with τ hτU hτs
                by_contra hne
                exact Set.notMem_empty τ (hUdisj.subset ⟨hτU, hτs, hne⟩)
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [hev0] with τ hqτ; simp [hqτ]
          have hsum_ab := hpart_a.add hpart_b
          rw [add_zero] at hsum_ab
          refine hsum_ab.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with τ hτs
          have hsp : τ - s ≠ 0 := ne_of_gt (sub_pos.mpr hτs)
          have heq_sum : ∑ i : Fin n, (err τ i + err s i) * relu (vecDot (W s r) (x i)) =
              q τ r - ∑ i : Fin n, err τ i * (relu (vecDot (W τ r) (x i)) - relu (vecDot (W s r) (x i))) := by
            rw [hq_eq_err τ r]
            have h1 : ∑ i : Fin n, err s i * relu (vecDot (W s r) (x i)) = 0 := by
              rw [← hq_eq_err s r]; exact hqs
            have h2 : ∑ i : Fin n, (err τ i + err s i) * relu (vecDot (W s r) (x i)) =
                ∑ i : Fin n, err τ i * relu (vecDot (W s r) (x i)) +
                ∑ i : Fin n, err s i * relu (vecDot (W s r) (x i)) := by
              rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
            rw [h2, h1, add_zero, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro i _; ring
          rw [heq_sum]
          have hsum_sl : ∑ i : Fin n, err τ i * slope (fun σ => relu (vecDot (W σ r) (x i))) s τ =
              (τ - s)⁻¹ * ∑ i : Fin n, err τ i * (relu (vecDot (W τ r) (x i)) - relu (vecDot (W s r) (x i))) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
            rw [slope_def_field]; ring
          rw [hsum_sl]; ring
      have htot := hW_part.add (tendsto_sum_fin Finset.univ fun r _ => ha_part r)
      have hslope_eq : Filter.Tendsto (slope (fun τ => vecNormSq (fun i => y i - nnPred (W τ) (a τ) (x i))) s)
          (nhdsWithin s (Set.Ioi s)) (nhds dL_err) := by
        refine htot.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with τ hτs
        have hdiff : vecNormSq (fun i => y i - nnPred (W τ) (a τ) (x i)) -
            vecNormSq (fun i => y i - nnPred (W s) (a s) (x i)) =
            ∑ i : Fin n, (err τ i + err s i) * (nnPred (W τ) (a τ) (x i) - nnPred (W s) (a s) (x i)) := by
          unfold vecNormSq err; rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        have hpred_diff : ∀ i : Fin n, nnPred (W τ) (a τ) (x i) - nnPred (W s) (a s) (x i) =
            (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, a τ r * (relu (vecDot (W τ r) (x i)) - relu (vecDot (W s r) (x i))) +
            (Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, (a τ r - a s r) * relu (vecDot (W s r) (x i)) := fun i => by
          unfold nnPred; rw [← mul_add, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl; intro r _; ring
        rw [slope_def_field, hdiff]
        simp_rw [hpred_diff, mul_add, Finset.sum_add_distrib]
        rw [div_eq_inv_mul, mul_add]; congr 1
        rw [Finset.mul_sum]
        calc ∑ r : Fin m, (τ - s)⁻¹ * ((Real.sqrt (m : ℝ))⁻¹ * (a τ r - a s r) *
                ∑ i : Fin n, (err τ i + err s i) * relu (vecDot (W s r) (x i)))
            = ∑ r : Fin m, ∑ i : Fin n, (τ - s)⁻¹ * ((err τ i + err s i) *
                ((Real.sqrt (m : ℝ))⁻¹ * ((a τ r - a s r) * relu (vecDot (W s r) (x i))))) := by
              apply Finset.sum_congr rfl; intro r _
              rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          _ = ∑ i : Fin n, (τ - s)⁻¹ * ((err τ i + err s i) *
                ((Real.sqrt (m : ℝ))⁻¹ * ∑ r : Fin m, (a τ r - a s r) * relu (vecDot (W s r) (x i)))) := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hs_eq : Set.Ici s \ {s} = Set.Ioi s := by ext τ; simp [lt_iff_le_and_ne, eq_comm]
      exact (hasDerivWithinAt_iff_tendsto_slope).mpr (by rwa [hs_eq])
    have hL_d : HasDerivWithinAt L
        (lam0 * Real.exp (lam0 * s) * vecNormSq (fun i => y i - nnPred (W s) (a s) (x i)) +
          Real.exp (lam0 * s) * dL_err) (Set.Ici s) s := by
      have hexp_d : HasDerivWithinAt (fun τ => Real.exp (lam0 * τ))
          (lam0 * Real.exp (lam0 * s)) (Set.Ici s) s :=
        (((hasDerivWithinAt_id s (Set.Ici s)).const_mul lam0).exp).congr_deriv (by simp [mul_comm])
      exact hexp_d.mul hderiv_sq
    refine ⟨_, ?_, hL_d⟩
    have hmin_s := (minEig_ge_iff hn (gramMatJoint x (W s) (a s)) (lam0 / 2)).mp
      (hmin s hs.1 (le_of_lt hs.2)) (fun i => y i - nnPred (W s) (a s) (x i))
    have hda_np : ∑ r : Fin m, da_term r ≤ 0 :=
      Finset.sum_nonpos fun r _ => by unfold da_term; nlinarith [sq_nonneg (gradA x y (W s) (a s) r)]
    have hd_le : dL_err ≤ -lam0 * vecNormSq (fun i => y i - nnPred (W s) (a s) (x i)) := by
      unfold dL_err dW; linarith
    have := mul_le_mul_of_nonneg_left hd_le (le_of_lt (Real.exp_pos (lam0 * s)))
    linarith
  have hres := antitoneOn_of_right_deriv_nonpos_countable hS_ct hcont_L hderiv_L t ⟨ht, le_rfl⟩
  simp only [L, mul_zero, Real.exp_zero, one_mul, hode.1, hode.2.1] at hres
  have := mul_le_mul_of_nonneg_left hres (le_of_lt (Real.exp_pos (-lam0 * t)))
  calc vecNormSq (fun i => y i - nnPred (W t) (a t) (x i))
      = Real.exp (-lam0 * t) * (Real.exp (lam0 * t) * vecNormSq (fun i => y i - nnPred (W t) (a t) (x i))) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-lam0 * t) * vecNormSq (fun i => y i - nnPred W0 a0 (x i)) := this

-- ============================================================================
-- Proof of claim_5 (Lemma A.4, verbatim printed ODE IsGFJointTransPrinted)
-- ============================================================================

theorem prove_claim_5 : claim_5 := by
  intro n d m x y W0 a0 W a t hn hd hm ht hx ha0 hlam hode lam0 hmin ha_close r
  have hlam_le : lam0 ≤ 1 / 2 := minEig_gramInf_le_half hn x hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbd := vecNorm_sub_le_of_deriv_exp_clean (d := d) (f := fun s => W s r)
    (f' := fun s k => -gradW x y (a s) (W s) r k)
    (A := 2 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) / Real.sqrt (m : ℝ))
    (lam := lam0 / 2) ht
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (vecNorm_nonneg _)) (Real.sqrt_nonneg _))
    (by linarith [hlam])
    (fun s hs => (hode.2.2.2 s hs.1 r).1)
    (fun s hs => by
      have hneg : vecNorm (fun k => -gradW x y (a s) (W s) r k) = vecNorm (gradW x y (a s) (W s) r) := by
        unfold vecNorm vecNormSq; congr 1; apply Finset.sum_congr rfl; intro k _; ring
      rw [hneg]
      have ha_abs : |a s r| ≤ 2 := by
        have h0 : |a0 r| = 1 := by rcases ha0 r with h | h <;> simp [h]
        have hRa : jointRa n lam0 ≤ 1 := by
          unfold jointRa; rw [div_le_one (by positivity)]; nlinarith
        have h1 := ha_close s hs.1 hs.2 r
        have h2 : |a s r| ≤ |a s r - a0 r| + |a0 r| := by simpa using abs_add_le (a s r - a0 r) (a0 r)
        linarith
      have hloss := prove_claim_4 n d m x y W0 a0 W a s hn hd hm hs.1 hlam hode
        (fun τ hτ1 hτ2 => hmin τ hτ1 (hτ2.trans hs.2))
      have hsqrt_l : vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) ≤
          Real.exp (-(lam0 / 2) * s) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) := by
        have := Real.sqrt_le_sqrt hloss
        rw [Real.sqrt_mul (le_of_lt (Real.exp_pos _)),
          show Real.exp (-lam0 * s) = (Real.exp (-(lam0 / 2) * s)) ^ 2 by
            rw [← Real.exp_nat_mul]; congr 1; ring,
          Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at this
        exact this
      have hg := gradW_vecNorm_le hm x y (a s) (W s) r hx
      calc vecNorm (gradW x y (a s) (W s) r)
          ≤ 2 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred (W s) (a s) (x i)) / Real.sqrt (m : ℝ) :=
            hg.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_abs (Real.sqrt_nonneg _))
                (vecNorm_nonneg _)) (Real.sqrt_nonneg _))
        _ ≤ 2 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) / Real.sqrt (m : ℝ) *
              Real.exp (-(lam0 / 2) * s) := by
            have := mul_le_mul_of_nonneg_left hsqrt_l (by positivity : 0 ≤ 2 * Real.sqrt (n : ℝ))
            have h2 := div_le_div_of_nonneg_right this (Real.sqrt_nonneg (m : ℝ))
            exact h2.trans_eq (by ring))
  have heq : (2 * Real.sqrt (n : ℝ) * vecNorm (fun i => y i - nnPred W0 a0 (x i)) / Real.sqrt (m : ℝ)) /
      (lam0 / 2) = jointRwPrime n m lam0 y (fun i => nnPred W0 a0 (x i)) := by
    unfold jointRwPrime; field_simp; ring
  rw [hode.1] at hbd; rwa [heq] at hbd

end Audit.A9178
