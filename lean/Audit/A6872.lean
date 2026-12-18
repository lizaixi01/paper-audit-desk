import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6872

-- Formalisation of arXiv:cs/0408007v1
-- A. D. Flaxman, A. T. Kalai, H. B. McMahan,
-- Online convex optimization in the bandit setting: gradient descent without a gradient
-- Covers all 9 results (skipped = []):
--   claim_1 : Lemma 1 (prove_claim_1)
--   claim_2 : Lemma 2 (prove_claim_2)
--   claim_3 : Observation 1 (prove_claim_3)
--   claim_4 : Observation 2 (prove_claim_4)
--   claim_5 : Observation 3 (prove_claim_5)
--   claim_6 : Theorem 1 (refute_claim_6 — genuine printed erratum: dropped factor 12^(1/3))
--   claim_7 : Theorem 2 (prove_claim_7)
--   claim_8 : Observation 4 (prove_claim_8)
--   claim_9 : Corollary 1 (prove_claim_9)

-- ============================================================================
-- Canonical definitions for cs/0408007v1
-- ============================================================================

noncomputable def bgdSphereMeasure (d : ℕ) :
    MeasureTheory.Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ((MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere Set.univ)⁻¹ •
    (MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere

noncomputable def bgdSphereExpect (d : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → F) : F :=
  ∫ u, g u ∂(bgdSphereMeasure d)

noncomputable def bgdProdMeasure (d n : ℕ) :
    MeasureTheory.Measure (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  MeasureTheory.Measure.pi (fun _ : Fin n => bgdSphereMeasure d)

noncomputable def bgdSmooth {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
    ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f (x + δ • v)

noncomputable def bgdProj {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ p ∈ S, ∀ z ∈ S, ‖x - p‖ ≤ ‖x - z‖ then Classical.choose h else x

def bgdScale {d : ℕ} (a : ℝ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (fun z => a • z) '' S

noncomputable def bgdY {d n : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (α δ ν : ℝ)
    (u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
      if h : t < n then
        let y := bgdY S c α δ ν u t
        let ut : EuclideanSpace ℝ (Fin d) := (u ⟨t, h⟩).1
        bgdProj (bgdScale (1 - α) S) (y - (ν * c ⟨t, h⟩ (y + δ • ut)) • ut)
      else bgdY S c α δ ν u t

noncomputable def bgdX {d n : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (α δ ν : ℝ)
    (u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (t : Fin n) : EuclideanSpace ℝ (Fin d) :=
  bgdY S c α δ ν u t.1 + δ • (u t).1

-- ============================================================================
-- Statements of all 9 results in cs/0408007v1
-- ============================================================================

-- Lemma 1
def claim_1 : Prop :=
  ∀ (d : ℕ), 0 < d →
  ∀ (δ : ℝ), 0 < δ →
  ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Continuous f →
  ∀ (x : EuclideanSpace ℝ (Fin d)),
    ∃ g : EuclideanSpace ℝ (Fin d),
      HasGradientAt (bgdSmooth f δ) g x ∧
      bgdSphereExpect d (fun u => f (x + δ • u.1) • u.1) = (δ / (d : ℝ)) • g

-- Lemma 2
def claim_2 : Prop :=
  ∀ (d n : ℕ), 0 < d → 0 < n →
  ∀ (R G : ℝ), 0 < R → 0 < G →
  ∀ (S : Set (EuclideanSpace ℝ (Fin d))),
    IsClosed S → Convex ℝ S → (0 : EuclideanSpace ℝ (Fin d)) ∈ S →
    S ⊆ Metric.closedBall 0 R →
  ∀ (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    (∀ t, ConvexOn ℝ S (c t)) →
    (∀ t, ∀ x ∈ S, HasGradientAt (c t) (grad t x) x) →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ],
  ∀ (g : Fin n → Ω → EuclideanSpace ℝ (Fin d)),
    (∀ t, Measurable (g t)) →
    (∀ t ω, ‖g t ω‖ ≤ G) →
    let η : ℝ := R / (G * Real.sqrt (n : ℝ))
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      Nat.rec (fun _ => 0) (fun t prev ω =>
        if h : t < n then bgdProj S (prev ω - η • g ⟨t, h⟩ ω) else prev ω)
    (∀ t : Fin n,
      MeasureTheory.condExp (MeasurableSpace.comap (x t.1) inferInstance) μ (g t) =ᵐ[μ]
        fun ω => grad t (x t.1 ω)) →
    ∀ xStar ∈ S,
      (∫ ω, ∑ t : Fin n, c t (x t.1 ω) ∂μ) - ∑ t : Fin n, c t xStar ≤
        R * G * Real.sqrt (n : ℝ)

-- Observation 1
def claim_3 : Prop :=
  ∀ (d n : ℕ) (C α : ℝ), 0 ≤ C → 0 ≤ α → α ≤ 1 →
  ∀ (S : Set (EuclideanSpace ℝ (Fin d))),
    Convex ℝ S → (0 : EuclideanSpace ℝ (Fin d)) ∈ S →
  ∀ (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ t, ConvexOn ℝ S (c t)) →
    (∀ t, ∀ x ∈ S, |c t x| ≤ C) →
  ∀ xStar ∈ S,
    ∃ x' ∈ bgdScale (1 - α) S,
      ∑ t : Fin n, c t x' ≤ 2 * α * C * (n : ℝ) + ∑ t : Fin n, c t xStar

-- Observation 2
def claim_4 : Prop :=
  ∀ (d : ℕ) (α r : ℝ), 0 ≤ α → α ≤ 1 → 0 ≤ r →
  ∀ (S : Set (EuclideanSpace ℝ (Fin d))),
    Convex ℝ S → Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ S →
  ∀ x ∈ bgdScale (1 - α) S, Metric.closedBall x (α * r) ⊆ S

-- Observation 3
def claim_5 : Prop :=
  ∀ (d : ℕ) (α r C : ℝ), 0 < α → α ≤ 1 → 0 < r → 0 ≤ C →
  ∀ (S : Set (EuclideanSpace ℝ (Fin d))),
    Convex ℝ S → Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ S →
  ∀ (c : EuclideanSpace ℝ (Fin d) → ℝ),
    ConvexOn ℝ S c → (∀ z ∈ S, |c z| ≤ C) →
  ∀ x ∈ bgdScale (1 - α) S, ∀ y ∈ S,
    |c x - c y| ≤ (2 * C / (α * r)) * ‖x - y‖

-- Theorem 1 (printed statement with constant 3 — genuinely false, refuted below)
def claim_6 : Prop :=
  ∀ (d n : ℕ), 0 < d → 0 < n →
  ∀ (r R C : ℝ), 0 < r → r ≤ R → 0 < C →
  ∀ (S : Set (EuclideanSpace ℝ (Fin d))),
    IsClosed S → Convex ℝ S →
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ S →
    S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R →
  ∀ (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ t, ConvexOn ℝ S (c t)) →
    (∀ t, ContinuousOn (c t) S) →
    (∀ t, ∀ x ∈ S, |c t x| ≤ C) →
    ((3 * R * (d : ℝ) / (2 * r)) ^ 2 ≤ (n : ℝ)) →
    let ν : ℝ := R / (C * Real.sqrt (n : ℝ))
    let δ : ℝ := (r * R ^ 2 * (d : ℝ) ^ 2 / (12 * (n : ℝ))) ^ ((1 : ℝ) / 3)
    let α : ℝ := (3 * R * (d : ℝ) / (2 * r * Real.sqrt (n : ℝ))) ^ ((1 : ℝ) / 3)
    ∀ xStar ∈ S,
      (∫ u, ∑ t : Fin n, c t (bgdX S c α δ ν u t) ∂(bgdProdMeasure d n)) -
        ∑ t : Fin n, c t xStar ≤
        3 * C * ((n : ℝ) ^ ((5 : ℝ) / 6)) * ((d : ℝ) * R / r) ^ ((1 : ℝ) / 3)

-- Theorem 2
def claim_7 : Prop :=
  ∀ (d : ℕ), 0 < d →
  ∀ (r R C L : ℝ), 0 < r → r ≤ R → 0 < C → 0 < L →
  ∃ N0 : ℕ, ∀ (n : ℕ), N0 ≤ n → 0 < n →
  ∀ (S : Set (EuclideanSpace ℝ (Fin d))),
    IsClosed S → Convex ℝ S →
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ S →
    S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R →
  ∀ (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ t, ConvexOn ℝ S (c t)) →
    (∀ t, ∀ x ∈ S, |c t x| ≤ C) →
    (∀ t, ∀ x ∈ S, ∀ y ∈ S, |c t x - c t y| ≤ L * ‖x - y‖) →
    let ν : ℝ := R / (C * Real.sqrt (n : ℝ))
    let δ : ℝ := ((n : ℝ) ^ (-(1 : ℝ) / 4)) *
      Real.sqrt (R * (d : ℝ) * C * r / (3 * (L * r + C)))
    let α : ℝ := δ / r
    ∀ xStar ∈ S,
      (∫ u, ∑ t : Fin n, c t (bgdX S c α δ ν u t) ∂(bgdProdMeasure d n)) -
        ∑ t : Fin n, c t xStar ≤
        2 * ((n : ℝ) ^ ((3 : ℝ) / 4)) * Real.sqrt (3 * R * (d : ℝ) * C * (L + C / r))

-- Observation 4 (Reshaping Lipschitz constant)
def claim_8 : Prop :=
  ∀ (d : ℕ) (R L : ℝ), 0 < R → 0 ≤ L →
  ∀ (S : Set (EuclideanSpace ℝ (Fin d))),
    S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R →
  ∀ (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)),
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ T '' S →
  ∀ (c : EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ x ∈ S, ∀ y ∈ S, |c x - c y| ≤ L * ‖x - y‖) →
  ∀ u1 ∈ T '' S, ∀ u2 ∈ T '' S,
    |c (T.symm u1) - c (T.symm u2)| ≤ (L * R) * ‖u1 - u2‖

-- Corollary 1 (Near-isotropic position)
def claim_9 : Prop :=
  ∀ (d : ℕ), 0 < d →
  ∀ (R C : ℝ), 0 < R → 0 < C →
  ∀ (S : Set (EuclideanSpace ℝ (Fin d))),
    IsClosed S → Convex ℝ S → S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R →
  ∀ (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)),
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ T '' S →
    T '' S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((101 / 100 : ℝ) * (d : ℝ)) →
    (∀ (L : ℝ), 0 < L →
      ∃ N0 : ℕ, ∀ (n : ℕ), N0 ≤ n → 0 < n →
      ∀ (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ t, ConvexOn ℝ S (c t)) →
        (∀ t, ∀ x ∈ S, |c t x| ≤ C) →
        (∀ t, ∀ x ∈ S, ∀ y ∈ S, |c t x - c t y| ≤ L * ‖x - y‖) →
        let S' := T '' S
        let c' : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun t u => c t (T.symm u)
        let R' : ℝ := (101 / 100 : ℝ) * (d : ℝ)
        let ν : ℝ := R' / (C * Real.sqrt (n : ℝ))
        let δ : ℝ := ((n : ℝ) ^ (-(1 : ℝ) / 4)) *
          Real.sqrt (R' * (d : ℝ) * C / (3 * (L * R + C)))
        let α : ℝ := δ
        ∀ xStar ∈ S,
          (∫ u, ∑ t : Fin n, c t (T.symm (bgdX S' c' α δ ν u t)) ∂(bgdProdMeasure d n)) -
            ∑ t : Fin n, c t xStar ≤
            6 * ((n : ℝ) ^ ((3 : ℝ) / 4)) * (d : ℝ) * (Real.sqrt (C * L * R) + C)) ∧
    (∀ (n : ℕ), 0 < n →
      ((3 * ((101 / 100 : ℝ) * (d : ℝ)) * (d : ℝ) / 2) ^ 2 ≤ (n : ℝ)) →
      ∀ (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ t, ConvexOn ℝ S (c t)) →
        (∀ t, ContinuousOn (c t) S) →
        (∀ t, ∀ x ∈ S, |c t x| ≤ C) →
        let S' := T '' S
        let c' : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun t u => c t (T.symm u)
        let R' : ℝ := (101 / 100 : ℝ) * (d : ℝ)
        let ν : ℝ := R' / (C * Real.sqrt (n : ℝ))
        let δ : ℝ := (R' ^ 2 * (d : ℝ) ^ 2 / (12 * (n : ℝ))) ^ ((1 : ℝ) / 3)
        let α : ℝ := (3 * R' * (d : ℝ) / (2 * Real.sqrt (n : ℝ))) ^ ((1 : ℝ) / 3)
        ∀ xStar ∈ S,
          (∫ u, ∑ t : Fin n, c t (T.symm (bgdX S' c' α δ ν u t)) ∂(bgdProdMeasure d n)) -
            ∑ t : Fin n, c t xStar ≤
            6 * ((n : ℝ) ^ ((5 : ℝ) / 6)) * (d : ℝ) * C)

-- ============================================================================
-- Section A: Sphere measure, polar coordinates, and proof of claim_1 (Lemma 1)
-- ============================================================================

private lemma bgdFinrank_eq (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
  simp

private lemma bgdNontrivial {d : ℕ} (hd : 0 < d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  infer_instance

private lemma bgdVolBall_pos {d : ℕ} :
    (0 : ENNReal) < MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  Metric.measure_ball_pos _ _ zero_lt_one

private lemma bgdVolBall_ne_top {d : ℕ} :
    MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
  MeasureTheory.measure_ball_lt_top.ne

private lemma bgdIntegrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MeasureTheory.integrable_zero Ω ℝ μ
  | insert a s ha ih =>
    have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma bgdIntegral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    have hsum_int : MeasureTheory.Integrable (fun ω => ∑ i ∈ s, f i ω) μ :=
      bgdIntegrable_finset_sum_aux s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma bgdToSphere_univ_pos {d : ℕ} (hd : 0 < d) :
    (0 : ENNReal) < (MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere Set.univ := by
  haveI := bgdNontrivial hd
  rw [MeasureTheory.Measure.toSphere_apply_univ, bgdFinrank_eq]
  exact ENNReal.mul_pos (Nat.cast_ne_zero.mpr hd.ne') bgdVolBall_pos.ne'

private lemma bgdToSphere_univ_ne_top {d : ℕ} (hd : 0 < d) :
    (MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere Set.univ ≠ ⊤ := by
  haveI := bgdNontrivial hd
  rw [MeasureTheory.Measure.toSphere_apply_univ, bgdFinrank_eq]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) bgdVolBall_ne_top

private lemma bgdSphereMeasure_isProb {d : ℕ} (hd : 0 < d) :
    MeasureTheory.IsProbabilityMeasure (bgdSphereMeasure d) := by
  constructor
  unfold bgdSphereMeasure
  rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (bgdToSphere_univ_pos hd).ne' (bgdToSphere_univ_ne_top hd)]

private lemma bgdSphereExpect_eq_toSphere {d : ℕ} (hd : 0 < d)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → F) :
    bgdSphereExpect d g =
      (((MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ)⁻¹) •
        ∫ u, g u ∂(MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere := by
  unfold bgdSphereExpect bgdSphereMeasure
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_inv]
  rfl

private noncomputable def bgdSphereIso {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 where
  toFun := fun u => ⟨L u.1, by simp [Metric.mem_sphere, u.2]⟩
  invFun := fun u => ⟨L.symm u.1, by simp [Metric.mem_sphere, u.2]⟩
  left_inv := fun u => Subtype.ext (L.symm_apply_apply u.1)
  right_inv := fun u => Subtype.ext (L.apply_symm_apply u.1)
  continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma bgdSphere_preserving_iso {d : ℕ} (hd : 0 < d)
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.MeasurePreserving (bgdSphereIso L) (bgdSphereMeasure d) (bgdSphereMeasure d) := by
  let e := bgdSphereIso L
  haveI := bgdNontrivial hd
  have hmeas_e : Measurable e := by
    refine Continuous.measurable ?_
    exact (L.continuous.comp continuous_subtype_val).subtype_mk _
  have hpres_vol : MeasureTheory.MeasurePreserving L MeasureTheory.volume MeasureTheory.volume :=
    L.measurePreserving
  have hpres_toSphere : MeasureTheory.MeasurePreserving e
      (MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere
      (MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere := by
    refine ⟨hmeas_e, ?_⟩
    ext s hs
    rw [MeasureTheory.Measure.map_apply hmeas_e hs,
      MeasureTheory.Measure.toSphere_apply' _ (hmeas_e hs),
      MeasureTheory.Measure.toSphere_apply' _ hs]
    congr 1
    letI : SMul (Set ℝ) (Set (EuclideanSpace ℝ (Fin d))) := Set.smul
    have hpre : Set.Ioo (0 : ℝ) 1 • ((Subtype.val '' (e ⁻¹' s)) : Set (EuclideanSpace ℝ (Fin d))) =
        L ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext z
      simp only [Set.mem_smul, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨r, hr, L u.1, ⟨e u, hu, rfl⟩, ?_⟩
        rw [map_smul]
      · rintro ⟨r, hr, y, ⟨v, hv, rfl⟩, hLz⟩
        refine ⟨r, hr, L.symm v.1, ⟨e.symm v, ?_, rfl⟩, ?_⟩
        · simpa [e, bgdSphereIso] using hv
        · apply L.injective
          rw [map_smul, L.apply_symm_apply, hLz]
    rw [hpre, hpres_vol.measure_preimage (MeasurableSet.nullMeasurableSet (by
        have hmem : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s) =
            Subtype.val '' ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm ''
              (s ×ˢ Set.Iio (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ)))) := by
          ext z
          simp only [Set.mem_smul, Set.mem_image, Set.mem_prod, Set.mem_Iio]
          constructor
          · rintro ⟨r, ⟨hr0, hr1⟩, y, ⟨u, hu, rfl⟩, rfl⟩
            have hz0 : r • u.1 ≠ 0 := by
              intro h0
              have : ‖r • u.1‖ = 0 := by rw [h0, norm_zero]
              rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp u.2,
                mul_one] at this
              linarith
            refine ⟨⟨r • u.1, hz0⟩, ⟨⟨u, ⟨r, hr0⟩⟩, ⟨hu, hr1⟩, ?_⟩, rfl⟩
            ext
            simp [homeomorphUnitSphereProd]
          · rintro ⟨⟨z, hz0⟩, ⟨⟨u, ⟨r, hr0⟩⟩, ⟨hu, hr1⟩, hEq⟩, rfl⟩
            refine ⟨r, ⟨hr0, hr1⟩, u.1, ⟨u, hu, rfl⟩, ?_⟩
            have hval := congrArg Subtype.val hEq
            simpa [homeomorphUnitSphereProd] using hval
        rw [hmem]
        exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton 0).compl).measurableSet_image.mpr
          ((Homeomorph.measurableEmbedding _).measurableSet_image.mpr
            (hs.prod measurableSet_Iio))))]
  unfold bgdSphereMeasure
  exact hpres_toSphere.smul_measure _

private lemma bgdSphereExpect_coord_zero {d : ℕ} (hd : 0 < d) (i : Fin d) :
    bgdSphereExpect d (fun u => u.1 i) = 0 := by
  have hpres := bgdSphere_preserving_iso hd (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d)))
  have h1 : bgdSphereExpect d (fun u => (-u.1) i) = bgdSphereExpect d (fun u => u.1 i) := by
    unfold bgdSphereExpect
    have hcomp := hpres.integral_comp
      (Homeomorph.measurableEmbedding (bgdSphereIso (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d)))))
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => u.1 i)
    simpa [bgdSphereIso] using hcomp
  have h2 : bgdSphereExpect d (fun u => (-u.1) i) = -bgdSphereExpect d (fun u => u.1 i) := by
    unfold bgdSphereExpect
    simp only [PiLp.neg_apply]
    exact MeasureTheory.integral_neg _
  linarith

private lemma bgdSphereExpect_coord_sq {d : ℕ} (hd : 0 < d) (i : Fin d) :
    bgdSphereExpect d (fun u => (u.1 i) ^ 2) = 1 / (d : ℝ) := by
  haveI := bgdSphereMeasure_isProb hd
  have heq : ∀ j : Fin d, bgdSphereExpect d (fun u => (u.1 j) ^ 2) =
      bgdSphereExpect d (fun u => (u.1 i) ^ 2) := by
    intro j
    let L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    have hpres := bgdSphere_preserving_iso hd L
    unfold bgdSphereExpect
    have hcomp := hpres.integral_comp (Homeomorph.measurableEmbedding (bgdSphereIso L))
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (u.1 i) ^ 2)
    have hpt : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ((L u.1) i) ^ 2 = (u.1 j) ^ 2 := by
      intro u
      simp [L, LinearIsometryEquiv.piLpCongrLeft, Equiv.swap_apply_left]
    simpa [bgdSphereIso, hpt] using hcomp
  have hint : ∀ j : Fin d, MeasureTheory.Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (u.1 j) ^ 2)
      (bgdSphereMeasure d) := fun j =>
    (((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : ∑ j : Fin d, bgdSphereExpect d (fun u => (u.1 j) ^ 2) = 1 := by
    unfold bgdSphereExpect
    rw [← bgdIntegral_finset_sum _ (fun j _ => hint j)]
    have hnorm : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∑ j : Fin d, (u.1 j) ^ 2 = 1 := by
      intro u
      have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hsq : ‖u.1‖ ^ 2 = ∑ j : Fin d, (u.1 j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [← hsq, hu, one_pow]
    simp only [hnorm, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd_ne]
  linarith

-- Radial boundary r_+(t, u) = t * ⟨u, e⟩ + √(δ^2 - t^2 * (1 - ⟨u, e⟩^2))
private noncomputable def bgdRPlus {d : ℕ} (δ t : ℝ) (e : EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  t * inner ℝ u.1 e + Real.sqrt (δ ^ 2 - t ^ 2 * (1 - (inner ℝ u.1 e) ^ 2))

private lemma bgdRPlus_rad_pos {d : ℕ} {δ t : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) (ht : |t| < δ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 < δ ^ 2 - t ^ 2 * (1 - (inner ℝ u.1 e) ^ 2) := by
  have hcs : |inner ℝ u.1 e| ≤ 1 := by
    calc |inner ℝ u.1 e| ≤ ‖u.1‖ * ‖e‖ := abs_real_inner_le_norm u.1 e
      _ = 1 := by rw [mem_sphere_zero_iff_norm.mp u.2, he, mul_one]
  have h1m : 1 - (inner ℝ u.1 e) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (inner ℝ u.1 e)]
  have h1m_nn : 0 ≤ 1 - (inner ℝ u.1 e) ^ 2 := by
    have : (inner ℝ u.1 e) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ u.1 e)]
    linarith
  have ht2 : t ^ 2 < δ ^ 2 := by
    rw [← sq_abs t]; nlinarith [abs_nonneg t]
  nlinarith [mul_le_mul_of_nonneg_left h1m (sq_nonneg t)]

private lemma bgdRPlus_pos {d : ℕ} {δ t : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) (ht : |t| < δ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 < bgdRPlus δ t e u := by
  dsimp only [bgdRPlus]
  have hrad := bgdRPlus_rad_pos he ht u
  have ht2 : t ^ 2 < δ ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hsq : (t * inner ℝ u.1 e) ^ 2 < δ ^ 2 - t ^ 2 * (1 - (inner ℝ u.1 e) ^ 2) := by
    nlinarith
  have hlt : |t * inner ℝ u.1 e| < Real.sqrt (δ ^ 2 - t ^ 2 * (1 - (inner ℝ u.1 e) ^ 2)) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hge := neg_abs_le (t * inner ℝ u.1 e)
  linarith

private lemma bgdRPlus_iff {d : ℕ} {δ t r : ℝ} {e : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) (ht : |t| < δ) (hr : 0 < r)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    r • u.1 ∈ Metric.ball (t • e) δ ↔ r < bgdRPlus δ t e u := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm : ‖r • u.1 - t • e‖ ^ 2 = r ^ 2 - 2 * t * inner ℝ u.1 e * r + t ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp u.2, he, mul_one, mul_one, inner_smul_left, inner_smul_right,
      sq_abs]
    simp only [conj_trivial]; ring
  have hrad := bgdRPlus_rad_pos he ht u
  set s := Real.sqrt (δ ^ 2 - t ^ 2 * (1 - (inner ℝ u.1 e) ^ 2))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad
  have hs_sq : s ^ 2 = δ ^ 2 - t ^ 2 * (1 - (inner ℝ u.1 e) ^ 2) := Real.sq_sqrt hrad.le
  have hquad : ‖r • u.1 - t • e‖ ^ 2 - δ ^ 2 =
      (r - (t * inner ℝ u.1 e + s)) * (r - (t * inner ℝ u.1 e - s)) := by
    rw [hnorm]; nlinarith [hs_sq]
  have hneg_root : t * inner ℝ u.1 e - s < 0 := by
    have hsq : (t * inner ℝ u.1 e) ^ 2 < s ^ 2 := by
      rw [hs_sq]
      have ht2 : t ^ 2 < δ ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      nlinarith
    have hlt : |t * inner ℝ u.1 e| < s := by
      have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hs_pos.le] at this
    linarith [le_abs_self (t * inner ℝ u.1 e)]
  have hfac_pos : 0 < r - (t * inner ℝ u.1 e - s) := by linarith
  have hrPlus_eq : bgdRPlus δ t e u = t * inner ℝ u.1 e + s := rfl
  constructor
  · intro hlt
    have hsq : ‖r • u.1 - t • e‖ ^ 2 < δ ^ 2 := by
      nlinarith [norm_nonneg (r • u.1 - t • e)]
    have hprod : (r - bgdRPlus δ t e u) * (r - (t * inner ℝ u.1 e - s)) < 0 := by
      rw [hrPlus_eq]; linarith
    nlinarith
  · intro hr_lt
    have hδ_pos : 0 < δ := lt_of_le_of_lt (abs_nonneg t) ht
    have hprod : (r - bgdRPlus δ t e u) * (r - (t * inner ℝ u.1 e - s)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hfac_pos
    have hsq : ‖r • u.1 - t • e‖ ^ 2 < δ ^ 2 := by
      rw [hrPlus_eq] at hprod; linarith
    nlinarith [norm_nonneg (r • u.1 - t • e)]

private lemma bgdSmooth_polar_eq {d : ℕ} (hd : 0 < d) {δ t : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (x e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) (ht : |t| < δ) :
    bgdSmooth f δ (x + t • e) =
      (δ ^ d * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        ∫ u, (∫ r in (0 : ℝ)..(bgdRPlus δ t e u), r ^ (d - 1) * f (x + r • u.1))
          ∂(MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere := by
  haveI := bgdNontrivial hd
  set volB : ℝ := MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  unfold bgdSmooth
  have hvol_real : MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = volB := by
    dsimp only [volB, MeasureTheory.Measure.real]
    rw [MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball]
  have hball_ae : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 : Set _) =ᵐ[MeasureTheory.volume]
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by rw [Set.diff_eq_empty.mpr Metric.ball_subset_closedBall, MeasureTheory.measure_empty], ?_⟩
    rw [Metric.closedBall_diff_ball]
    exact MeasureTheory.Measure.addHaar_sphere _ 0 1
  rw [hvol_real, MeasureTheory.Measure.restrict_congr_set hball_ae.symm]
  have hchg : ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, f (x + t • e + δ • v) =
      (δ ^ d)⁻¹ * ∫ z in Metric.ball (t • e) δ, f (x + z) := by
    rw [← MeasureTheory.integral_indicator measurableSet_ball,
      ← MeasureTheory.integral_indicator measurableSet_ball]
    have hind_eq : ∀ v : EuclideanSpace ℝ (Fin d),
        Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
          (fun v => f (x + t • e + δ • v)) v =
        Set.indicator (Metric.ball (t • e) δ) (fun z => f (x + z)) (t • e + δ • v) := by
      intro v
      have hmem : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ↔
          t • e + δ • v ∈ Metric.ball (t • e) δ := by
        simp only [Metric.mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg hδ.le]
        constructor
        · intro hv; nlinarith
        · intro hv; nlinarith
      by_cases hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hmem.mp hv), add_assoc]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (mt hmem.mpr hv)]
    simp_rw [hind_eq]
    have hsmul := MeasureTheory.Measure.integral_comp_smul
      (μ := MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d)))
      (fun w => Set.indicator (Metric.ball (t • e) δ) (fun z => f (x + z)) (t • e + w)) δ
    rw [hsmul, bgdFinrank_eq, abs_of_pos (inv_pos.mpr (pow_pos hδ d)), smul_eq_mul,
      MeasureTheory.integral_add_left_eq_self]
  rw [hchg]
  have hpolar : ∫ z in Metric.ball (t • e) δ, f (x + z) =
      ∫ u, (∫ r in (0 : ℝ)..(bgdRPlus δ t e u), r ^ (d - 1) * f (x + r • u.1))
        ∂(MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere := by
    rw [← MeasureTheory.integral_indicator measurableSet_ball]
    let H : EuclideanSpace ℝ (Fin d) → ℝ :=
      Set.indicator (Metric.ball (t • e) δ) (fun z => f (x + z))
    have hcompl_ae : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _) =ᵐ[MeasureTheory.volume] Set.univ := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by rw [Set.diff_univ, MeasureTheory.measure_empty], ?_⟩
      rw [Set.diff_eq, Set.univ_inter, compl_compl]
      exact MeasureTheory.measure_singleton 0
    have h1 : ∫ z, H z = ∫ z : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _), H z.1
        ∂(MeasureTheory.volume.comap Subtype.val) := by
      rw [MeasureTheory.integral_subtype_comap (measurableSet_singleton _).compl H,
        MeasureTheory.Measure.restrict_congr_set hcompl_ae, MeasureTheory.Measure.restrict_univ]
    have hinv : ∀ z : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _),
        (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) z).2.1 •
          (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) z).1.1 = z.1 := fun z =>
      congrArg Subtype.val ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm_apply_apply z)
    have h2 : ∫ z : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _), H z.1
        ∂(MeasureTheory.volume.comap Subtype.val) =
        ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ),
          H (p.2.1 • p.1.1)
        ∂((MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere.prod
          (MeasureTheory.Measure.volumeIoiPow (d - 1))) := by
      have hmp := MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd
        (μ := MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d)))
      rw [bgdFinrank_eq] at hmp
      have hcomp := hmp.integral_comp (Homeomorph.measurableEmbedding _)
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ) =>
          H (p.2.1 • p.1.1))
      rw [← hcomp]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      exact congrArg H (hinv z).symm
    have hH_int : MeasureTheory.Integrable H MeasureTheory.volume := by
      refine (hf.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall (t • e) δ) |>.mono_set Metric.ball_subset_closedBall
        |>.integrable_indicator measurableSet_ball
    have hP_int : MeasureTheory.Integrable
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ) =>
          H (p.2.1 • p.1.1))
        ((MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere.prod
          (MeasureTheory.Measure.volumeIoiPow (d - 1))) := by
      have hmp := MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd
        (μ := MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d)))
      rw [bgdFinrank_eq] at hmp
      rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
      have hsub : MeasureTheory.Integrable (fun z : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _) => H z.1)
          (MeasureTheory.volume.comap Subtype.val) :=
        (MeasureTheory.integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
          hH_int.integrableOn
      refine hsub.congr (Filter.Eventually.of_forall fun z => ?_)
      exact congrArg H (hinv z).symm
    rw [h1, h2, MeasureTheory.integral_prod _ hP_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [MeasureTheory.Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul
      ((measurable_subtype_coe.pow_const _).real_toNNReal),
      MeasureTheory.integral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => Real.toNNReal (r ^ (d - 1)) • H (r • u.1))]
    have hIoi : ∫ r in Set.Ioi (0 : ℝ), Real.toNNReal (r ^ (d - 1)) • H (r • u.1) =
        ∫ r in Set.Ioo (0 : ℝ) (bgdRPlus δ t e u), r ^ (d - 1) * f (x + r • u.1) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      by_cases hr0 : 0 < r
      · rw [Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from hr0), NNReal.smul_def,
          Real.coe_toNNReal _ (pow_nonneg hr0.le _), smul_eq_mul]
        dsimp only [H]
        by_cases hlt : r < bgdRPlus δ t e u
        · rw [Set.indicator_of_mem (show r ∈ Set.Ioo (0 : ℝ) (bgdRPlus δ t e u) from ⟨hr0, hlt⟩),
            Set.indicator_of_mem ((bgdRPlus_iff he ht hr0 u).mpr hlt)]
        · rw [Set.indicator_of_notMem (show r ∉ Set.Ioo (0 : ℝ) (bgdRPlus δ t e u) from fun h => hlt h.2),
            Set.indicator_of_notMem (fun h => hlt ((bgdRPlus_iff he ht hr0 u).mp h)), mul_zero]
      · rw [Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from hr0),
          Set.indicator_of_notMem (show r ∉ Set.Ioo (0 : ℝ) (bgdRPlus δ t e u) from fun h => hr0 h.1)]
    have hIoo_ae : Set.Ioo (0 : ℝ) (bgdRPlus δ t e u) =ᵐ[MeasureTheory.volume] Set.Ioc 0 (bgdRPlus δ t e u) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by rw [Set.diff_eq_empty.mpr Set.Ioo_subset_Ioc_self, MeasureTheory.measure_empty], ?_⟩
      refine MeasureTheory.measure_mono_null (t := {bgdRPlus δ t e u}) ?_ (MeasureTheory.measure_singleton _)
      intro r hr
      simp only [Set.mem_diff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff] at hr ⊢
      by_contra hne
      exact hr.2 ⟨hr.1.1, lt_of_le_of_ne hr.1.2 hne⟩
    rw [hIoi, MeasureTheory.Measure.restrict_congr_set hIoo_ae,
      ← intervalIntegral.integral_of_le (bgdRPlus_pos he ht u).le]
  rw [hpolar]
  ring

private noncomputable def bgdRPlusDeriv {d : ℕ} (δ t : ℝ) (e : EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  inner ℝ u.1 e -
    t * (1 - (inner ℝ u.1 e) ^ 2) / Real.sqrt (δ ^ 2 - t ^ 2 * (1 - (inner ℝ u.1 e) ^ 2))

private lemma bgdSmooth_G_deriv_bound {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (x e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    let G : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
      fun t u => ∫ r in (0 : ℝ)..(bgdRPlus δ t e u), r ^ (d - 1) * f (x + r • u.1)
    let G' : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
      fun t u => (bgdRPlus δ t e u) ^ (d - 1) * f (x + (bgdRPlus δ t e u) • u.1) * bgdRPlusDeriv δ t e u
    (∀ t ∈ Metric.ball (0 : ℝ) (δ / 2), Continuous (G t)) ∧
    Continuous (G' 0) ∧
    (∃ Bconst : ℝ, ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ),
      t ∈ Metric.ball (0 : ℝ) (δ / 2) → ‖G' t u‖ ≤ Bconst) ∧
    (∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ),
      t ∈ Metric.ball (0 : ℝ) (δ / 2) → HasDerivAt (fun τ => G τ u) (G' t u) t) := by
  let s : Set ℝ := Metric.ball 0 (δ / 2)
  let G : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun t u => ∫ r in (0 : ℝ)..(bgdRPlus δ t e u), r ^ (d - 1) * f (x + r • u.1)
  let G' : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun t u => (bgdRPlus δ t e u) ^ (d - 1) * f (x + (bgdRPlus δ t e u) • u.1) * bgdRPlusDeriv δ t e u
  have hrPlus_deriv : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ),
      t ∈ s → HasDerivAt (fun τ => bgdRPlus δ τ e u) (bgdRPlusDeriv δ t e u) t := by
    intro u t ht
    have ht_lt : |t| < δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht; linarith
    have hrad := bgdRPlus_rad_pos he ht_lt u
    have hlin : HasDerivAt (fun τ => τ * inner ℝ u.1 e) (inner ℝ u.1 e) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ u.1 e)
    have hinside : HasDerivAt (fun τ => δ ^ 2 - τ ^ 2 * (1 - (inner ℝ u.1 e) ^ 2))
        (-(2 * t * (1 - (inner ℝ u.1 e) ^ 2))) t := by
      have hsq : HasDerivAt (fun τ : ℝ => τ ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hmul := hsq.mul_const (1 - (inner ℝ u.1 e) ^ 2)
      simpa using (hasDerivAt_const t (δ ^ 2)).fun_sub hmul
    have hsqrt := hinside.sqrt hrad.ne'
    have hadd := hlin.add hsqrt
    have hfn : (fun τ => bgdRPlus δ τ e u) =
        (fun τ => τ * inner ℝ u.1 e + Real.sqrt (δ ^ 2 - τ ^ 2 * (1 - (inner ℝ u.1 e) ^ 2))) := rfl
    rw [hfn]
    convert hadd using 1
    dsimp only [bgdRPlusDeriv]
    have hsq_ne : Real.sqrt (δ ^ 2 - t ^ 2 * (1 - (inner ℝ u.1 e) ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr hrad).ne'
    field_simp [hsq_ne]; ring
  have hG_deriv : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ),
      t ∈ s → HasDerivAt (fun τ => G τ u) (G' t u) t := by
    intro u t ht
    have hcont : Continuous (fun r : ℝ => r ^ (d - 1) * f (x + r • u.1)) :=
      (continuous_pow (d - 1)).mul (hf.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have hftc : HasDerivAt (fun b : ℝ => ∫ r in (0 : ℝ)..b, r ^ (d - 1) * f (x + r • u.1))
        ((bgdRPlus δ t e u) ^ (d - 1) * f (x + (bgdRPlus δ t e u) • u.1)) (bgdRPlus δ t e u) :=
      intervalIntegral.integral_hasDerivAt_right
        (hcont.intervalIntegrable _ _)
        (hcont.stronglyMeasurableAtFilter _ _)
        hcont.continuousAt
    exact hftc.comp t (hrPlus_deriv u t ht)
  have hMf_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall x (2 * δ), |f z| ≤ M := by
    have hcomp : IsCompact (Metric.closedBall x (2 * δ)) := isCompact_closedBall x (2 * δ)
    have hne : (Metric.closedBall x (2 * δ)).Nonempty := ⟨x, Metric.mem_closedBall_self (by positivity)⟩
    obtain ⟨z0, _, hz0⟩ := hcomp.exists_isMaxOn hne (continuous_abs.comp hf).continuousOn
    exact ⟨|f z0|, abs_nonneg _, fun z hz => hz0 hz⟩
  rcases hMf_exists with ⟨Mf, hMf_nn, hMf⟩
  let Bconst : ℝ := ((3 / 2 : ℝ) * δ) ^ (d - 1) * Mf * 2
  have hG'_bound : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ),
      t ∈ s → ‖G' t u‖ ≤ Bconst := by
    intro u t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have ht_lt : |t| < δ := by linarith
    have hcs : |inner ℝ u.1 e| ≤ 1 := by
      calc |inner ℝ u.1 e| ≤ ‖u.1‖ * ‖e‖ := abs_real_inner_le_norm u.1 e
        _ = 1 := by rw [mem_sphere_zero_iff_norm.mp u.2, he, mul_one]
    have h1m_le : 1 - (inner ℝ u.1 e) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (inner ℝ u.1 e)]
    have h1m_nn : 0 ≤ 1 - (inner ℝ u.1 e) ^ 2 := by
      have : (inner ℝ u.1 e) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ u.1 e)]
      linarith
    have hrad_lb : (δ / 2) ^ 2 ≤ δ ^ 2 - t ^ 2 * (1 - (inner ℝ u.1 e) ^ 2) := by
      have ht2 : t ^ 2 ≤ (δ / 2) ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht.le 2
      nlinarith [mul_le_mul_of_nonneg_left h1m_le (sq_nonneg t)]
    have hsqrt_lb : δ / 2 ≤ Real.sqrt (δ ^ 2 - t ^ 2 * (1 - (inner ℝ u.1 e) ^ 2)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ δ / 2)]
      exact Real.sqrt_le_sqrt hrad_lb
    have hsqrt_ub : Real.sqrt (δ ^ 2 - t ^ 2 * (1 - (inner ℝ u.1 e) ^ 2)) ≤ δ := by
      calc Real.sqrt (δ ^ 2 - t ^ 2 * (1 - (inner ℝ u.1 e) ^ 2))
          ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg t) h1m_nn])
        _ = δ := Real.sqrt_sq hδ.le
    have hr_ub : bgdRPlus δ t e u ≤ (3 / 2 : ℝ) * δ := by
      dsimp only [bgdRPlus]
      have h1 : t * inner ℝ u.1 e ≤ δ / 2 := by
        have := abs_mul t (inner ℝ u.1 e)
        have hle := le_abs_self (t * inner ℝ u.1 e)
        nlinarith [mul_le_mul ht.le hcs (abs_nonneg _) (by positivity)]
      linarith
    have hr_nn : 0 ≤ bgdRPlus δ t e u := (bgdRPlus_pos he ht_lt u).le
    have hz_mem : x + (bgdRPlus δ t e u) • u.1 ∈ Metric.closedBall x (2 * δ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr_nn, mem_sphere_zero_iff_norm.mp u.2, mul_one]
      linarith
    have hr'_ub : |bgdRPlusDeriv δ t e u| ≤ 2 := by
      dsimp only [bgdRPlusDeriv]
      have hfrac : |t * (1 - (inner ℝ u.1 e) ^ 2) /
          Real.sqrt (δ ^ 2 - t ^ 2 * (1 - (inner ℝ u.1 e) ^ 2))| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_nonneg h1m_nn, abs_of_pos (by linarith : 0 < Real.sqrt _),
          div_le_one (by linarith)]
        have hnum : |t| * (1 - (inner ℝ u.1 e) ^ 2) ≤ δ / 2 := by
          nlinarith [mul_le_mul ht.le h1m_le h1m_nn (by positivity)]
        linarith
      calc |inner ℝ u.1 e - _| ≤ |inner ℝ u.1 e| + |_| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hcs hfrac
        _ = 2 := by norm_num
    dsimp only [G', Bconst]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hr_nn]
    have hp1 : (bgdRPlus δ t e u) ^ (d - 1) ≤ ((3 / 2 : ℝ) * δ) ^ (d - 1) :=
      pow_le_pow_left₀ hr_nn hr_ub (d - 1)
    have hf1 : |f (x + (bgdRPlus δ t e u) • u.1)| ≤ Mf := hMf _ hz_mem
    have hmul1 : (bgdRPlus δ t e u) ^ (d - 1) * |f (x + (bgdRPlus δ t e u) • u.1)| ≤
        ((3 / 2 : ℝ) * δ) ^ (d - 1) * Mf :=
      mul_le_mul hp1 hf1 (abs_nonneg _) (by positivity)
    exact mul_le_mul hmul1 hr'_ub (abs_nonneg _) (by positivity)
  have hG_cont : ∀ t ∈ s, Continuous (G t) := by
    intro t _
    have hr_cont : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => bgdRPlus δ t e u) := by
      dsimp only [bgdRPlus]
      have hi : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => inner ℝ u.1 e) :=
        continuous_subtype_val.inner continuous_const
      exact (continuous_const.mul hi).add
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul
          (continuous_const.sub (hi.pow 2)))))
    have hphi_cont : Continuous (Function.uncurry
        (fun (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : ℝ) =>
          r ^ (d - 1) * f (x + r • u.1))) :=
      (continuous_snd.pow (d - 1)).mul
        (hf.comp (continuous_const.add (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := (0 : ℝ)) hphi_cont hr_cont
  have hG'_cont0 : Continuous (G' 0) := by
    have hEq : G' 0 = fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        δ ^ (d - 1) * f (x + δ • u.1) * inner ℝ u.1 e := by
      ext u
      dsimp only [G', bgdRPlus, bgdRPlusDeriv]
      simp [Real.sqrt_sq hδ.le]
    rw [hEq]
    exact (continuous_const.mul (hf.comp (continuous_const.add (continuous_subtype_val.const_smul δ)))).mul
      (continuous_subtype_val.inner continuous_const)
  exact ⟨hG_cont, hG'_cont0, ⟨Bconst, hG'_bound⟩, hG_deriv⟩

-- Polar-coordinate directional derivative of bgdSmooth f δ
private lemma bgdSmooth_hasDerivAt_unit {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (x e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    HasDerivAt (fun t : ℝ => bgdSmooth f δ (x + t • e))
      (inner ℝ (((d : ℝ) / δ) • bgdSphereExpect d (fun u => f (x + δ • u.1) • u.1)) e) 0 := by
  haveI := bgdNontrivial hd
  haveI := bgdSphereMeasure_isProb hd
  set volB : ℝ := MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvolB_pos : 0 < volB := by
    dsimp only [volB, MeasureTheory.Measure.real]
    exact ENNReal.toReal_pos bgdVolBall_pos.ne' bgdVolBall_ne_top
  have hvolS : (MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ =
      (d : ℝ) * volB := by
    rw [MeasureTheory.Measure.toSphere_real_apply_univ, bgdFinrank_eq]
  let s : Set ℝ := Metric.ball 0 (δ / 2)
  have hs_nhds : s ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 (by positivity)
  let G : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun t u => ∫ r in (0 : ℝ)..(bgdRPlus δ t e u), r ^ (d - 1) * f (x + r • u.1)
  let G' : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun t u => (bgdRPlus δ t e u) ^ (d - 1) * f (x + (bgdRPlus δ t e u) • u.1) * bgdRPlusDeriv δ t e u
  obtain ⟨hG_cont, hG'_cont0, ⟨Bconst, hG'_bound⟩, hG_deriv⟩ := bgdSmooth_G_deriv_bound hδ hf x e he
  haveI hfinS : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere :=
    ⟨(bgdToSphere_univ_ne_top hd).lt_top⟩
  have hderiv_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere)
    hs_nhds
    (Filter.Eventually.mono hs_nhds fun t ht => (hG_cont t ht).aestronglyMeasurable)
    ((hG_cont 0 (Metric.mem_ball_self (by positivity))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    hG'_cont0.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u t ht => hG'_bound u t ht)
    (MeasureTheory.integrable_const Bconst)
    (Filter.Eventually.of_forall fun u t ht => hG_deriv u t ht)
  have hderiv_scaled : HasDerivAt (fun t : ℝ => bgdSmooth f δ (x + t • e))
      ((δ ^ d * volB)⁻¹ * ∫ u, G' 0 u
        ∂(MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere) 0 := by
    have h1 := hderiv_int.2.const_mul (δ ^ d * volB)⁻¹
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hs_nhds] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact bgdSmooth_polar_eq hd hδ hf x e he (by linarith)
  convert hderiv_scaled using 1
  have hG'0 : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      G' 0 u = δ ^ (d - 1) * inner ℝ (f (x + δ • u.1) • u.1) e := by
    intro u
    dsimp only [G', bgdRPlus, bgdRPlusDeriv]
    rw [inner_smul_left]
    simp [Real.sqrt_sq hδ.le]
    ring
  simp_rw [hG'0]
  rw [MeasureTheory.integral_const_mul]
  have hint_vec : MeasureTheory.Integrable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => f (x + δ • u.1) • u.1)
      (MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere :=
    ((hf.comp (continuous_const.add (continuous_subtype_val.const_smul δ))).smul
      continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinner_pull : ∫ u, inner ℝ (f (x + δ • u.1) • u.1) e
      ∂(MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere =
      inner ℝ (∫ u, f (x + δ • u.1) • u.1
        ∂(MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere) e := by
    have hclm := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) e).integral_comp_comm hint_vec
    simp_rw [real_inner_comm e]
    simpa only [InnerProductSpace.toDual_apply_apply] using hclm
  rw [hinner_pull, bgdSphereExpect_eq_toSphere hd, hvolS, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have hpow : δ ^ (d - 1) / δ ^ d = δ⁻¹ := by
    have hd1 : d = (d - 1) + 1 := by omega
    conv_lhs => arg 2; rw [hd1, pow_succ]
    field_simp [hδ.ne']
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1 : (δ ^ d * volB)⁻¹ * (δ ^ (d - 1) * inner ℝ (∫ u, f (x + δ • u.1) • u.1
      ∂(MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere) e) =
      (δ ^ (d - 1) / δ ^ d) * volB⁻¹ * inner ℝ (∫ u, f (x + δ • u.1) • u.1
      ∂(MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))).toSphere) e := by ring
  rw [h1, hpow]
  field_simp [hδ.ne', hvolB_pos.ne', hd_ne]

private lemma bgdSmooth_hasDerivAt_dir {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (x v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t : ℝ => bgdSmooth f δ (x + t • v))
      (inner ℝ (((d : ℝ) / δ) • bgdSphereExpect d (fun u => f (x + δ • u.1) • u.1)) v) 0 := by
  by_cases hv : v = 0
  · subst hv
    simp only [smul_zero, add_zero, inner_zero_right]
    exact hasDerivAt_const 0 (bgdSmooth f δ x)
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let e : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by
      dsimp only [e]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le),
        inv_mul_cancel₀ hnv.ne']
    have hunit := bgdSmooth_hasDerivAt_unit hd hδ hf x e he
    have hmul : HasDerivAt (fun t : ℝ => t * ‖v‖) ‖v‖ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const ‖v‖
    have hunit' : HasDerivAt (fun t : ℝ => bgdSmooth f δ (x + t • e))
        (inner ℝ (((d : ℝ) / δ) • bgdSphereExpect d (fun u => f (x + δ • u.1) • u.1)) e)
        ((0 : ℝ) * ‖v‖) := by simpa using hunit
    have hcomp := HasDerivAt.comp (h := fun t : ℝ => t * ‖v‖) 0 hunit' hmul
    have hfn : ((fun t : ℝ => bgdSmooth f δ (x + t • e)) ∘ (fun t : ℝ => t * ‖v‖)) =
        (fun t : ℝ => bgdSmooth f δ (x + t • v)) := by
      ext t; dsimp only [e, Function.comp_def]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnv.ne', mul_one]
    rw [hfn] at hcomp
    convert hcomp using 1
    dsimp only [e]
    rw [inner_smul_right, mul_comm, ← mul_assoc, mul_inv_cancel₀ hnv.ne', one_mul]

private lemma bgdSmooth_grad_continuous {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      ((d : ℝ) / δ) • bgdSphereExpect d (fun u => f (x + δ • u.1) • u.1)) := by
  haveI := bgdSphereMeasure_isProb hd
  unfold bgdSphereExpect
  refine Continuous.const_smul ?_ ((d : ℝ) / δ)
  rw [continuous_iff_continuousAt]
  intro x0
  have hcomp : IsCompact (Metric.closedBall x0 (δ + 1)) := isCompact_closedBall x0 (δ + 1)
  have hne : (Metric.closedBall x0 (δ + 1)).Nonempty := ⟨x0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨z0, _, hz0⟩ := hcomp.exists_isMaxOn hne (continuous_abs.comp hf).continuousOn
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => |f z0|) ?_ ?_ ?_ ?_
  · filter_upwards with x
    exact ((hf.comp (continuous_const.add (continuous_subtype_val.const_smul δ))).smul
      continuous_subtype_val).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x0 zero_lt_one] with x hx
    filter_upwards with u
    rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    refine hz0 ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc ‖x + δ • u.1 - x0‖ = ‖(x - x0) + δ • u.1‖ := by congr 1; abel
      _ ≤ ‖x - x0‖ + ‖δ • u.1‖ := norm_add_le _ _
      _ = ‖x - x0‖ + δ := by rw [norm_smul, Real.norm_of_nonneg hδ.le,
          mem_sphere_zero_iff_norm.mp u.2, mul_one]
      _ ≤ δ + 1 := by linarith
  · exact MeasureTheory.integrable_const _
  · filter_upwards with u
    exact ((hf.comp (continuous_id.add continuous_const)).smul continuous_const).continuousAt

private lemma bgdSmooth_hasGradientAt {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (bgdSmooth f δ)
      (((d : ℝ) / δ) • bgdSphereExpect d (fun u => f (x + δ • u.1) • u.1)) x := by
  let grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => ((d : ℝ) / δ) • bgdSphereExpect d (fun u => f (y + δ • u.1) • u.1)
  have hgrad_cont : Continuous grad := bgdSmooth_grad_continuous hd hδ hf
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (hgrad_cont.continuousAt (x := x)) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hη_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  by_cases h0 : h = 0
  · subst h0; simp
  · let φ : ℝ → ℝ := fun s => bgdSmooth f δ (x + s • h)
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (inner ℝ (grad (x + s • h)) h) s := by
      intro s
      have hdir := bgdSmooth_hasDerivAt_dir hd hδ hf (x + s • h) h
      have hsub : HasDerivAt (fun t : ℝ => t - s) 1 s := by
        simpa using (hasDerivAt_id s).sub_const s
      have hdir' : HasDerivAt (fun t : ℝ => bgdSmooth f δ (x + s • h + t • h))
          (inner ℝ (grad (x + s • h)) h) (s - s) := by simpa [grad] using hdir
      have hshift := HasDerivAt.comp (h := fun t : ℝ => t - s) s hdir' hsub
      have heq : ((fun t : ℝ => bgdSmooth f δ (x + s • h + t • h)) ∘ (fun t : ℝ => t - s)) = φ := by
        ext t; dsimp only [φ, Function.comp_def]; congr 1; rw [sub_smul]; abel
      rw [heq, mul_one] at hshift
      exact hshift
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope φ
      (fun s => inner ℝ (grad (x + s • h)) h) zero_lt_one hφ_cont
      (fun s _ => hφ_deriv s)
    simp only [φ, one_smul, zero_smul, add_zero, sub_zero, div_one] at hmvt
    rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, ← hmvt, ← inner_sub_left]
    have hdist : dist (x + ξ • h) x < η := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hξ.1.le]
      calc ξ * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hξ.2.le (norm_nonneg h)
        _ = ‖h‖ := one_mul _
        _ < η := hh
    have hgd : ‖grad (x + ξ • h) - grad x‖ < ε := by
      simpa [dist_eq_norm] using hη hdist
    calc |inner ℝ (grad (x + ξ • h) - grad x) h|
        ≤ ‖grad (x + ξ • h) - grad x‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hgd.le (norm_nonneg h)

theorem prove_claim_1 : claim_1 := by
  intro d hd δ hδ f hf x
  refine ⟨((d : ℝ) / δ) • bgdSphereExpect d (fun u => f (x + δ • u.1) • u.1),
    bgdSmooth_hasGradientAt hd hδ hf x, ?_⟩
  rw [smul_smul]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1 : (δ / (d : ℝ)) * ((d : ℝ) / δ) = 1 := by field_simp [hδ.ne', hd_ne]
  rw [h1, one_smul]


-- ============================================================================
-- Section B: Convex projection, Expected Gradient Descent, and prove_claim_2
-- ============================================================================

private lemma bgdProj_exists {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ p ∈ S, ∀ z ∈ S, ‖x - p‖ ≤ ‖x - z‖ := by
  rcases hS_ne with ⟨s0, hs0⟩
  let K : Set (EuclideanSpace ℝ (Fin d)) := S ∩ Metric.closedBall x ‖x - s0‖
  have hK_comp : IsCompact K := (isCompact_closedBall x ‖x - s0‖).inter_left hS_closed
  have hK_ne : K.Nonempty := ⟨s0, hs0, by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]⟩
  have hcont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) => ‖x - z‖) K :=
    (continuous_const.sub continuous_id).norm.continuousOn
  obtain ⟨p, hpK, hpmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
  refine ⟨p, hpK.1, fun z hz => ?_⟩
  by_cases hzk : z ∈ Metric.closedBall x ‖x - s0‖
  · exact hpmin ⟨hz, hzk⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hzk
    have hps0 : ‖x - p‖ ≤ ‖x - s0‖ := hpmin ⟨hs0, by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]⟩
    linarith

private lemma bgdProj_mem {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (_hS_conv : Convex ℝ S)
    (x : EuclideanSpace ℝ (Fin d)) : bgdProj S x ∈ S := by
  unfold bgdProj
  have hex := bgdProj_exists hS_ne hS_closed x
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).1

private lemma bgdProj_min {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (_hS_conv : Convex ℝ S)
    (x : EuclideanSpace ℝ (Fin d)) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ S) :
    ‖x - bgdProj S x‖ ≤ ‖x - z‖ := by
  unfold bgdProj
  have hex := bgdProj_exists hS_ne hS_closed x
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).2 z hz

private lemma bgdProj_inner_le_zero {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (x : EuclideanSpace ℝ (Fin d)) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ S) :
    inner ℝ (x - bgdProj S x) (z - bgdProj S x) ≤ 0 := by
  set p := bgdProj S x
  have hpS : p ∈ S := bgdProj_mem hS_ne hS_closed hS_conv x
  by_contra hpos
  push_neg at hpos
  have hne : z - p ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hpos; linarith
  have hnorm_pos : 0 < ‖z - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let t : ℝ := min 1 (inner ℝ (x - p) (z - p) / ‖z - p‖ ^ 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hnorm_pos)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_le_q : t ≤ inner ℝ (x - p) (z - p) / ‖z - p‖ ^ 2 := min_le_right _ _
  have hcomb : (1 - t) • p + t • z ∈ S := hS_conv hpS hz (by linarith) ht_pos.le (by ring)
  have hmin := bgdProj_min hS_ne hS_closed hS_conv x hcomb
  have hdiff : x - ((1 - t) • p + t • z) = (x - p) - t • (z - p) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hsq : ‖x - p‖ ^ 2 ≤ ‖(x - p) - t • (z - p)‖ ^ 2 := by
    rw [← hdiff]; exact pow_le_pow_left₀ (norm_nonneg _) hmin 2
  have hrhs_sq : ‖(x - p) - t • (z - p)‖ ^ 2 =
      ‖x - p‖ ^ 2 - 2 * (t * inner ℝ (x - p) (z - p)) + t ^ 2 * ‖z - p‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
  rw [hrhs_sq] at hsq
  have hqt : t * ‖z - p‖ ^ 2 ≤ inner ℝ (x - p) (z - p) := (le_div_iff₀ hnorm_pos).mp ht_le_q
  nlinarith [mul_pos ht_pos hpos]

private lemma bgdProj_nonexpansive_mem {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (x : EuclideanSpace ℝ (Fin d)) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ S) :
    ‖bgdProj S x - z‖ ≤ ‖x - z‖ := by
  set p := bgdProj S x
  have hinn := bgdProj_inner_le_zero hS_ne hS_closed hS_conv x hz
  have hdecomp : x - z = (x - p) + (p - z) := by abel
  have hsq : ‖p - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real]
    have hneg : inner ℝ (x - p) (p - z) = -inner ℝ (x - p) (z - p) := by
      have : p - z = -(z - p) := by abel
      rw [this, inner_neg_right]
    nlinarith [sq_nonneg ‖x - p‖]
  nlinarith [norm_nonneg (p - z), norm_nonneg (x - z)]

private lemma bgdProj_lipschitz {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖bgdProj S x - bgdProj S y‖ ≤ ‖x - y‖ := by
  set px := bgdProj S x
  set py := bgdProj S y
  have h1 := bgdProj_inner_le_zero hS_ne hS_closed hS_conv x (bgdProj_mem hS_ne hS_closed hS_conv y)
  have h2 := bgdProj_inner_le_zero hS_ne hS_closed hS_conv y (bgdProj_mem hS_ne hS_closed hS_conv x)
  have hdiff : inner ℝ ((x - y) - (px - py)) (px - py) ≥ 0 := by
    have hEq : (x - y) - (px - py) = (x - px) - (y - py) := by abel
    have hneg1 : py - px = -(px - py) := by abel
    rw [hEq, inner_sub_left]
    rw [hneg1, inner_neg_right] at h1
    linarith
  have hsq : ‖px - py‖ ^ 2 ≤ inner ℝ (x - y) (px - py) := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hdiff; linarith
  have hcs : inner ℝ (x - y) (px - py) ≤ ‖x - y‖ * ‖px - py‖ := real_inner_le_norm _ _
  have hle : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ := le_trans hsq hcs
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

private lemma bgdProj_continuous {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) :
    Continuous (bgdProj S) := by
  refine LipschitzWith.continuous (K := 1) fun x y => ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
  exact ENNReal.ofReal_le_ofReal (bgdProj_lipschitz hS_ne hS_closed hS_conv x y)

private lemma bgdConvex_first_order {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ConvexOn ℝ S f) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S)
    (hgrad : HasGradientAt f (g x) x) :
    f x - f y ≤ inner ℝ (g x) (x - y) := by
  by_cases hxy : y = x
  · subst hxy; simp
  · have hnv : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hsec : ∀ t : ℝ, 0 < t → t ≤ 1 → f (x + t • (y - x)) - f x ≤ t * (f y - f x) := by
      intro t ht0 ht1
      have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hcv := hconv.2 hx hy (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
      simp only [smul_eq_mul] at hcv
      rw [hcomb]; linarith
    have ho := hasFDerivAt_iff_isLittleO_nhds_zero.mp hgrad.hasFDerivAt
    have hle : inner ℝ (g x) (y - x) ≤ f y - f x := by
      by_contra hlt
      push_neg at hlt
      set ε : ℝ := (inner ℝ (g x) (y - x) - (f y - f x)) / (2 * ‖y - x‖)
      have hε : 0 < ε := div_pos (by linarith) (by positivity)
      have hbd := Asymptotics.isLittleO_iff.mp ho hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hbd
      set t : ℝ := min (1 : ℝ) (δ / (2 * ‖y - x‖))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
      have ht1 : t ≤ 1 := min_le_left _ _
      have hth : ‖t • (y - x)‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
        have ht_le : t ≤ δ / (2 * ‖y - x‖) := min_le_right _ _
        calc t * ‖y - x‖ ≤ (δ / (2 * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right ht_le hnv.le
          _ = δ / 2 := by field_simp [hnv.ne']
          _ < δ := half_lt_self hδ_pos
      have hbound := hδ (by simpa [dist_zero_right] using hth)
      rw [InnerProductSpace.toDual_apply_apply, inner_smul_right, Real.norm_eq_abs, norm_smul,
        Real.norm_of_nonneg ht0.le] at hbound
      have hlow := (abs_le.mp hbound).1
      have hsec_t := hsec t ht0 ht1
      have hε_eq : ε * (t * ‖y - x‖) = t * ((inner ℝ (g x) (y - x) - (f y - f x)) / 2) := by
        dsimp only [ε]; field_simp [hnv.ne']
      rw [hε_eq] at hlow
      nlinarith
    have hneg : y - x = -(x - y) := by abel
    rw [hneg, inner_neg_right] at hle
    linarith

-- Core Zinkevich expected gradient descent (reused by Lemma 2, Theorem 2, Corollary 1)
private lemma bgdEGD_core {d n : ℕ} (hn : 0 < n) {R G : ℝ} (hR : 0 < R) (hG : 0 < G)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S)
    (hSR : S ⊆ Metric.closedBall 0 R)
    {c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hc_conv : ∀ t, ConvexOn ℝ S (c t))
    (hc_grad : ∀ t, ∀ x ∈ S, HasGradientAt (c t) (grad t x) x)
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {g : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hg_meas : ∀ t, Measurable (g t))
    (hg_bound : ∀ t ω, ‖g t ω‖ ≤ G)
    (xStar : EuclideanSpace ℝ (Fin d)) (hxStar : xStar ∈ S)
    (h_unbiased :
      let η : ℝ := R / (G * Real.sqrt (n : ℝ))
      let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
        Nat.rec (fun _ => 0) (fun t prev ω =>
          if h : t < n then bgdProj S (prev ω - η • g ⟨t, h⟩ ω) else prev ω)
      ∀ t : Fin n,
        MeasureTheory.Integrable (fun ω => inner ℝ (grad t (x t.1 ω)) (x t.1 ω - xStar)) μ ∧
        ∫ ω, inner ℝ (g t ω) (x t.1 ω - xStar) ∂μ =
          ∫ ω, inner ℝ (grad t (x t.1 ω)) (x t.1 ω - xStar) ∂μ) :
    let η : ℝ := R / (G * Real.sqrt (n : ℝ))
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      Nat.rec (fun _ => 0) (fun t prev ω =>
        if h : t < n then bgdProj S (prev ω - η • g ⟨t, h⟩ ω) else prev ω)
    (∫ ω, ∑ t : Fin n, c t (x t.1 ω) ∂μ) - ∑ t : Fin n, c t xStar ≤
      R * G * Real.sqrt (n : ℝ) := by
  dsimp only
  set η : ℝ := R / (G * Real.sqrt (n : ℝ))
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    Nat.rec (fun _ => 0) (fun t prev ω =>
      if h : t < n then bgdProj S (prev ω - η • g ⟨t, h⟩ ω) else prev ω)
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hx_mem : ∀ (t : ℕ) (ω : Ω), x t ω ∈ S := by
    intro t
    induction t with
    | zero => intro _; exact h0S
    | succ t ih =>
      intro ω
      dsimp only [x]
      by_cases h : t < n
      · rw [dif_pos h]; exact bgdProj_mem hS_ne hS_closed hS_conv _
      · rw [dif_neg h]; exact ih ω
  have hx_meas : ∀ t : ℕ, Measurable (x t) := by
    intro t
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      dsimp only [x]
      by_cases h : t < n
      · simp only [dif_pos h]
        exact (bgdProj_continuous hS_ne hS_closed hS_conv).measurable.comp
          (ih.sub ((hg_meas ⟨t, h⟩).const_smul η))
      · simp only [dif_neg h]; exact ih
  have hx_norm_le : ∀ (t : ℕ) (ω : Ω), ‖x t ω‖ ≤ R := fun t ω => by
    have := hSR (hx_mem t ω)
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hxStar_norm : ‖xStar‖ ≤ R := by
    have := hSR hxStar
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hS_comp : IsCompact S := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset
    hS_closed hSR
  have hc_cont : ∀ t : Fin n, ContinuousOn (c t) S := fun t y hy =>
    (hc_grad t y hy).hasFDerivAt.continuousAt.continuousWithinAt
  have hc_int : ∀ t : Fin n, MeasureTheory.Integrable (fun ω => c t (x t.1 ω)) μ := by
    intro t
    obtain ⟨z0, _, hz0⟩ := hS_comp.exists_isMaxOn hS_ne (continuous_abs.comp_continuousOn (hc_cont t))
    refine MeasureTheory.Integrable.of_bound ?_ |c t z0| (Filter.Eventually.of_forall fun ω => ?_)
    · have hmeas_sub : Measurable (fun ω => (⟨x t.1 ω, hx_mem t.1 ω⟩ : S)) :=
        (hx_meas t.1).subtype_mk
      have hcont_sub : Continuous (fun z : S => c t z.1) :=
        continuousOn_iff_continuous_restrict.mp (hc_cont t)
      exact (hcont_sub.measurable.comp hmeas_sub).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hz0 (hx_mem t.1 ω)
  have hinner_g_int : ∀ t : Fin n, MeasureTheory.Integrable (fun ω => inner ℝ (g t ω) (x t.1 ω - xStar)) μ := by
    intro t
    refine MeasureTheory.Integrable.of_bound ?_ (G * (2 * R)) (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((hg_meas t).aestronglyMeasurable.inner
        ((hx_meas t.1).sub measurable_const).aestronglyMeasurable)
    · rw [Real.norm_eq_abs]
      calc |inner ℝ (g t ω) (x t.1 ω - xStar)|
          ≤ ‖g t ω‖ * ‖x t.1 ω - xStar‖ := abs_real_inner_le_norm _ _
        _ ≤ G * (2 * R) := by
          have hdx : ‖x t.1 ω - xStar‖ ≤ 2 * R := by
            calc ‖x t.1 ω - xStar‖ ≤ ‖x t.1 ω‖ + ‖xStar‖ := norm_sub_le _ _
              _ ≤ R + R := add_le_add (hx_norm_le t.1 ω) hxStar_norm
              _ = 2 * R := by ring
          exact mul_le_mul (hg_bound t ω) hdx (norm_nonneg _) hG.le
  -- Pointwise Zinkevich potential step
  have hpot_step : ∀ (t : Fin n) (ω : Ω),
      inner ℝ (g t ω) (x t.1 ω - xStar) ≤
        (‖x t.1 ω - xStar‖ ^ 2 - ‖x (t.1 + 1) ω - xStar‖ ^ 2 + η ^ 2 * G ^ 2) / (2 * η) := by
    intro t ω
    have hx_next : x (t.1 + 1) ω = bgdProj S (x t.1 ω - η • g t ω) := by
      dsimp only [x]; rw [dif_pos t.2]
    have hproj : ‖x (t.1 + 1) ω - xStar‖ ≤ ‖x t.1 ω - η • g t ω - xStar‖ := by
      rw [hx_next]; exact bgdProj_nonexpansive_mem hS_ne hS_closed hS_conv _ hxStar
    have hsq : ‖x (t.1 + 1) ω - xStar‖ ^ 2 ≤ ‖(x t.1 ω - xStar) - η • g t ω‖ ^ 2 := by
      have heq : x t.1 ω - η • g t ω - xStar = (x t.1 ω - xStar) - η • g t ω := by abel
      rw [← heq]; exact pow_le_pow_left₀ (norm_nonneg _) hproj 2
    have hrhs_sq : ‖(x t.1 ω - xStar) - η • g t ω‖ ^ 2 =
        ‖x t.1 ω - xStar‖ ^ 2 - 2 * (η * inner ℝ (g t ω) (x t.1 ω - xStar)) +
          η ^ 2 * ‖g t ω‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη_pos.le,
        real_inner_comm (g t ω) (x t.1 ω - xStar), mul_pow]
    rw [hrhs_sq] at hsq
    have hg_sq : ‖g t ω‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg_bound t ω) 2
    have h2η : 0 < 2 * η := by positivity
    rw [le_div_iff₀ h2η]
    nlinarith [mul_le_mul_of_nonneg_left hg_sq (sq_nonneg η)]
  have hnorm_sq_int : ∀ t : ℕ, MeasureTheory.Integrable (fun ω => ‖x t ω - xStar‖ ^ 2) μ := by
    intro t
    refine MeasureTheory.Integrable.of_bound ?_ ((2 * R) ^ 2) (Filter.Eventually.of_forall fun ω => ?_)
    · exact (((hx_meas t).sub measurable_const).norm.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hdx : ‖x t ω - xStar‖ ≤ 2 * R := by
        calc ‖x t ω - xStar‖ ≤ ‖x t ω‖ + ‖xStar‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add (hx_norm_le t ω) hxStar_norm
          _ = 2 * R := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) hdx 2
  -- Sum over t : Fin n
  have hstep_int : ∀ t : Fin n,
      (∫ ω, c t (x t.1 ω) ∂μ) - c t xStar ≤
        (∫ ω, ‖x t.1 ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖x (t.1 + 1) ω - xStar‖ ^ 2 ∂μ + η ^ 2 * G ^ 2) / (2 * η) := by
    intro t
    have h1 : (∫ ω, c t (x t.1 ω) ∂μ) - c t xStar = ∫ ω, (c t (x t.1 ω) - c t xStar) ∂μ := by
      rw [MeasureTheory.integral_sub (hc_int t) (MeasureTheory.integrable_const _),
        MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    have h2 : ∫ ω, (c t (x t.1 ω) - c t xStar) ∂μ ≤
        ∫ ω, inner ℝ (grad t (x t.1 ω)) (x t.1 ω - xStar) ∂μ := by
      refine MeasureTheory.integral_mono ((hc_int t).sub (MeasureTheory.integrable_const _))
        (h_unbiased t).1 fun ω => ?_
      exact bgdConvex_first_order (hc_conv t) (hx_mem t.1 ω) hxStar (hc_grad t _ (hx_mem t.1 ω))
    have h3 : ∫ ω, inner ℝ (g t ω) (x t.1 ω - xStar) ∂μ ≤
        ∫ ω, (‖x t.1 ω - xStar‖ ^ 2 - ‖x (t.1 + 1) ω - xStar‖ ^ 2 + η ^ 2 * G ^ 2) / (2 * η) ∂μ := by
      refine MeasureTheory.integral_mono (hinner_g_int t)
        ((((hnorm_sq_int t.1).sub (hnorm_sq_int (t.1 + 1))).add
          (MeasureTheory.integrable_const _)).div_const (2 * η)) (hpot_step t)
    have hsub_i : MeasureTheory.Integrable
        (fun ω => ‖x t.1 ω - xStar‖ ^ 2 - ‖x (t.1 + 1) ω - xStar‖ ^ 2) μ :=
      (hnorm_sq_int t.1).sub (hnorm_sq_int (t.1 + 1))
    have h4 : ∫ ω, (‖x t.1 ω - xStar‖ ^ 2 - ‖x (t.1 + 1) ω - xStar‖ ^ 2 + η ^ 2 * G ^ 2) / (2 * η) ∂μ =
        (∫ ω, ‖x t.1 ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖x (t.1 + 1) ω - xStar‖ ^ 2 ∂μ + η ^ 2 * G ^ 2) / (2 * η) := by
      rw [MeasureTheory.integral_div, MeasureTheory.integral_add hsub_i (MeasureTheory.integrable_const _),
        MeasureTheory.integral_sub (hnorm_sq_int t.1) (hnorm_sq_int (t.1 + 1)),
        MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    linarith [(h_unbiased t).2]
  have hsum_int : (∫ ω, ∑ t : Fin n, c t (x t.1 ω) ∂μ) - ∑ t : Fin n, c t xStar =
      ∑ t : Fin n, ((∫ ω, c t (x t.1 ω) ∂μ) - c t xStar) := by
    rw [bgdIntegral_finset_sum _ (fun t _ => hc_int t), Finset.sum_sub_distrib]
  rw [hsum_int]
  have hsum_le : ∑ t : Fin n, ((∫ ω, c t (x t.1 ω) ∂μ) - c t xStar) ≤
      ∑ t : Fin n, (∫ ω, ‖x t.1 ω - xStar‖ ^ 2 ∂μ -
        ∫ ω, ‖x (t.1 + 1) ω - xStar‖ ^ 2 ∂μ + η ^ 2 * G ^ 2) / (2 * η) :=
    Finset.sum_le_sum fun t _ => hstep_int t
  have htel : ∀ m : ℕ,
      ∑ t ∈ Finset.range m, (∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂μ) =
        ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖x m ω - xStar‖ ^ 2 ∂μ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_rhs :
      ∑ t : Fin n, (∫ ω, ‖x t.1 ω - xStar‖ ^ 2 ∂μ -
        ∫ ω, ‖x (t.1 + 1) ω - xStar‖ ^ 2 ∂μ + η ^ 2 * G ^ 2) / (2 * η) =
      (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ +
        (n : ℝ) * (η ^ 2 * G ^ 2)) / (2 * η) := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun t =>
        ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂μ), htel n]
  have h0_eq : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ = ‖xStar‖ ^ 2 := by
    simp [x, MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  have hn_nn : 0 ≤ ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hfinal_num : (‖xStar‖ ^ 2 - ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ + (n : ℝ) * (η ^ 2 * G ^ 2)) / (2 * η) ≤
      (R ^ 2 + (n : ℝ) * (η ^ 2 * G ^ 2)) / (2 * η) := by
    have hR2 : ‖xStar‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxStar_norm 2
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hopt : (R ^ 2 + (n : ℝ) * (η ^ 2 * G ^ 2)) / (2 * η) = R * G * Real.sqrt (n : ℝ) := by
    dsimp only [η]
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [hR.ne', hG.ne', hsq_pos.ne']
    nlinarith [hsq2]
  rw [hsum_rhs, h0_eq] at hsum_le
  linarith [hsum_le, hfinal_num, hopt]

theorem prove_claim_2 : claim_2 := by
  intro d n hd hn R G hR hG S hS_closed hS_conv h0S hSR c grad hc_conv hc_grad
    Ω mΩ μ _ g hg_meas hg_bound
  dsimp only
  intro hcond xStar hxStar
  set η : ℝ := R / (G * Real.sqrt (n : ℝ))
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    Nat.rec (fun _ => 0) (fun t prev ω =>
      if h : t < n then bgdProj S (prev ω - η • g ⟨t, h⟩ ω) else prev ω)
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hx_mem : ∀ (t : ℕ) (ω : Ω), x t ω ∈ S := by
    intro t
    induction t with
    | zero => intro _; exact h0S
    | succ t ih =>
      intro ω; dsimp only [x]
      by_cases h : t < n
      · rw [dif_pos h]; exact bgdProj_mem hS_ne hS_closed hS_conv _
      · rw [dif_neg h]; exact ih ω
  have hx_meas : ∀ t : ℕ, Measurable (x t) := by
    intro t
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      dsimp only [x]
      by_cases h : t < n
      · simp only [dif_pos h]
        exact (bgdProj_continuous hS_ne hS_closed hS_conv).measurable.comp
          (ih.sub ((hg_meas ⟨t, h⟩).const_smul η))
      · simp only [dif_neg h]; exact ih
  have hx_norm_le : ∀ (t : ℕ) (ω : Ω), ‖x t ω‖ ≤ R := fun t ω => by
    have := hSR (hx_mem t ω)
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hxStar_norm : ‖xStar‖ ≤ R := by
    have := hSR hxStar
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  refine bgdEGD_core hn hR hG hS_closed hS_conv h0S hSR hc_conv hc_grad hg_meas hg_bound
    xStar hxStar (fun t => ?_)
  set m : MeasurableSpace Ω := MeasurableSpace.comap (x t.1) inferInstance
  have hm : m ≤ mΩ := (hx_meas t.1).comap_le
  have hg_int : MeasureTheory.Integrable (g t) μ :=
    MeasureTheory.Integrable.of_bound (hg_meas t).aestronglyMeasurable G
      (Filter.Eventually.of_forall (hg_bound t))
  have hdx_sm : @MeasureTheory.StronglyMeasurable Ω (EuclideanSpace ℝ (Fin d)) _ m
      (fun ω => x t.1 ω - xStar) := by
    have h1 : @Measurable Ω (EuclideanSpace ℝ (Fin d)) m _ (x t.1) :=
      comap_measurable (x t.1)
    exact (h1.sub measurable_const).stronglyMeasurable
  have hdx_bound : ∀ᵐ ω ∂μ, ‖x t.1 ω - xStar‖ ≤ 2 * R := Filter.Eventually.of_forall fun ω => by
    calc ‖x t.1 ω - xStar‖ ≤ ‖x t.1 ω‖ + ‖xStar‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (hx_norm_le t.1 ω) hxStar_norm
      _ = 2 * R := by ring
  have hinner_int : MeasureTheory.Integrable (fun ω => inner ℝ (x t.1 ω - xStar) (g t ω)) μ := by
    refine MeasureTheory.Integrable.of_bound
      ((((hx_meas t.1).sub measurable_const).aestronglyMeasurable).inner
        (hg_meas t).aestronglyMeasurable) (2 * R * G) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    have hdx : ‖x t.1 ω - xStar‖ ≤ 2 * R := by
      calc ‖x t.1 ω - xStar‖ ≤ ‖x t.1 ω‖ + ‖xStar‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hx_norm_le t.1 ω) hxStar_norm
        _ = 2 * R := by ring
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hdx (hg_bound t ω) (norm_nonneg _) (by positivity))
  have hpull := MeasureTheory.condExp_stronglyMeasurable_bilin_of_bound (innerSL ℝ) hm hdx_sm hg_int
    (2 * R) hdx_bound
  have hpull' : MeasureTheory.condExp m μ (fun ω => inner ℝ (x t.1 ω - xStar) (g t ω)) =ᵐ[μ]
      fun ω => inner ℝ (x t.1 ω - xStar) (MeasureTheory.condExp m μ (g t) ω) := by
    have h1 : (fun ω => ((innerSL ℝ) (x t.1 ω - xStar)) (g t ω)) =
        (fun ω => inner ℝ (x t.1 ω - xStar) (g t ω)) := funext fun _ => innerSL_apply_apply ℝ _ _
    have h2 : (fun ω => ((innerSL ℝ) (x t.1 ω - xStar)) (MeasureTheory.condExp m μ (g t) ω)) =
        (fun ω => inner ℝ (x t.1 ω - xStar) (MeasureTheory.condExp m μ (g t) ω)) :=
      funext fun _ => innerSL_apply_apply ℝ _ _
    rwa [h1, h2] at hpull
  have hgrad_cond_int : MeasureTheory.Integrable
      (fun ω => inner ℝ (x t.1 ω - xStar) (MeasureTheory.condExp m μ (g t) ω)) μ :=
    MeasureTheory.integrable_condExp.congr hpull'
  have hae_eq : (fun ω => inner ℝ (x t.1 ω - xStar) (MeasureTheory.condExp m μ (g t) ω)) =ᵐ[μ]
      (fun ω => inner ℝ (grad t (x t.1 ω)) (x t.1 ω - xStar)) := by
    filter_upwards [hcond t] with ω hω
    rw [hω, real_inner_comm]
  constructor
  · exact hgrad_cond_int.congr hae_eq
  · have hswap : (∫ ω, inner ℝ (g t ω) (x t.1 ω - xStar) ∂μ) =
        ∫ ω, inner ℝ (x t.1 ω - xStar) (g t ω) ∂μ :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => real_inner_comm _ _)
    rw [hswap, ← MeasureTheory.integral_condExp hm]
    have h1 : ∫ ω, MeasureTheory.condExp m μ (fun ω => inner ℝ (x t.1 ω - xStar) (g t ω)) ω ∂μ =
        ∫ ω, inner ℝ (x t.1 ω - xStar) (MeasureTheory.condExp m μ (g t) ω) ∂μ :=
      MeasureTheory.integral_congr_ae hpull'
    rw [h1]
    exact MeasureTheory.integral_congr_ae hae_eq

-- ============================================================================
-- Section C: Proofs of claim_3, claim_4, claim_5, claim_8 (Observations 1-4)
-- ============================================================================

theorem prove_claim_3 : claim_3 := by
  intro d n C α hC hα0 hα1 S hS_conv h0S c hc_conv hc_bound xStar hxStar
  refine ⟨(1 - α) • xStar, ⟨xStar, hxStar, rfl⟩, ?_⟩
  have hterm : ∀ t : Fin n, c t ((1 - α) • xStar) ≤ 2 * α * C + c t xStar := by
    intro t
    have hcomb : (1 - α) • xStar = α • (0 : EuclideanSpace ℝ (Fin d)) + (1 - α) • xStar := by
      rw [smul_zero, zero_add]
    have hcv := (hc_conv t).2 h0S hxStar hα0 (by linarith : 0 ≤ 1 - α) (by ring)
    simp only [smul_eq_mul] at hcv
    rw [← hcomb] at hcv
    have h0 := abs_le.mp (hc_bound t 0 h0S)
    have hx := abs_le.mp (hc_bound t xStar hxStar)
    nlinarith
  calc ∑ t : Fin n, c t ((1 - α) • xStar)
      ≤ ∑ t : Fin n, (2 * α * C + c t xStar) := Finset.sum_le_sum fun t _ => hterm t
    _ = 2 * α * C * (n : ℝ) + ∑ t : Fin n, c t xStar := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring

theorem prove_claim_4 : claim_4 := by
  intro d α r hα0 hα1 hr S hS_conv hrS x hx z hz
  rcases hx with ⟨s, hsS, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  by_cases hαz : α = 0
  · subst hαz
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hz
    simpa [hz] using hsS
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
    let w : EuclideanSpace ℝ (Fin d) := α⁻¹ • (z - (1 - α) • s)
    have hw_mem : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
      calc α⁻¹ * ‖z - (1 - α) • s‖ ≤ α⁻¹ * (α * r) :=
            mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hα_pos.le)
        _ = r := by field_simp [hα_pos.ne']
    have hcomb : z = (1 - α) • s + α • w := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]; abel
    rw [hcomb]
    exact hS_conv hsS (hrS hw_mem) (by linarith) hα_pos.le (by ring)

theorem prove_claim_5 : claim_5 := by
  intro d α r C hα0 hα1 hr hC S hS_conv hrS c hc_conv hc_bound x hx y hy
  have hball : Metric.closedBall x (α * r) ⊆ S := prove_claim_4 d α r hα0.le hα1 hr.le S hS_conv hrS x hx
  have hxS : x ∈ S := hball (Metric.mem_closedBall_self (by positivity))
  have hcx := abs_le.mp (hc_bound x hxS)
  have hcy := abs_le.mp (hc_bound y hy)
  have hαr_pos : 0 < α * r := mul_pos hα0 hr
  by_cases hxy : y = x
  · subst hxy; simp
  · have hdist_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hnorm_sym : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
    rw [hnorm_sym, abs_le]
    by_cases hbig : α * r ≤ ‖y - x‖
    · have hge : 2 * C ≤ (2 * C / (α * r)) * ‖y - x‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hαr_pos]
        nlinarith
      constructor <;> linarith
    · push_neg at hbig
      -- Both directions via z1 = x + (α r / ‖y - x‖)(y - x) ∈ S and z2 = x - (α r / ‖y - x‖)(y - x) ∈ S
      let dir : EuclideanSpace ℝ (Fin d) := (α * r / ‖y - x‖) • (y - x)
      have hdir_norm : ‖dir‖ = α * r := by
        dsimp only [dir]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hdist_pos.ne']
      have hz1_mem : x + dir ∈ S := by
        refine hball ?_
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hdir_norm]
      have hz2_mem : x - dir ∈ S := by
        refine hball ?_
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hdir_norm]
      have hz1 := abs_le.mp (hc_bound (x + dir) hz1_mem)
      have hz2 := abs_le.mp (hc_bound (x - dir) hz2_mem)
      -- Direction 1: c y - c x ≤ (2 C / (α r)) * ‖y - x‖
      have hdir1 : c y - c x ≤ (2 * C / (α * r)) * ‖y - x‖ := by
        let t : ℝ := ‖y - x‖ / (α * r)
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := (div_le_one hαr_pos).mpr hbig.le
        have hcomb : y = (1 - t) • x + t • (x + dir) := by
          dsimp only [t, dir]
          rw [smul_add, smul_smul, sub_smul, one_smul]
          have h1 : (‖y - x‖ / (α * r)) * (α * r / ‖y - x‖) = 1 := by
            field_simp [hαr_pos.ne', hdist_pos.ne']
          rw [h1, one_smul]; abel
        have hcv := hc_conv.2 hxS hz1_mem (by linarith : 0 ≤ 1 - t) ht0 (by ring)
        simp only [smul_eq_mul] at hcv
        rw [← hcomb] at hcv
        have : t * (c (x + dir) - c x) ≤ t * (2 * C) := mul_le_mul_of_nonneg_left (by linarith) ht0
        have heq : t * (2 * C) = (2 * C / (α * r)) * ‖y - x‖ := by dsimp only [t]; ring
        linarith
      -- Direction 2: c x - c y ≤ (2 C / (α r)) * ‖y - x‖
      have hdir2 : c x - c y ≤ (2 * C / (α * r)) * ‖y - x‖ := by
        let t : ℝ := ‖y - x‖ / (α * r + ‖y - x‖)
        have hden : 0 < α * r + ‖y - x‖ := by linarith
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hcomb : x = t • (x - dir) + (1 - t) • y := by
          dsimp only [t, dir]
          have h1mt : 1 - ‖y - x‖ / (α * r + ‖y - x‖) = α * r / (α * r + ‖y - x‖) := by
            field_simp [hden.ne']; ring
          rw [h1mt, smul_sub, smul_smul]
          have hmul : (‖y - x‖ / (α * r + ‖y - x‖)) * (α * r / ‖y - x‖) =
              α * r / (α * r + ‖y - x‖) := by field_simp [hden.ne', hdist_pos.ne']
          rw [hmul, smul_sub]
          have hsum : (‖y - x‖ / (α * r + ‖y - x‖)) • x + (α * r / (α * r + ‖y - x‖)) • x = x := by
            rw [← add_smul]
            have : ‖y - x‖ / (α * r + ‖y - x‖) + α * r / (α * r + ‖y - x‖) = 1 := by
              field_simp [hden.ne']; ring
            rw [this, one_smul]
          calc x = (‖y - x‖ / (α * r + ‖y - x‖)) • x + (α * r / (α * r + ‖y - x‖)) • x := hsum.symm
            _ = (‖y - x‖ / (α * r + ‖y - x‖)) • x -
                ((α * r / (α * r + ‖y - x‖)) • y - (α * r / (α * r + ‖y - x‖)) • x) +
                (α * r / (α * r + ‖y - x‖)) • y := by abel
        have hcv := hc_conv.2 hz2_mem hy ht0 (by linarith : 0 ≤ 1 - t) (by ring)
        simp only [smul_eq_mul] at hcv
        rw [← hcomb] at hcv
        have hle_t : t ≤ ‖y - x‖ / (α * r) :=
          div_le_div_of_nonneg_left hdist_pos.le hαr_pos (by linarith)
        have h1 : t * (c (x - dir) - c y) ≤ t * (2 * C) := mul_le_mul_of_nonneg_left (by linarith) ht0
        have h2 : t * (2 * C) ≤ (‖y - x‖ / (α * r)) * (2 * C) :=
          mul_le_mul_of_nonneg_right hle_t (by linarith)
        have heq : (‖y - x‖ / (α * r)) * (2 * C) = (2 * C / (α * r)) * ‖y - x‖ := by ring
        linarith
      constructor <;> linarith

theorem prove_claim_8 : claim_8 := by
  intro d R L hR hL S hSR T hBS c hc_lip u1 hu1 u2 hu2
  rcases hu1 with ⟨x1, hx1S, rfl⟩
  rcases hu2 with ⟨x2, hx2S, rfl⟩
  simp only [AffineEquiv.symm_apply_apply]
  have h1 : |c x1 - c x2| ≤ L * ‖x1 - x2‖ := hc_lip x1 hx1S x2 hx2S
  have h2 : ‖x1 - x2‖ ≤ R * ‖T x1 - T x2‖ := by
    by_cases heq : T x1 = T x2
    · have : x1 = x2 := T.injective heq
      subst this; simp
    · have hpos : 0 < ‖T x1 - T x2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      let v1 : EuclideanSpace ℝ (Fin d) := ‖T x1 - T x2‖⁻¹ • (T x1 - T x2)
      let v2 : EuclideanSpace ℝ (Fin d) := -v1
      have hv1 : v1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp only [v1]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hv2 : v2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp only [v2]; rw [norm_neg]
        simpa [Metric.mem_closedBall, dist_zero_right] using hv1
      have hy1 : T.symm v1 ∈ S := by
        rcases hBS hv1 with ⟨y, hyS, hy⟩
        rw [← hy, AffineEquiv.symm_apply_apply]; exact hyS
      have hy2 : T.symm v2 ∈ S := by
        rcases hBS hv2 with ⟨y, hyS, hy⟩
        rw [← hy, AffineEquiv.symm_apply_apply]; exact hyS
      have hdiff : T.symm v1 - T.symm v2 = (2 / ‖T x1 - T x2‖) • (x1 - x2) := by
        have hlin : ∀ a b : EuclideanSpace ℝ (Fin d), T.symm a - T.symm b = T.symm.linear (a - b) := by
          intro a b
          have h := T.symm.map_vadd b (a - b)
          simp only [vadd_eq_add, sub_add_cancel] at h
          exact sub_eq_of_eq_add h
        have hv12 : v1 - v2 = (2 / ‖T x1 - T x2‖) • (T x1 - T x2) := by
          dsimp only [v2, v1]
          rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul, div_eq_mul_inv]
        have hsym : x1 - x2 = T.symm.linear (T x1 - T x2) := by
          simpa [AffineEquiv.symm_apply_apply] using hlin (T x1) (T x2)
        calc T.symm v1 - T.symm v2 = T.symm.linear (v1 - v2) := hlin v1 v2
          _ = T.symm.linear ((2 / ‖T x1 - T x2‖) • (T x1 - T x2)) := by rw [hv12]
          _ = (2 / ‖T x1 - T x2‖) • T.symm.linear (T x1 - T x2) := map_smul _ _ _
          _ = (2 / ‖T x1 - T x2‖) • (x1 - x2) := by rw [← hsym]
      have hnorm_y : ‖T.symm v1 - T.symm v2‖ ≤ 2 * R := by
        have h1y := hSR hy1
        have h2y := hSR hy2
        rw [Metric.mem_closedBall, dist_zero_right] at h1y h2y
        calc ‖T.symm v1 - T.symm v2‖ ≤ ‖T.symm v1‖ + ‖T.symm v2‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add h1y h2y
          _ = 2 * R := by ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)] at hnorm_y
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at hnorm_y
      linarith
  calc |c x1 - c x2| ≤ L * ‖x1 - x2‖ := h1
    _ ≤ L * (R * ‖T x1 - T x2‖) := mul_le_mul_of_nonneg_left h2 hL
    _ = (L * R) * ‖T x1 - T x2‖ := by ring


-- ============================================================================
-- Section D: BGD product-measure machinery, McShane extension, Theorem 2 & Corollary 1
-- ============================================================================

private lemma bgdProdMeasure_isProb {d n : ℕ} (hd : 0 < d) :
    MeasureTheory.IsProbabilityMeasure (bgdProdMeasure d n) := by
  haveI := bgdSphereMeasure_isProb hd
  unfold bgdProdMeasure
  infer_instance

private lemma bgdIntegrable_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MeasureTheory.integrable_zero Ω ℝ μ
  | insert a s ha ih =>
    have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma bgdScale_convex {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Convex ℝ S) (a : ℝ) : Convex ℝ (bgdScale a S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ p q hp hq hpq
  refine ⟨p • x + q • y, hS hx hy hp hq hpq, ?_⟩
  dsimp only
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm a p, mul_comm a q]

private lemma bgdScale_closed {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_closed : IsClosed S) {a : ℝ} (ha : a ≠ 0) :
    IsClosed (bgdScale a S) := by
  have heq : bgdScale a S = (fun x : EuclideanSpace ℝ (Fin d) => a⁻¹ • x) ⁻¹' S := by
    ext x
    simp only [bgdScale, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨s, hs, rfl⟩; rw [smul_smul, inv_mul_cancel₀ ha, one_smul]; exact hs
    · intro hx; exact ⟨a⁻¹ • x, hx, by rw [smul_smul, mul_inv_cancel₀ ha, one_smul]⟩
  rw [heq]
  exact hS_closed.preimage (continuous_id.const_smul a⁻¹)

private lemma bgdScale_closed_any {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (a : ℝ) :
    IsClosed (bgdScale a S) := by
  by_cases ha : a = 0
  · subst ha
    have : bgdScale (0 : ℝ) S = {0} := by
      ext x; simp only [bgdScale, Set.mem_image, zero_smul, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, h⟩; exact h.symm
      · intro h; rcases hS_ne with ⟨s, hs⟩; exact ⟨s, hs, h.symm⟩
    rw [this]; exact isClosed_singleton
  · exact bgdScale_closed hS_closed ha

private lemma bgdY_mem {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S)
    (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (α δ ν : ℝ)
    (u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℕ) :
    bgdY S c α δ ν u t ∈ bgdScale (1 - α) S := by
  have h0_scaled : (0 : EuclideanSpace ℝ (Fin d)) ∈ bgdScale (1 - α) S :=
    ⟨0, h0S, smul_zero (1 - α)⟩
  have hne : (bgdScale (1 - α) S).Nonempty := ⟨0, h0_scaled⟩
  have hcl : IsClosed (bgdScale (1 - α) S) := bgdScale_closed_any ⟨0, h0S⟩ hS_closed (1 - α)
  have hcv : Convex ℝ (bgdScale (1 - α) S) := bgdScale_convex hS_conv (1 - α)
  induction t with
  | zero => exact h0_scaled
  | succ t ih =>
    unfold bgdY
    by_cases h : t < n
    · rw [dif_pos h]; exact bgdProj_mem hne hcl hcv _
    · rw [dif_neg h]; exact ih

private lemma bgdX_mem {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {r : ℝ} (hr : 0 ≤ r)
    (hrS : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ S)
    (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {α δ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ α * r) (ν : ℝ)
    (u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : Fin n) :
    bgdX S c α δ ν u t ∈ S := by
  have h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S := hrS (Metric.mem_closedBall_self hr)
  have hy := bgdY_mem hS_closed hS_conv h0S c α δ ν u t.1
  have hball := prove_claim_4 d α r hα0 hα1 hr S hS_conv hrS _ hy
  refine hball ?_
  unfold bgdX
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hδ0, mem_sphere_zero_iff_norm.mp (u t).2, mul_one]
  exact hδ_le

private lemma bgdY_indep {d m : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (c : Fin (m + 1) → EuclideanSpace ℝ (Fin d) → ℝ) (α δ ν : ℝ)
    (t : Fin (m + 1)) (u1 u2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (urest : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (k : ℕ) (hk : k ≤ t.1) :
    bgdY S c α δ ν (t.insertNth u1 urest) k = bgdY S c α δ ν (t.insertNth u2 urest) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt_t : k < t.1 := Nat.lt_of_succ_le hk
    have hlt_n : k < m + 1 := lt_trans hlt_t t.2
    unfold bgdY
    rw [dif_pos hlt_n, dif_pos hlt_n]
    have hne : (⟨k, hlt_n⟩ : Fin (m + 1)) ≠ t := fun h => by
      have := congrArg Fin.val h; simp only at this; omega
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    rw [ih hlt_t.le, ← hj,
      Fin.insertNth_apply_succAbove (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) t u1 urest j,
      Fin.insertNth_apply_succAbove (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) t u2 urest j]

private lemma bgdY_measurable {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {r : ℝ} (hr : 0 ≤ r)
    (hrS : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ S)
    {c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hc_cont : ∀ t, ContinuousOn (c t) S)
    {α δ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ α * r) (ν : ℝ)
    (t : ℕ) :
    Measurable (fun u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      bgdY S c α δ ν u t) := by
  have h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S := hrS (Metric.mem_closedBall_self hr)
  have hne : (bgdScale (1 - α) S).Nonempty := ⟨0, ⟨0, h0S, smul_zero (1 - α)⟩⟩
  have hcl : IsClosed (bgdScale (1 - α) S) := bgdScale_closed_any ⟨0, h0S⟩ hS_closed (1 - α)
  have hcv : Convex ℝ (bgdScale (1 - α) S) := bgdScale_convex hS_conv (1 - α)
  have hproj_meas : Measurable (bgdProj (bgdScale (1 - α) S)) :=
    (bgdProj_continuous hne hcl hcv).measurable
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    unfold bgdY
    by_cases h : t < n
    · simp only [dif_pos h]
      have hx_meas : Measurable (fun u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
          bgdY S c α δ ν u t + δ • (u ⟨t, h⟩).1) :=
        ih.add ((continuous_id.const_smul δ).measurable.comp
          (continuous_subtype_val.measurable.comp (measurable_pi_apply (⟨t, h⟩ : Fin n))))
      have hx_sub : Measurable (fun u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
          (⟨bgdY S c α δ ν u t + δ • (u ⟨t, h⟩).1,
            bgdX_mem hS_closed hS_conv hr hrS c hα0 hα1 hδ0 hδ_le ν u ⟨t, h⟩⟩ : S)) :=
        hx_meas.subtype_mk
      have hc_sub : Continuous (fun z : S => c ⟨t, h⟩ z.1) :=
        continuousOn_iff_continuous_restrict.mp (hc_cont ⟨t, h⟩)
      have hc_meas : Measurable (fun u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
          c ⟨t, h⟩ (bgdY S c α δ ν u t + δ • (u ⟨t, h⟩).1)) :=
        hc_sub.measurable.comp hx_sub
      exact hproj_meas.comp (ih.sub ((measurable_const.mul hc_meas).smul
        (continuous_subtype_val.measurable.comp (measurable_pi_apply _))))
    · simp only [dif_neg h]; exact ih

private lemma bgdProd_integral_coord {d m : ℕ} (hd : 0 < d) (t : Fin (m + 1))
    {F : (Fin (m + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ}
    (hF : MeasureTheory.Integrable F (bgdProdMeasure d (m + 1))) :
    ∫ u, F u ∂(bgdProdMeasure d (m + 1)) =
      ∫ urest, (∫ ut, F (t.insertNth ut urest) ∂(bgdSphereMeasure d))
        ∂(bgdProdMeasure d m) := by
  haveI := bgdSphereMeasure_isProb hd
  unfold bgdProdMeasure
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => bgdSphereMeasure d) t
  have hcomp := hmp.symm.integral_comp' (g := F)
  have heq : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      (Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =>
      F ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (m + 1) => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) t).symm p)) =
      (fun p => F (t.insertNth p.1 p.2)) := by
    ext ⟨ut, urest⟩; rfl
  have hint_prod : MeasureTheory.Integrable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        (Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) => F (t.insertNth p.1 p.2))
      ((bgdSphereMeasure d).prod (MeasureTheory.Measure.pi fun _ : Fin m => bgdSphereMeasure d)) := by
    rw [← heq]
    exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
  rw [← hcomp, heq, MeasureTheory.integral_prod_symm _ hint_prod]

-- McShane convex L-Lipschitz extension from convex nonempty set S to all of R^d
private noncomputable def bgdConvexLipExt {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun z : S => f z.1 + L * ‖y - z.1‖) '' Set.univ)

private lemma bgdConvexLipExt_bddBelow {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS_ne : S.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * ‖x - y‖)
    (y : EuclideanSpace ℝ (Fin d)) :
    BddBelow ((fun z : S => f z.1 + L * ‖y - z.1‖) '' Set.univ) := by
  rcases hS_ne with ⟨x0, hx0⟩
  refine ⟨f x0 - L * ‖y - x0‖, ?_⟩
  rintro _ ⟨⟨z, hz⟩, _, rfl⟩
  have h1 := (abs_le.mp (hlip x0 hx0 z hz)).2
  have htri : ‖x0 - z‖ ≤ ‖y - x0‖ + ‖y - z‖ := by
    calc ‖x0 - z‖ = ‖(y - z) - (y - x0)‖ := by congr 1; abel
      _ ≤ ‖y - z‖ + ‖y - x0‖ := norm_sub_le _ _
      _ = ‖y - x0‖ + ‖y - z‖ := add_comm _ _
  have hmul := mul_le_mul_of_nonneg_left htri hL
  rw [mul_add] at hmul
  dsimp only
  linarith

private lemma bgdConvexLipExt_le {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS_ne : S.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * ‖x - y‖)
    (y : EuclideanSpace ℝ (Fin d)) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ S) :
    bgdConvexLipExt S L f y ≤ f z + L * ‖y - z‖ :=
  csInf_le (bgdConvexLipExt_bddBelow hS_ne hL hlip y) ⟨⟨z, hz⟩, Set.mem_univ _, rfl⟩

private lemma bgdConvexLipExt_eq_on {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * ‖x - y‖)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    bgdConvexLipExt S L f x = f x := by
  apply le_antisymm
  · have h := bgdConvexLipExt_le ⟨x, hx⟩ hL hlip x hx
    simpa using h
  · refine le_csInf ⟨f x + L * ‖x - x‖, ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨⟨z, hz⟩, _, rfl⟩
    have h1 := (abs_le.mp (hlip x hx z hz)).2
    linarith

private lemma bgdConvexLipExt_lip {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS_ne : S.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * ‖x - y‖)
    (y1 y2 : EuclideanSpace ℝ (Fin d)) :
    |bgdConvexLipExt S L f y1 - bgdConvexLipExt S L f y2| ≤ L * ‖y1 - y2‖ := by
  have h1 : ∀ a b : EuclideanSpace ℝ (Fin d),
      bgdConvexLipExt S L f a - bgdConvexLipExt S L f b ≤ L * ‖a - b‖ := by
    intro a b
    have hne_set : ((fun z : S => f z.1 + L * ‖b - z.1‖) '' Set.univ).Nonempty := by
      rcases hS_ne with ⟨x0, hx0⟩; exact ⟨_, ⟨⟨x0, hx0⟩, Set.mem_univ _, rfl⟩⟩
    have hge : bgdConvexLipExt S L f a - L * ‖a - b‖ ≤ bgdConvexLipExt S L f b := by
      refine le_csInf hne_set ?_
      rintro _ ⟨⟨z, hz⟩, _, rfl⟩
      have hle := bgdConvexLipExt_le hS_ne hL hlip a hz
      have htri : ‖a - z‖ ≤ ‖a - b‖ + ‖b - z‖ := by
        calc ‖a - z‖ = ‖(a - b) + (b - z)‖ := by congr 1; abel
          _ ≤ ‖a - b‖ + ‖b - z‖ := norm_add_le _ _
      nlinarith [mul_le_mul_of_nonneg_left htri hL]
    linarith
  rw [abs_le]
  exact ⟨by have := h1 y2 y1; rw [norm_sub_rev] at this; linarith, h1 y1 y2⟩

private lemma bgdConvexLipExt_continuous {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS_ne : S.Nonempty) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * ‖x - y‖) :
    Continuous (bgdConvexLipExt S L f) := by
  let K : NNReal := ⟨L, hL⟩
  refine LipschitzWith.continuous (K := K) fun y1 y2 => ?_
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    show (K : ℝ) = L from rfl, ← ENNReal.ofReal_mul hL]
  exact ENNReal.ofReal_le_ofReal (bgdConvexLipExt_lip hS_ne hL hlip y1 y2)

private lemma bgdConvexLipExt_convex {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S) (hL : 0 ≤ L)
    (hconv : ConvexOn ℝ S f)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * ‖x - y‖) :
    ConvexOn ℝ Set.univ (bgdConvexLipExt S L f) := by
  refine ⟨convex_univ, fun y1 _ y2 _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hstep : ∀ z1 ∈ S, ∀ z2 ∈ S,
      bgdConvexLipExt S L f (a • y1 + b • y2) ≤
        a * (f z1 + L * ‖y1 - z1‖) + b * (f z2 + L * ‖y2 - z2‖) := by
    intro z1 hz1 z2 hz2
    have hzm : a • z1 + b • z2 ∈ S := hS_conv hz1 hz2 ha hb hab
    have hle := bgdConvexLipExt_le hS_ne hL hlip (a • y1 + b • y2) hzm
    have hfc := hconv.2 hz1 hz2 ha hb hab
    simp only [smul_eq_mul] at hfc
    have hnorm : ‖(a • y1 + b • y2) - (a • z1 + b • z2)‖ ≤ a * ‖y1 - z1‖ + b * ‖y2 - z2‖ := by
      have heq : (a • y1 + b • y2) - (a • z1 + b • z2) = a • (y1 - z1) + b • (y2 - z2) := by
        rw [smul_sub, smul_sub]; abel
      rw [heq]
      calc ‖a • (y1 - z1) + b • (y2 - z2)‖ ≤ ‖a • (y1 - z1)‖ + ‖b • (y2 - z2)‖ := norm_add_le _ _
        _ = a * ‖y1 - z1‖ + b * ‖y2 - z2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith [mul_le_mul_of_nonneg_left hnorm hL]
  have hne1 : ((fun z : S => f z.1 + L * ‖y1 - z.1‖) '' Set.univ).Nonempty := by
    rcases hS_ne with ⟨x0, hx0⟩; exact ⟨_, ⟨⟨x0, hx0⟩, Set.mem_univ _, rfl⟩⟩
  have hne2 : ((fun z : S => f z.1 + L * ‖y2 - z.1‖) '' Set.univ).Nonempty := by
    rcases hS_ne with ⟨x0, hx0⟩; exact ⟨_, ⟨⟨x0, hx0⟩, Set.mem_univ _, rfl⟩⟩
  by_contra hlt
  push_neg at hlt
  set ε : ℝ := bgdConvexLipExt S L f (a • y1 + b • y2) -
    (a * bgdConvexLipExt S L f y1 + b * bgdConvexLipExt S L f y2)
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨_, ⟨⟨z1, hz1⟩, _, rfl⟩, hz1_lt⟩ := Real.lt_sInf_add_pos hne1 (half_pos hε)
  obtain ⟨_, ⟨⟨z2, hz2⟩, _, rfl⟩, hz2_lt⟩ := Real.lt_sInf_add_pos hne2 (half_pos hε)
  have hcomb := hstep z1 hz1 z2 hz2
  have h1 := mul_le_mul_of_nonneg_left hz1_lt.le ha
  have h2 := mul_le_mul_of_nonneg_left hz2_lt.le hb
  have hsum_eq : a * (bgdConvexLipExt S L f y1 + ε / 2) + b * (bgdConvexLipExt S L f y2 + ε / 2) =
      a * bgdConvexLipExt S L f y1 + b * bgdConvexLipExt S L f y2 + (a + b) * (ε / 2) := by ring
  rw [hab, one_mul] at hsum_eq
  have hε_eq : bgdConvexLipExt S L f (a • y1 + b • y2) =
      a * bgdConvexLipExt S L f y1 + b * bgdConvexLipExt S L f y2 + ε := by
    dsimp only [ε]; ring
  dsimp only [bgdConvexLipExt] at h1 h2 hcomb hsum_eq hε_eq
  linarith

-- Smooth function properties: convexity and Jensen lower bound bgdSmooth f δ y ≥ f y
private lemma bgdSmooth_convex {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f) (δ : ℝ) :
    ConvexOn ℝ Set.univ (bgdSmooth f δ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold bgdSmooth
  simp only [smul_eq_mul]
  have hvol_nn : 0 ≤ (MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ :=
    inv_nonneg.mpr MeasureTheory.measureReal_nonneg
  have hint_x : MeasureTheory.IntegrableOn (fun v : EuclideanSpace ℝ (Fin d) => f (x + δ • v))
      (Metric.closedBall 0 1) MeasureTheory.volume :=
    (hf_cont.comp (continuous_const.add (continuous_id.const_smul δ))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have hint_y : MeasureTheory.IntegrableOn (fun v : EuclideanSpace ℝ (Fin d) => f (y + δ • v))
      (Metric.closedBall 0 1) MeasureTheory.volume :=
    (hf_cont.comp (continuous_const.add (continuous_id.const_smul δ))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have hint_xy : MeasureTheory.IntegrableOn
      (fun v : EuclideanSpace ℝ (Fin d) => f ((a • x + b • y) + δ • v))
      (Metric.closedBall 0 1) MeasureTheory.volume :=
    (hf_cont.comp (continuous_const.add (continuous_id.const_smul δ))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have hmono : ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      f ((a • x + b • y) + δ • v) ≤
      a * (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f (x + δ • v)) +
      b * (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f (y + δ • v)) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (hint_x.const_mul a) (hint_y.const_mul b)]
    refine MeasureTheory.setIntegral_mono_on hint_xy ((hint_x.const_mul a).add (hint_y.const_mul b))
      measurableSet_closedBall fun v _ => ?_
    have hcomb : (a • x + b • y) + δ • v = a • (x + δ • v) + b • (y + δ • v) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [hcomb]
    have hcv := hf_conv.2 (Set.mem_univ (x + δ • v)) (Set.mem_univ (y + δ • v)) ha hb hab
    simp only [smul_eq_mul] at hcv
    exact hcv
  have hmul := mul_le_mul_of_nonneg_left hmono hvol_nn
  linarith

private lemma bgdSmooth_ge {d : ℕ} (hd : 0 < d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f) (δ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ bgdSmooth f δ y := by
  haveI := bgdNontrivial hd
  unfold bgdSmooth
  have hvol_pos : 0 < MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [MeasureTheory.Measure.real, MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball]
    exact ENNReal.toReal_pos bgdVolBall_pos.ne' bgdVolBall_ne_top
  have hneg_int : ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f (y + δ • (-v)) =
      ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f (y + δ • v) := by
    rw [← MeasureTheory.integral_indicator measurableSet_closedBall,
      ← MeasureTheory.integral_indicator measurableSet_closedBall]
    have hmp : MeasureTheory.MeasurePreserving Neg.neg
        (MeasureTheory.volume (α := EuclideanSpace ℝ (Fin d))) MeasureTheory.volume :=
      MeasureTheory.Measure.measurePreserving_neg _
    have hcomp := hmp.integral_comp (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
      (Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (fun v => f (y + δ • v)))
    rw [← hcomp]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have hmem : -v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ↔
        v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right]
    dsimp only
    by_cases hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
    · rw [Set.indicator_of_mem (hmem.mpr hv), Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem (mt hmem.mp hv), Set.indicator_of_notMem hv]
  have hint_pos : MeasureTheory.IntegrableOn (fun v : EuclideanSpace ℝ (Fin d) => f (y + δ • v))
      (Metric.closedBall 0 1) MeasureTheory.volume :=
    (hf_cont.comp (continuous_const.add (continuous_id.const_smul δ))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have hint_neg : MeasureTheory.IntegrableOn (fun v : EuclideanSpace ℝ (Fin d) => f (y + δ • (-v)))
      (Metric.closedBall 0 1) MeasureTheory.volume :=
    (hf_cont.comp (continuous_const.add (continuous_neg.const_smul δ))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)
  have havg : 2 * MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * f y ≤
      2 * ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f (y + δ • v) := by
    have hconst : ∫ _v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (2 * f y) =
        MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * (2 * f y) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    have hmono : ∫ _v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (2 * f y) ≤
        ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (f (y + δ • v) + f (y + δ • (-v))) := by
      refine MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrableOn_const (by rw [MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball]; exact bgdVolBall_ne_top))
        (hint_pos.add hint_neg) measurableSet_closedBall fun v _ => ?_
      have hmid : y = (1 / 2 : ℝ) • (y + δ • v) + (1 / 2 : ℝ) • (y + δ • (-v)) := by
        rw [smul_add, smul_add, smul_neg, smul_neg, add_add_add_comm, add_neg_cancel, add_zero,
          ← add_smul]
        norm_num
      have hcv := hf_conv.2 (Set.mem_univ (y + δ • v)) (Set.mem_univ (y + δ • (-v)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hcv
      rw [← hmid] at hcv
      linarith
    rw [MeasureTheory.integral_add hint_pos hint_neg, hneg_int, hconst] at hmono
    linarith
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * f y ≤
      ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f (y + δ • v))
    (inv_nonneg.mpr hvol_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul] at hmul
  exact hmul

-- Master BGD regret bound given convex extensions cExt agreeing with c on B(y, δ) for y ∈ (1-α)S
private lemma bgdMasterBound_core {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {r R C Leff α δ : ℝ} (hr : 0 < r) (hR : 0 < R) (hC : 0 < C) (hLeff : 0 ≤ Leff)
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ_le : δ ≤ α * r)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hrS : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ S)
    (hSR : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    {c cExt : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_cont : ∀ t, ContinuousOn (c t) S)
    (hc_bound : ∀ t, ∀ x ∈ S, |c t x| ≤ C)
    (hc_lip_eff : ∀ t, ∀ x ∈ bgdScale (1 - α) S, ∀ y ∈ S, |c t x - c t y| ≤ Leff * ‖x - y‖)
    (hcExt_cont : ∀ t, Continuous (cExt t))
    (hcExt_conv : ∀ t, ConvexOn ℝ Set.univ (cExt t))
    (hcExt_eq : ∀ t, ∀ x ∈ bgdScale (1 - α) S, ∀ z ∈ Metric.closedBall x δ, cExt t z = c t z)
    (xStar : EuclideanSpace ℝ (Fin d)) (hxStar : xStar ∈ S) :
    let ν : ℝ := R / (C * Real.sqrt (n : ℝ))
    (∫ u, ∑ t : Fin n, c t (bgdX S c α δ ν u t) ∂(bgdProdMeasure d n)) -
      ∑ t : Fin n, c t xStar ≤
      R * (d : ℝ) * C * Real.sqrt (n : ℝ) / δ + 2 * δ * Leff * (n : ℝ) +
      (∑ t : Fin n, c t ((1 - α) • xStar) - ∑ t : Fin n, c t xStar) := by
  dsimp only
  haveI := bgdNontrivial hd
  haveI := bgdSphereMeasure_isProb hd
  haveI := bgdProdMeasure_isProb (n := n) hd
  set ν : ℝ := R / (C * Real.sqrt (n : ℝ))
  set Sα : Set (EuclideanSpace ℝ (Fin d)) := bgdScale (1 - α) S
  have h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S := hrS (Metric.mem_closedBall_self hr.le)
  have h0Sα : (0 : EuclideanSpace ℝ (Fin d)) ∈ Sα := ⟨0, h0S, smul_zero (1 - α)⟩
  have hSα_closed : IsClosed Sα := bgdScale_closed_any ⟨0, h0S⟩ hS_closed (1 - α)
  have hSα_conv : Convex ℝ Sα := bgdScale_convex hS_conv (1 - α)
  have hSα_R : Sα ⊆ Metric.closedBall 0 R := by
    rintro _ ⟨s, hs, rfl⟩
    have h1 := hSR hs
    rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg s]
  set G : ℝ := (d : ℝ) * C / δ
  have hG_pos : 0 < G := by dsimp only [G]; positivity
  set cHat : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun t => bgdSmooth (cExt t) δ
  set gradHat : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t x => ((d : ℝ) / δ) • bgdSphereExpect d (fun u => cExt t (x + δ • u.1) • u.1)
  have hcHat_conv : ∀ t, ConvexOn ℝ Sα (cHat t) := fun t =>
    (bgdSmooth_convex (hcExt_cont t) (hcExt_conv t) δ).subset (Set.subset_univ _) hSα_conv
  have hcHat_grad : ∀ t, ∀ x ∈ Sα, HasGradientAt (cHat t) (gradHat t x) x := fun t x _ =>
    bgdSmooth_hasGradientAt hd hδ0 (hcExt_cont t) x
  let g : Fin n → (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) →
      EuclideanSpace ℝ (Fin d) :=
    fun t u => (((d : ℝ) / δ) * c t (bgdX S c α δ ν u t)) • (u t).1
  have hg_meas : ∀ t, Measurable (g t) := by
    intro t
    have hy_m := bgdY_measurable hS_closed hS_conv hr.le hrS hc_cont hα0.le hα1.le hδ0.le hδ_le ν t.1
    have hx_m : Measurable (fun u => bgdX S c α δ ν u t) :=
      hy_m.add ((continuous_subtype_val.measurable.comp (measurable_pi_apply t)).const_smul δ)
    have hx_sub : Measurable (fun u => (⟨bgdX S c α δ ν u t,
        bgdX_mem hS_closed hS_conv hr.le hrS c hα0.le hα1.le hδ0.le hδ_le ν u t⟩ : S)) :=
      hx_m.subtype_mk
    have hc_m : Measurable (fun u => c t (bgdX S c α δ ν u t)) :=
      (continuousOn_iff_continuous_restrict.mp (hc_cont t)).measurable.comp hx_sub
    exact (measurable_const.mul hc_m).smul (continuous_subtype_val.measurable.comp (measurable_pi_apply t))
  have hg_bound : ∀ t u, ‖g t u‖ ≤ G := by
    intro t u
    dsimp only [g, G]
    rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp (u t).2, mul_one, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / δ)]
    have hc_b := hc_bound t _ (bgdX_mem hS_closed hS_conv hr.le hrS c hα0.le hα1.le hδ0.le hδ_le ν u t)
    calc ((d : ℝ) / δ) * |c t (bgdX S c α δ ν u t)| ≤ ((d : ℝ) / δ) * C :=
          mul_le_mul_of_nonneg_left hc_b (by positivity)
      _ = (d : ℝ) * C / δ := by ring
  -- Verify EGD iterates match bgdY
  set η : ℝ := R / (G * Real.sqrt (n : ℝ))
  have hη_eq : ∀ t u, η • g t u = (ν * c t (bgdX S c α δ ν u t)) • (u t).1 := by
    intro t u
    dsimp only [g, η, G, ν]
    rw [smul_smul]
    congr 1
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    field_simp [hδ0.ne', hd_ne, hC.ne', hsq_ne]
  let xEGD : ℕ → (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) →
      EuclideanSpace ℝ (Fin d) :=
    Nat.rec (fun _ => 0) (fun t prev u =>
      if h : t < n then bgdProj Sα (prev u - η • g ⟨t, h⟩ u) else prev u)
  have hx_eq_y : ∀ (t : ℕ) u, xEGD t u = bgdY S c α δ ν u t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro u
      change (if h : t < n then bgdProj Sα (xEGD t u - η • g ⟨t, h⟩ u) else xEGD t u) = _
      unfold bgdY
      by_cases h : t < n
      · rw [dif_pos h, dif_pos h, ih u, hη_eq ⟨t, h⟩ u]; rfl
      · rw [dif_neg h, dif_neg h, ih u]
  set x' : EuclideanSpace ℝ (Fin d) := (1 - α) • xStar
  have hx'_mem : x' ∈ Sα := ⟨xStar, hxStar, rfl⟩
  -- Unbiasedness via product-measure marginalization on coordinate t
  have h_unbiased : ∀ t : Fin n,
      MeasureTheory.Integrable
        (fun u => inner ℝ (gradHat t (xEGD t.1 u)) (xEGD t.1 u - x')) (bgdProdMeasure d n) ∧
      ∫ u, inner ℝ (g t u) (xEGD t.1 u - x') ∂(bgdProdMeasure d n) =
        ∫ u, inner ℝ (gradHat t (xEGD t.1 u)) (xEGD t.1 u - x') ∂(bgdProdMeasure d n) := by
    intro t
    have hSα_comp : IsCompact Sα := (isCompact_closedBall 0 R).of_isClosed_subset hSα_closed hSα_R
    have hgrad_cont : Continuous (gradHat t) := bgdSmooth_grad_continuous hd hδ0 (hcExt_cont t)
    have hx_meas : Measurable (xEGD t.1) := by
      have : xEGD t.1 = fun u => bgdY S c α δ ν u t.1 := funext (hx_eq_y t.1)
      rw [this]
      exact bgdY_measurable hS_closed hS_conv hr.le hrS hc_cont hα0.le hα1.le hδ0.le hδ_le ν t.1
    obtain ⟨z0, _, hz0⟩ := hSα_comp.exists_isMaxOn ⟨0, h0Sα⟩ hgrad_cont.norm.continuousOn
    have hgrad_int : MeasureTheory.Integrable
        (fun u => inner ℝ (gradHat t (xEGD t.1 u)) (xEGD t.1 u - x')) (bgdProdMeasure d n) := by
      refine MeasureTheory.Integrable.of_bound
        ((hgrad_cont.measurable.comp hx_meas).aestronglyMeasurable.inner
          (hx_meas.sub measurable_const).aestronglyMeasurable)
        (‖gradHat t z0‖ * (2 * R)) (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs]
      have hy_m : xEGD t.1 u ∈ Sα := by rw [hx_eq_y]; exact bgdY_mem hS_closed hS_conv h0S c α δ ν u t.1
      have hdx : ‖xEGD t.1 u - x'‖ ≤ 2 * R := by
        have h1 := hSα_R hy_m; have h2 := hSα_R hx'_mem
        rw [Metric.mem_closedBall, dist_zero_right] at h1 h2
        calc ‖xEGD t.1 u - x'‖ ≤ ‖xEGD t.1 u‖ + ‖x'‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add h1 h2
          _ = 2 * R := by ring
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hz0 hy_m) hdx (norm_nonneg _) (norm_nonneg _))
    have hg_inner_int : MeasureTheory.Integrable
        (fun u => inner ℝ (g t u) (xEGD t.1 u - x')) (bgdProdMeasure d n) := by
      refine MeasureTheory.Integrable.of_bound
        ((hg_meas t).aestronglyMeasurable.inner
          (hx_meas.sub measurable_const).aestronglyMeasurable)
        (G * (2 * R)) (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs]
      have hy_m : xEGD t.1 u ∈ Sα := by rw [hx_eq_y]; exact bgdY_mem hS_closed hS_conv h0S c α δ ν u t.1
      have hdx : ‖xEGD t.1 u - x'‖ ≤ 2 * R := by
        have h1 := hSα_R hy_m; have h2 := hSα_R hx'_mem
        rw [Metric.mem_closedBall, dist_zero_right] at h1 h2
        calc ‖xEGD t.1 u - x'‖ ≤ ‖xEGD t.1 u‖ + ‖x'‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add h1 h2
          _ = 2 * R := by ring
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hg_bound t u) hdx (norm_nonneg _) hG_pos.le)
    refine ⟨hgrad_int, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [bgdProd_integral_coord hd t hg_inner_int, bgdProd_integral_coord hd t hgrad_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun urest => ?_)
    have hsp_ne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp [Metric.mem_sphere]⟩⟩
    set u0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := Classical.arbitrary _
    set y0 : EuclideanSpace ℝ (Fin d) := bgdY S c α δ ν (t.insertNth u0 urest) t.1
    have hy_const : ∀ ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        xEGD t.1 (t.insertNth ut urest) = y0 := fun ut => by
      rw [hx_eq_y]; exact bgdY_indep S c α δ ν t ut u0 urest t.1 le_rfl
    have hy0_mem : y0 ∈ Sα := bgdY_mem hS_closed hS_conv h0S c α δ ν (t.insertNth u0 urest) t.1
    simp_rw [hy_const]
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    have hpt : ∀ ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        inner ℝ (g t (t.insertNth ut urest)) (y0 - x') =
        ((d : ℝ) / δ) * inner ℝ (cExt t (y0 + δ • ut.1) • ut.1) (y0 - x') := by
      intro ut
      dsimp only [g, bgdX]
      rw [Fin.insertNth_apply_same, bgdY_indep S c α δ ν t ut u0 urest t.1 le_rfl]
      have hz_ball : y0 + δ • ut.1 ∈ Metric.closedBall y0 δ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ0.le, mem_sphere_zero_iff_norm.mp ut.2, mul_one]
      rw [← hcExt_eq t y0 hy0_mem (y0 + δ • ut.1) hz_ball, mul_smul, inner_smul_left]
      simp only [conj_trivial]
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul]
    have hint_v : MeasureTheory.Integrable
        (fun ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => cExt t (y0 + δ • ut.1) • ut.1)
        (bgdSphereMeasure d) :=
      (((hcExt_cont t).comp (continuous_const.add (continuous_subtype_val.const_smul δ))).smul
        continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpull := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (y0 - x')).integral_comp_comm hint_v
    have hpull' : ∫ ut, inner ℝ (cExt t (y0 + δ • ut.1) • ut.1) (y0 - x') ∂(bgdSphereMeasure d) =
        inner ℝ (bgdSphereExpect d (fun ut => cExt t (y0 + δ • ut.1) • ut.1)) (y0 - x') := by
      unfold bgdSphereExpect
      simp_rw [real_inner_comm (y0 - x')]
      simpa only [InnerProductSpace.toDual_apply_apply] using hpull
    rw [hpull']
    dsimp only [gradHat]
    rw [inner_smul_left]
    simp only [conj_trivial]
  -- Apply bgdEGD_core to cHat on Sα
  have hegd := bgdEGD_core hn hR hG_pos hSα_closed hSα_conv h0Sα hSα_R hcHat_conv hcHat_grad
    hg_meas hg_bound x' hx'_mem h_unbiased
  dsimp only at hegd
  -- Relate c t (bgdX) to cHat t (bgdY) and cHat t x' to c t x'
  have hcHat_y_ge : ∀ (t : Fin n) u, c t (bgdY S c α δ ν u t.1) ≤ cHat t (bgdY S c α δ ν u t.1) := by
    intro t u
    have hy_m := bgdY_mem hS_closed hS_conv h0S c α δ ν u t.1
    have h1 := bgdSmooth_ge hd (hcExt_cont t) (hcExt_conv t) δ (bgdY S c α δ ν u t.1)
    rw [hcExt_eq t _ hy_m _ (Metric.mem_closedBall_self hδ0.le)] at h1
    exact h1
  have hcx_le_cHat : ∀ (t : Fin n) u,
      c t (bgdX S c α δ ν u t) ≤ cHat t (bgdY S c α δ ν u t.1) + δ * Leff := by
    intro t u
    have hy_m := bgdY_mem hS_closed hS_conv h0S c α δ ν u t.1
    have hx_m := bgdX_mem hS_closed hS_conv hr.le hrS c hα0.le hα1.le hδ0.le hδ_le ν u t
    have hlip := hc_lip_eff t _ hy_m _ hx_m
    have hdist : ‖bgdY S c α δ ν u t.1 - bgdX S c α δ ν u t‖ = δ := by
      unfold bgdX
      rw [show bgdY S c α δ ν u t.1 - (bgdY S c α δ ν u t.1 + δ • (u t).1) = -(δ • (u t).1) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hδ0.le, mem_sphere_zero_iff_norm.mp (u t).2, mul_one]
    rw [hdist] at hlip
    have hle := (abs_le.mp hlip).1
    linarith [hcHat_y_ge t u]
  have hcHat_x'_le : ∀ t : Fin n, cHat t x' ≤ c t x' + δ * Leff := by
    intro t
    dsimp only [cHat]
    unfold bgdSmooth
    have hvol_pos : 0 < MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [MeasureTheory.Measure.real, MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball]
      exact ENNReal.toReal_pos bgdVolBall_pos.ne' bgdVolBall_ne_top
    have hint : MeasureTheory.IntegrableOn (fun v : EuclideanSpace ℝ (Fin d) => cExt t (x' + δ • v))
        (Metric.closedBall 0 1) MeasureTheory.volume :=
      ((hcExt_cont t).comp (continuous_const.add (continuous_id.const_smul δ))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)
    have hmono : ∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, cExt t (x' + δ • v) ≤
        ∫ _v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (c t x' + δ * Leff) := by
      refine MeasureTheory.setIntegral_mono_on hint
        (MeasureTheory.integrableOn_const (by rw [MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball]; exact bgdVolBall_ne_top))
        measurableSet_closedBall fun v hv => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hv
      have hz_ball : x' + δ • v ∈ Metric.closedBall x' δ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ0.le]
        nlinarith
      have hz_S : x' + δ • v ∈ S :=
        prove_claim_4 d α r hα0.le hα1.le hr.le S hS_conv hrS x' hx'_mem
          (Metric.closedBall_subset_closedBall hδ_le hz_ball)
      rw [hcExt_eq t x' hx'_mem _ hz_ball]
      have hlip := (abs_le.mp (hc_lip_eff t x' hx'_mem (x' + δ • v) hz_S)).1
      have hdist : ‖x' - (x' + δ • v)‖ ≤ δ := by
        rw [show x' - (x' + δ • v) = -(δ • v) by abel, norm_neg, norm_smul,
          Real.norm_of_nonneg hδ0.le]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hdist hLeff]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hvol_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul] at hmul
    exact hmul
  -- Combine integrals
  have hcx_int : MeasureTheory.Integrable
      (fun u => ∑ t : Fin n, c t (bgdX S c α δ ν u t)) (bgdProdMeasure d n) := by
    refine bgdIntegrable_finset_sum _ fun t _ => ?_
    have hy_m := bgdY_measurable hS_closed hS_conv hr.le hrS hc_cont hα0.le hα1.le hδ0.le hδ_le ν t.1
    have hx_m : Measurable (fun u => bgdX S c α δ ν u t) :=
      hy_m.add ((continuous_subtype_val.measurable.comp (measurable_pi_apply t)).const_smul δ)
    have hx_sub : Measurable (fun u => (⟨bgdX S c α δ ν u t,
        bgdX_mem hS_closed hS_conv hr.le hrS c hα0.le hα1.le hδ0.le hδ_le ν u t⟩ : S)) :=
      hx_m.subtype_mk
    refine MeasureTheory.Integrable.of_bound
      (((continuousOn_iff_continuous_restrict.mp (hc_cont t)).measurable.comp hx_sub).aestronglyMeasurable)
      C (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]
    exact hc_bound t _ (bgdX_mem hS_closed hS_conv hr.le hrS c hα0.le hα1.le hδ0.le hδ_le ν u t)
  have hcHat_int : MeasureTheory.Integrable
      (fun u => ∑ t : Fin n, cHat t (xEGD t.1 u)) (bgdProdMeasure d n) := by
    refine bgdIntegrable_finset_sum _ fun t _ => ?_
    have hSα_comp : IsCompact Sα := (isCompact_closedBall 0 R).of_isClosed_subset hSα_closed hSα_R
    have hcont : ContinuousOn (cHat t) Sα := fun y hy =>
      (hcHat_grad t y hy).hasFDerivAt.continuousAt.continuousWithinAt
    obtain ⟨z0, _, hz0⟩ := hSα_comp.exists_isMaxOn ⟨0, h0Sα⟩ (continuous_abs.comp_continuousOn hcont)
    have hx_m : Measurable (xEGD t.1) := by
      have : xEGD t.1 = fun u => bgdY S c α δ ν u t.1 := funext (hx_eq_y t.1)
      rw [this]
      exact bgdY_measurable hS_closed hS_conv hr.le hrS hc_cont hα0.le hα1.le hδ0.le hδ_le ν t.1
    have hx_sub : Measurable (fun u => (⟨xEGD t.1 u, by
        rw [hx_eq_y]; exact bgdY_mem hS_closed hS_conv h0S c α δ ν u t.1⟩ : Sα)) :=
      hx_m.subtype_mk
    refine MeasureTheory.Integrable.of_bound
      (((continuousOn_iff_continuous_restrict.mp hcont).measurable.comp hx_sub).aestronglyMeasurable)
      |cHat t z0| (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]
    exact hz0 (by rw [hx_eq_y]; exact bgdY_mem hS_closed hS_conv h0S c α δ ν u t.1)
  have hint_le : ∫ u, ∑ t : Fin n, c t (bgdX S c α δ ν u t) ∂(bgdProdMeasure d n) ≤
      (∫ u, ∑ t : Fin n, cHat t (xEGD t.1 u) ∂(bgdProdMeasure d n)) + δ * Leff * (n : ℝ) := by
    have hpt : ∀ u, ∑ t : Fin n, c t (bgdX S c α δ ν u t) ≤
        (∑ t : Fin n, cHat t (xEGD t.1 u)) + δ * Leff * (n : ℝ) := fun u => by
      calc ∑ t : Fin n, c t (bgdX S c α δ ν u t)
          ≤ ∑ t : Fin n, (cHat t (bgdY S c α δ ν u t.1) + δ * Leff) :=
            Finset.sum_le_sum fun t _ => hcx_le_cHat t u
        _ = (∑ t : Fin n, cHat t (xEGD t.1 u)) + δ * Leff * (n : ℝ) := by
            simp_rw [← hx_eq_y]
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; ring
    have hmono := MeasureTheory.integral_mono hcx_int
      (hcHat_int.add (MeasureTheory.integrable_const _)) hpt
    dsimp only [Pi.add_apply] at hmono
    rwa [MeasureTheory.integral_add hcHat_int (MeasureTheory.integrable_const _),
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hmono
  have hsum_x' : ∑ t : Fin n, cHat t x' ≤ (∑ t : Fin n, c t x') + δ * Leff * (n : ℝ) := by
    calc ∑ t : Fin n, cHat t x' ≤ ∑ t : Fin n, (c t x' + δ * Leff) :=
          Finset.sum_le_sum fun t _ => hcHat_x'_le t
      _ = (∑ t : Fin n, c t x') + δ * Leff * (n : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
  have hRG_eq : R * G * Real.sqrt (n : ℝ) = R * (d : ℝ) * C * Real.sqrt (n : ℝ) / δ := by
    dsimp only [G]; ring
  linarith

theorem prove_claim_7 : claim_7 := by
  intro d hd r R C L hr hR_ge hC hL
  have hR : 0 < R := lt_of_lt_of_le hr hR_ge
  let K : ℝ := R * (d : ℝ) * C / (3 * r * (L * r + C))
  refine ⟨Nat.ceil (K ^ 2) + 1, fun n hnN hn S hS_closed hS_conv hrS hSR c hc_conv hc_bound hc_lip => ?_⟩
  dsimp only
  intro xStar hxStar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S := hrS (Metric.mem_closedBall_self hr.le)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hK2_lt_n : K ^ 2 < (n : ℝ) := by
    have h1 : (Nat.ceil (K ^ 2) : ℝ) < (n : ℝ) := by exact_mod_cast (show Nat.ceil (K ^ 2) < n by omega)
    exact lt_of_le_of_lt (Nat.le_ceil _) h1
  set δ : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (R * (d : ℝ) * C * r / (3 * (L * r + C)))
  set α : ℝ := δ / r
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hα_pos : 0 < α := div_pos hδ_pos hr
  have hα_lt1 : α < 1 := by
    dsimp only [α, δ]
    have hsq : ((n : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (R * (d : ℝ) * C * r / (3 * (L * r + C))) / r) ^ 2 =
        K / Real.sqrt (n : ℝ) := by
      have hpow : ((n : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt (n : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
        norm_num
      rw [div_pow, mul_pow, hpow, Real.sq_sqrt (by positivity)]
      dsimp only [K]
      field_simp [hr.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    have hlt : K / Real.sqrt (n : ℝ) < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr hn_pos), ← Real.sqrt_sq hK_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hK2_lt_n
    nlinarith [div_nonneg hδ_pos.le hr.le]
  have hc_cont : ∀ t, ContinuousOn (c t) S := fun t => by
    let KL : NNReal := ⟨L, hL.le⟩
    refine LipschitzOnWith.continuousOn (K := KL) fun x hx y hy => ?_
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      show (KL : ℝ) = L from rfl, ← ENNReal.ofReal_mul hL.le]
    exact ENNReal.ofReal_le_ofReal (hc_lip t x hx y hy)
  let cExt : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun t => bgdConvexLipExt S L (c t)
  have hmaster := bgdMasterBound_core hd hn hr hR hC hL.le hα_pos hα_lt1 hδ_pos
    (by dsimp only [α]; rw [div_mul_cancel₀ _ hr.ne']) hS_closed hS_conv hrS hSR hc_cont hc_bound
    (fun t x hx y hy => hc_lip t x (prove_claim_4 d α r hα_pos.le hα_lt1.le hr.le S hS_conv hrS x hx
      (Metric.mem_closedBall_self (by positivity))) y hy)
    (fun t => bgdConvexLipExt_continuous ⟨0, h0S⟩ hL.le (hc_lip t))
    (fun t => bgdConvexLipExt_convex ⟨0, h0S⟩ hS_conv hL.le (hc_conv t) (hc_lip t))
    (fun t x hx z hz => bgdConvexLipExt_eq_on hL.le (hc_lip t)
      (prove_claim_4 d α r hα_pos.le hα_lt1.le hr.le S hS_conv hrS x hx
        (Metric.closedBall_subset_closedBall (by dsimp only [α]; rw [div_mul_cancel₀ _ hr.ne']) hz)))
    xStar hxStar
  have hobs1 : ∑ t : Fin n, c t ((1 - α) • xStar) - ∑ t : Fin n, c t xStar ≤
      2 * α * C * (n : ℝ) := by
    have hterm : ∀ t : Fin n, c t ((1 - α) • xStar) ≤ 2 * α * C + c t xStar := fun t => by
      have hcomb : (1 - α) • xStar = α • (0 : EuclideanSpace ℝ (Fin d)) + (1 - α) • xStar := by
        rw [smul_zero, zero_add]
      have hcv := (hc_conv t).2 h0S hxStar hα_pos.le (by linarith : 0 ≤ 1 - α) (by ring)
      simp only [smul_eq_mul] at hcv
      rw [← hcomb] at hcv
      have h0 := abs_le.mp (hc_bound t 0 h0S)
      have hx := abs_le.mp (hc_bound t xStar hxStar)
      nlinarith
    have hsum : ∑ t : Fin n, c t ((1 - α) • xStar) ≤ ∑ t : Fin n, (2 * α * C + c t xStar) :=
      Finset.sum_le_sum fun t _ => hterm t
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    linarith
  -- Algebraic simplification of R d C √n / δ + 2 δ L n + 2 α C n ≤ 2 n^(3/4) √(3 R d C (L + C/r))
  have hcomb_le : R * (d : ℝ) * C * Real.sqrt (n : ℝ) / δ + 2 * δ * L * (n : ℝ) + 2 * α * C * (n : ℝ) ≤
      R * (d : ℝ) * C * Real.sqrt (n : ℝ) / δ + 3 * δ * (L + C / r) * (n : ℝ) := by
    have heq : 2 * δ * L * (n : ℝ) + 2 * α * C * (n : ℝ) = 2 * δ * (L + C / r) * (n : ℝ) := by
      dsimp only [α]; field_simp [hr.ne']
    rw [add_assoc, heq]
    nlinarith [mul_nonneg (mul_nonneg hδ_pos.le (by positivity : 0 ≤ L + C / r)) hn_pos.le]
  have halg : R * (d : ℝ) * C * Real.sqrt (n : ℝ) / δ + 3 * δ * (L + C / r) * (n : ℝ) =
      2 * ((n : ℝ) ^ ((3 : ℝ) / 4)) * Real.sqrt (3 * R * (d : ℝ) * C * (L + C / r)) := by
    set A : ℝ := R * (d : ℝ) * C
    set B : ℝ := 3 * (L + C / r)
    have hA : 0 < A := by dsimp only [A]; positivity
    have hB : 0 < B := by dsimp only [B]; positivity
    have hδ_eq : δ = (n : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (A / B) := by
      dsimp only [δ, A, B]; congr 1; field_simp [hr.ne']
    have hpow1 : Real.sqrt (n : ℝ) / (n : ℝ) ^ (-(1 : ℝ) / 4) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]; norm_num
    have hpow2 : (n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]; norm_num
    have hrt1 : A / Real.sqrt (A / B) = Real.sqrt (A * B) := by
      rw [Real.sqrt_div hA.le, div_div_eq_mul_div, Real.sqrt_mul hA.le]
      have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
      have hA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
      field_simp [hA_ne]; nlinarith [hsqA]
    have hrt2 : B * Real.sqrt (A / B) = Real.sqrt (A * B) := by
      rw [Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
      have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB.le
      have hB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
      field_simp [hB_ne]; nlinarith [hsqB]
    have h1 : A * Real.sqrt (n : ℝ) / δ = (n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * B) := by
      rw [hδ_eq]
      calc A * Real.sqrt (n : ℝ) / ((n : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (A / B))
          = (Real.sqrt (n : ℝ) / (n : ℝ) ^ (-(1 : ℝ) / 4)) * (A / Real.sqrt (A / B)) := by ring
        _ = (n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * B) := by rw [hpow1, hrt1]
    have h2 : 3 * δ * (L + C / r) * (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * B) := by
      rw [hδ_eq]
      calc 3 * ((n : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (A / B)) * (L + C / r) * (n : ℝ)
          = ((n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ)) * (B * Real.sqrt (A / B)) := by dsimp only [B]; ring
        _ = (n : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (A * B) := by rw [hpow2, hrt2]
    have hAB : 3 * R * (d : ℝ) * C * (L + C / r) = A * B := by dsimp only [A, B]; ring
    rw [hAB]
    dsimp only [A] at h1
    linarith [h1, h2]
  dsimp only at hmaster
  linarith

private lemma bgdClaim9_obs1_d1 {d n : ℕ} (hd1 : d = 1) {C α : ℝ} (hC : 0 < C)
    (hα_pos : 0 < α) (hα_lt1 : α < 1)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hBS : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ T '' S)
    (hST : T '' S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((101 / 100 : ℝ) * (d : ℝ)))
    {c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc'_conv : ∀ t, ConvexOn ℝ (T '' S) (fun u => c t (T.symm u)))
    (hc'_bound : ∀ t, ∀ u ∈ T '' S, |c t (T.symm u)| ≤ C)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ S) :
    ∑ t : Fin n, c t (T.symm ((1 - α) • T xStar)) - ∑ t : Fin n, c t xStar ≤
      (202 / 201 : ℝ) * α * C * (n : ℝ) := by
  have h0S' : (0 : EuclideanSpace ℝ (Fin d)) ∈ T '' S := hBS (Metric.mem_closedBall_self zero_le_one)
  have hx'_S' : T xStar ∈ T '' S := ⟨xStar, hxStar, rfl⟩
  have hterm : ∀ t : Fin n, c t (T.symm ((1 - α) • T xStar)) - c t xStar ≤ (202 / 201 : ℝ) * α * C := by
    intro t
    have hcv := (hc'_conv t).2 h0S' hx'_S' hα_pos.le (by linarith : 0 ≤ 1 - α) (by ring)
    simp only [smul_eq_mul, smul_zero, zero_add] at hcv
    have h0_gap : c t (T.symm 0) - c t (T.symm (T xStar)) ≤ (202 / 201 : ℝ) * C := by
      by_cases hTx0 : T xStar = 0
      · rw [hTx0, sub_self]; positivity
      · have hnorm_pos : 0 < ‖T xStar‖ := norm_pos_iff.mpr hTx0
        have hnorm_le : ‖T xStar‖ ≤ (101 / 100 : ℝ) := by
          have h := hST hx'_S'
          rw [Metric.mem_closedBall, dist_zero_right] at h
          simpa [hd1] using h
        let z : EuclideanSpace ℝ (Fin d) := -(‖T xStar‖⁻¹ • T xStar)
        have hz_mem : z ∈ T '' S := by
          refine hBS ?_
          rw [Metric.mem_closedBall, dist_zero_right]
          dsimp only [z]
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
            inv_mul_cancel₀ hnorm_pos.ne']
        have hden_pos : 0 < 1 + ‖T xStar‖ := by linarith
        have hcomb0 : (0 : EuclideanSpace ℝ (Fin d)) =
            (1 / (1 + ‖T xStar‖)) • T xStar + (‖T xStar‖ / (1 + ‖T xStar‖)) • z := by
          dsimp only [z]
          rw [smul_neg, smul_smul]
          have h1 : ‖T xStar‖ / (1 + ‖T xStar‖) * ‖T xStar‖⁻¹ = 1 / (1 + ‖T xStar‖) := by
            field_simp [hden_pos.ne', hnorm_pos.ne']
          rw [h1]; abel
        have hcv0 := (hc'_conv t).2 hx'_S' hz_mem
          (div_nonneg zero_le_one hden_pos.le)
          (div_nonneg (norm_nonneg _) hden_pos.le)
          (by field_simp [hden_pos.ne'])
        simp only [smul_eq_mul] at hcv0
        rw [← hcomb0] at hcv0
        have hcz := abs_le.mp (hc'_bound t z hz_mem)
        have hcx := abs_le.mp (hc'_bound t (T xStar) hx'_S')
        have hfrac : ‖T xStar‖ / (1 + ‖T xStar‖) ≤ 101 / 201 := by
          rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 201)]; linarith
        have hdiff_le : c t (T.symm 0) - c t (T.symm (T xStar)) ≤
            (‖T xStar‖ / (1 + ‖T xStar‖)) * (c t (T.symm z) - c t (T.symm (T xStar))) := by
          have h1 : 1 / (1 + ‖T xStar‖) * c t (T.symm (T xStar)) +
              ‖T xStar‖ / (1 + ‖T xStar‖) * c t (T.symm z) - c t (T.symm (T xStar)) =
              ‖T xStar‖ / (1 + ‖T xStar‖) * (c t (T.symm z) - c t (T.symm (T xStar))) := by
            field_simp [hden_pos.ne']; ring
          linarith
        have h2C : c t (T.symm z) - c t (T.symm (T xStar)) ≤ 2 * C := by linarith
        have h1 : (‖T xStar‖ / (1 + ‖T xStar‖)) * (c t (T.symm z) - c t (T.symm (T xStar))) ≤
            (‖T xStar‖ / (1 + ‖T xStar‖)) * (2 * C) :=
          mul_le_mul_of_nonneg_left h2C (by positivity)
        have h2 : (‖T xStar‖ / (1 + ‖T xStar‖)) * (2 * C) ≤ (101 / 201 : ℝ) * (2 * C) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
        linarith
    have := mul_le_mul_of_nonneg_left h0_gap hα_pos.le
    rw [AffineEquiv.symm_apply_apply] at hcv this
    linarith
  rw [← Finset.sum_sub_distrib]
  calc ∑ t : Fin n, (c t (T.symm ((1 - α) • T xStar)) - c t xStar)
      ≤ ∑ _t : Fin n, ((202 / 201 : ℝ) * α * C) := Finset.sum_le_sum fun t _ => hterm t
    _ = (202 / 201 : ℝ) * α * C * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma bgdClaim9_part1 {d : ℕ} (hd : 0 < d) {R C : ℝ} (hR : 0 < R) (hC : 0 < C)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hSR : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hBS : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ T '' S)
    (hST : T '' S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((101 / 100 : ℝ) * (d : ℝ)))
    (hS'_closed : IsClosed (T '' S)) (hS'_conv : Convex ℝ (T '' S)) :
    ∀ (L : ℝ), 0 < L →
      ∃ N0 : ℕ, ∀ (n : ℕ), N0 ≤ n → 0 < n →
      ∀ (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ t, ConvexOn ℝ S (c t)) →
        (∀ t, ∀ x ∈ S, |c t x| ≤ C) →
        (∀ t, ∀ x ∈ S, ∀ y ∈ S, |c t x - c t y| ≤ L * ‖x - y‖) →
        let S' := T '' S
        let c' : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun t u => c t (T.symm u)
        let R' : ℝ := (101 / 100 : ℝ) * (d : ℝ)
        let ν : ℝ := R' / (C * Real.sqrt (n : ℝ))
        let δ : ℝ := ((n : ℝ) ^ (-(1 : ℝ) / 4)) *
          Real.sqrt (R' * (d : ℝ) * C / (3 * (L * R + C)))
        let α : ℝ := δ
        ∀ xStar ∈ S,
          (∫ u, ∑ t : Fin n, c t (T.symm (bgdX S' c' α δ ν u t)) ∂(bgdProdMeasure d n)) -
            ∑ t : Fin n, c t xStar ≤
            6 * ((n : ℝ) ^ ((3 : ℝ) / 4)) * (d : ℝ) * (Real.sqrt (C * L * R) + C) := by
  set S' : Set (EuclideanSpace ℝ (Fin d)) := T '' S
  set R' : ℝ := (101 / 100 : ℝ) * (d : ℝ)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hR'_ge1 : (1 : ℝ) ≤ R' := by dsimp only [R']; linarith
  intro L hL
  obtain ⟨N0, hN0⟩ := prove_claim_7 d hd 1 R' C (L * R) zero_lt_one hR'_ge1 hC (mul_pos hL hR)
  refine ⟨N0, fun n hnN hn c hc_conv hc_bound hc_lip => ?_⟩
  dsimp only
  intro xStar hxStar
  let c' : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun t u => c t (T.symm u)
  have hc'_conv : ∀ t, ConvexOn ℝ S' (c' t) := fun t => by
    refine ⟨hS'_conv, fun u1 hu1 u2 hu2 a b ha hb hab => ?_⟩
    rcases hu1 with ⟨x1, hx1, rfl⟩
    rcases hu2 with ⟨x2, hx2, rfl⟩
    dsimp only [c']
    have haff : T.symm (a • T x1 + b • T x2) = a • x1 + b • x2 := by
      have := AffineMap.apply_lineMap T.symm.toAffineMap (T x1) (T x2) b
      have h1 : a • T x1 + b • T x2 = AffineMap.lineMap (T x1) (T x2) b := by
        rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
      have h2 : a • x1 + b • x2 = AffineMap.lineMap x1 x2 b := by
        rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
      rw [h1, h2]
      simpa using this
    rw [haff, AffineEquiv.symm_apply_apply, AffineEquiv.symm_apply_apply]
    exact (hc_conv t).2 hx1 hx2 ha hb hab
  have hc'_bound : ∀ t, ∀ u ∈ S', |c' t u| ≤ C := fun t u hu => by
    rcases hu with ⟨x, hx, rfl⟩; simpa [c'] using hc_bound t x hx
  have hc'_lip : ∀ t, ∀ u1 ∈ S', ∀ u2 ∈ S', |c' t u1 - c' t u2| ≤ (L * R) * ‖u1 - u2‖ :=
    fun t => prove_claim_8 d R L hR hL.le S hSR T hBS (c t) (hc_lip t)
  have hthm2 := hN0 n hnN hn S' hS'_closed hS'_conv hBS hST c' hc'_conv hc'_bound hc'_lip
    (T xStar) ⟨xStar, hxStar, rfl⟩
  dsimp only [c'] at hthm2
  simp only [AffineEquiv.symm_apply_apply, mul_one, div_one] at hthm2
  have hconst : 2 * ((n : ℝ) ^ ((3 : ℝ) / 4)) * Real.sqrt (3 * R' * (d : ℝ) * C * (L * R + C)) ≤
      6 * ((n : ℝ) ^ ((3 : ℝ) / 4)) * (d : ℝ) * (Real.sqrt (C * L * R) + C) := by
    have hsq : Real.sqrt (3 * R' * (d : ℝ) * C * (L * R + C)) ≤
        3 * (d : ℝ) * (Real.sqrt (C * L * R) + C) := by
      have hrhs_nn : 0 ≤ 3 * (d : ℝ) * (Real.sqrt (C * L * R) + C) := by positivity
      rw [Real.sqrt_le_left hrhs_nn]
      have h1 : (3 * (d : ℝ) * (Real.sqrt (C * L * R) + C)) ^ 2 =
          9 * (d : ℝ) ^ 2 * (C * L * R + 2 * C * Real.sqrt (C * L * R) + C ^ 2) := by
        rw [mul_pow, mul_pow, add_sq, Real.sq_sqrt (by positivity)]; ring
      have h2 : 3 * R' * (d : ℝ) * C * (L * R + C) =
          (303 / 100 : ℝ) * (d : ℝ) ^ 2 * (C * L * R + C ^ 2) := by
        dsimp only [R']; ring
      rw [h1, h2]
      nlinarith [sq_nonneg (d : ℝ), mul_nonneg hC.le (Real.sqrt_nonneg (C * L * R)),
        mul_nonneg (mul_nonneg hC.le hL.le) hR.le, sq_nonneg C]
    have hn34_nn : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 4))]
  exact le_trans hthm2 hconst

private lemma bgdClaim9_part2_eq1 {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {C ν δ α : ℝ}
    (hC : 0 < C) (hα_pos : 0 < α) (hα_eq1 : α = 1) (hδ_pos : 0 < δ) (hδ_le_half : δ ≤ α / 2)
    (hα3 : 3 * ((101 / 100 : ℝ) * (d : ℝ)) * (d : ℝ) / (2 * Real.sqrt (n : ℝ)) = 1)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hBS : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ T '' S)
    (hS'_closed : IsClosed (T '' S)) (hS'_conv : Convex ℝ (T '' S))
    {c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_bound : ∀ t, ∀ x ∈ S, |c t x| ≤ C)
    (hc'_cont : ∀ t, ContinuousOn (fun u => c t (T.symm u)) (T '' S))
    (hc'_bound : ∀ t, ∀ u ∈ T '' S, |c t (T.symm u)| ≤ C)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ S) :
    (∫ u, ∑ t : Fin n, c t (T.symm (bgdX (T '' S) (fun t u => c t (T.symm u)) α δ ν u t))
        ∂(bgdProdMeasure d n)) -
      ∑ t : Fin n, c t xStar ≤ 6 * ((n : ℝ) ^ ((5 : ℝ) / 6)) * (d : ℝ) * C := by
  haveI := bgdSphereMeasure_isProb hd
  haveI := bgdProdMeasure_isProb (n := n) hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let S' := T '' S
  let c' : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun t u => c t (T.symm u)
  have hα_le1 : α ≤ 1 := hα_eq1.le
  have hcx_int : MeasureTheory.Integrable
      (fun u => ∑ t : Fin n, c t (T.symm (bgdX S' c' α δ ν u t))) (bgdProdMeasure d n) := by
    refine bgdIntegrable_finset_sum _ fun t _ => ?_
    have hy_m := bgdY_measurable hS'_closed hS'_conv zero_le_one hBS hc'_cont hα_pos.le hα_le1
      hδ_pos.le (by linarith) ν t.1
    have hx_m : Measurable (fun u => bgdX S' c' α δ ν u t) :=
      hy_m.add ((continuous_id.const_smul δ).measurable.comp
        (continuous_subtype_val.measurable.comp (measurable_pi_apply (t : Fin n))))
    have hx_sub : Measurable (fun u => (⟨bgdX S' c' α δ ν u t,
        bgdX_mem hS'_closed hS'_conv zero_le_one hBS c' hα_pos.le hα_le1 hδ_pos.le
          (by linarith) ν u t⟩ : S')) := hx_m.subtype_mk
    refine MeasureTheory.Integrable.of_bound
      (((continuousOn_iff_continuous_restrict.mp (hc'_cont t)).measurable.comp hx_sub).aestronglyMeasurable)
      C (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]
    exact hc'_bound t _ (bgdX_mem hS'_closed hS'_conv zero_le_one hBS c' hα_pos.le hα_le1
      hδ_pos.le (by linarith) ν u t)
  have hpt : ∀ u, ∑ t : Fin n, c t (T.symm (bgdX S' c' α δ ν u t)) - ∑ t : Fin n, c t xStar ≤
      2 * C * (n : ℝ) := fun u => by
    rw [← Finset.sum_sub_distrib]
    calc ∑ t : Fin n, (c t (T.symm (bgdX S' c' α δ ν u t)) - c t xStar)
        ≤ ∑ _t : Fin n, (2 * C) := Finset.sum_le_sum fun t _ => by
          have h1 := abs_le.mp (hc'_bound t _ (bgdX_mem hS'_closed hS'_conv zero_le_one hBS c'
            hα_pos.le hα_le1 hδ_pos.le (by linarith) ν u t))
          have h2 := abs_le.mp (hc_bound t xStar hxStar)
          dsimp only [c'] at h1; linarith
      _ = 2 * C * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hreg_le : (∫ u, ∑ t : Fin n, c t (T.symm (bgdX S' c' α δ ν u t)) ∂(bgdProdMeasure d n)) -
      ∑ t : Fin n, c t xStar ≤ 2 * C * (n : ℝ) := by
    have h1 := MeasureTheory.integral_mono (hcx_int.sub (MeasureTheory.integrable_const _))
      (MeasureTheory.integrable_const (2 * C * (n : ℝ))) hpt
    dsimp only [Pi.sub_apply] at h1
    rwa [MeasureTheory.integral_sub hcx_int (MeasureTheory.integrable_const _),
      MeasureTheory.integral_const, MeasureTheory.integral_const, MeasureTheory.probReal_univ,
      one_smul, one_smul] at h1
  have hn16 : (n : ℝ) ^ ((1 : ℝ) / 6) ≤ 3 * (d : ℝ) := by
    have hpow6 : ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hsqrtn : Real.sqrt (n : ℝ) = (303 / 200 : ℝ) * (d : ℝ) ^ 2 := by
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      field_simp [hsq_pos.ne'] at hα3
      linarith
    have hn_eq : (n : ℝ) = ((303 / 200 : ℝ) * (d : ℝ) ^ 2) ^ 2 := by
      rw [← hsqrtn, Real.sq_sqrt hn_pos.le]
    have h6 : (n : ℝ) ≤ (3 * (d : ℝ)) ^ 6 := by
      rw [hn_eq]
      have hd2 : (d : ℝ) ^ 4 ≤ (d : ℝ) ^ 6 := by
        have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ (d : ℝ) by positivity) 4]
      have hnum : ((303 / 200 : ℝ) * (d : ℝ) ^ 2) ^ 2 = (91809 / 40000 : ℝ) * (d : ℝ) ^ 4 := by ring
      have hrhs : (3 * (d : ℝ)) ^ 6 = 729 * (d : ℝ) ^ 6 := by ring
      rw [hnum, hrhs]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ (d : ℝ) by positivity) 4]
    by_contra hlt; push_neg at hlt
    have hpow_lt : (3 * (d : ℝ)) ^ 6 < ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith
  have hn_split : (n : ℝ) = (n : ℝ) ^ ((5 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hfinal : 2 * C * (n : ℝ) ≤ 6 * ((n : ℝ) ^ ((5 : ℝ) / 6)) * (d : ℝ) * C := by
    have hn56 : 0 ≤ (n : ℝ) ^ ((5 : ℝ) / 6) := Real.rpow_nonneg hn_pos.le _
    calc 2 * C * (n : ℝ)
        = 2 * C * ((n : ℝ) ^ ((5 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6)) := by rw [← hn_split]
      _ ≤ 2 * C * ((n : ℝ) ^ ((5 : ℝ) / 6) * (3 * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn16 hn56) (by positivity)
      _ = 6 * ((n : ℝ) ^ ((5 : ℝ) / 6)) * (d : ℝ) * C := by ring
  linarith

private lemma bgdClaim9_hball_Smid {d : ℕ} {α δ : ℝ} (hα_pos : 0 < α) (hα_lt1 : α < 1)
    (hδ_le_half : δ ≤ α / 2) {S' : Set (EuclideanSpace ℝ (Fin d))}
    (hS'_conv : Convex ℝ S') (hBS : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ S') :
    ∀ x ∈ bgdScale (1 - α) S', Metric.closedBall x δ ⊆ bgdScale (1 - α / 2) S' := by
  intro x hx z hz
  rcases hx with ⟨s, hs, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hden : 0 < 1 - α / 2 := by linarith
  let w : EuclideanSpace ℝ (Fin d) := (α / 2)⁻¹ • (z - (1 - α) • s)
  have hw_ball : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ α / 2))]
    have hle : ‖z - (1 - α) • s‖ ≤ α / 2 := le_trans hz hδ_le_half
    calc (α / 2)⁻¹ * ‖z - (1 - α) • s‖ ≤ (α / 2)⁻¹ * (α / 2) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by linarith))
      _ = 1 := inv_mul_cancel₀ (by linarith)
  let s' : EuclideanSpace ℝ (Fin d) := ((1 - α) / (1 - α / 2)) • s + ((α / 2) / (1 - α / 2)) • w
  have hs'_mem : s' ∈ S' := by
    dsimp only [s']
    refine hS'_conv hs (hBS hw_ball) (div_nonneg (by linarith) hden.le)
      (div_nonneg (by linarith) hden.le) ?_
    rw [← add_div]; exact div_self hden.ne' |>.symm.trans (by congr 1; ring) |>.symm
  refine ⟨s', hs'_mem, ?_⟩
  dsimp only [s', w]
  rw [smul_add, smul_smul, smul_smul, smul_smul]
  have h1 : (1 - α / 2) * ((1 - α) / (1 - α / 2)) = 1 - α := mul_div_cancel₀ (1 - α) hden.ne'
  have h2 : (1 - α / 2) * ((α / 2) / (1 - α / 2)) * (α / 2)⁻¹ = 1 := by
    rw [mul_div_cancel₀ (α / 2) hden.ne', mul_inv_cancel₀ (by linarith)]
  rw [h1, h2, one_smul]; abel

private lemma bgdClaim9_part2 {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 < C)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (hBS : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ T '' S)
    (hST : T '' S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((101 / 100 : ℝ) * (d : ℝ)))
    (hS'_closed : IsClosed (T '' S)) (hS'_conv : Convex ℝ (T '' S)) :
    ∀ (n : ℕ), 0 < n →
      ((3 * ((101 / 100 : ℝ) * (d : ℝ)) * (d : ℝ) / 2) ^ 2 ≤ (n : ℝ)) →
      ∀ (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ t, ConvexOn ℝ S (c t)) →
        (∀ t, ContinuousOn (c t) S) →
        (∀ t, ∀ x ∈ S, |c t x| ≤ C) →
        let S' := T '' S
        let c' : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun t u => c t (T.symm u)
        let R' : ℝ := (101 / 100 : ℝ) * (d : ℝ)
        let ν : ℝ := R' / (C * Real.sqrt (n : ℝ))
        let δ : ℝ := (R' ^ 2 * (d : ℝ) ^ 2 / (12 * (n : ℝ))) ^ ((1 : ℝ) / 3)
        let α : ℝ := (3 * R' * (d : ℝ) / (2 * Real.sqrt (n : ℝ))) ^ ((1 : ℝ) / 3)
        ∀ xStar ∈ S,
          (∫ u, ∑ t : Fin n, c t (T.symm (bgdX S' c' α δ ν u t)) ∂(bgdProdMeasure d n)) -
            ∑ t : Fin n, c t xStar ≤
            6 * ((n : ℝ) ^ ((5 : ℝ) / 6)) * (d : ℝ) * C := by
    haveI := bgdSphereMeasure_isProb hd
    set S' : Set (EuclideanSpace ℝ (Fin d)) := T '' S
    set R' : ℝ := (101 / 100 : ℝ) * (d : ℝ)
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hR'_ge1 : (1 : ℝ) ≤ R' := by dsimp only [R']; linarith
    have hR'_pos : 0 < R' := by linarith
    have h0S' : (0 : EuclideanSpace ℝ (Fin d)) ∈ S' := hBS (Metric.mem_closedBall_self zero_le_one)
    intro n hn hn_lb c hc_conv hc_cont hc_bound
    dsimp only
    intro xStar hxStar
    haveI := bgdProdMeasure_isProb (n := n) hd
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let c' : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun t u => c t (T.symm u)
    have hc'_conv : ∀ t, ConvexOn ℝ S' (c' t) := fun t => by
      refine ⟨hS'_conv, fun u1 hu1 u2 hu2 a b ha hb hab => ?_⟩
      rcases hu1 with ⟨x1, hx1, rfl⟩
      rcases hu2 with ⟨x2, hx2, rfl⟩
      dsimp only [c']
      have haff : T.symm (a • T x1 + b • T x2) = a • x1 + b • x2 := by
        have := AffineMap.apply_lineMap T.symm.toAffineMap (T x1) (T x2) b
        have h1 : a • T x1 + b • T x2 = AffineMap.lineMap (T x1) (T x2) b := by
          rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
        have h2 : a • x1 + b • x2 = AffineMap.lineMap x1 x2 b := by
          rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
        rw [h1, h2]; simpa using this
      rw [haff, AffineEquiv.symm_apply_apply, AffineEquiv.symm_apply_apply]
      exact (hc_conv t).2 hx1 hx2 ha hb hab
    have hc'_cont : ∀ t, ContinuousOn (c' t) S' := fun t => by
      refine (hc_cont t).comp T.symm.continuous_of_finiteDimensional.continuousOn ?_
      rintro _ ⟨x, hx, rfl⟩; simpa using hx
    have hc'_bound : ∀ t, ∀ u ∈ S', |c' t u| ≤ C := fun t u hu => by
      rcases hu with ⟨x, hx, rfl⟩; simpa [c'] using hc_bound t x hx
    set ν : ℝ := R' / (C * Real.sqrt (n : ℝ))
    set δ : ℝ := (R' ^ 2 * (d : ℝ) ^ 2 / (12 * (n : ℝ))) ^ ((1 : ℝ) / 3)
    set α : ℝ := (3 * R' * (d : ℝ) / (2 * Real.sqrt (n : ℝ))) ^ ((1 : ℝ) / 3)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hα_pos : 0 < α := by dsimp only [α]; positivity
    have hα_le1 : α ≤ 1 := by
      dsimp only [α]
      have hle : 3 * R' * (d : ℝ) / (2 * Real.sqrt (n : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hsq : (3 * R' * (d : ℝ) / 2) ^ 2 ≤ (n : ℝ) := hn_lb
        have := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by positivity)] at this
        linarith
      calc (3 * R' * (d : ℝ) / (2 * Real.sqrt (n : ℝ))) ^ ((1 : ℝ) / 3)
          ≤ (1 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = 1 := Real.one_rpow _
    have hδ_eq : δ = α ^ 2 / 3 := by
      have hcube : δ ^ 3 = (α ^ 2 / 3) ^ 3 := by
        dsimp only [δ, α]
        have h1 : ((R' ^ 2 * (d : ℝ) ^ 2 / (12 * (n : ℝ))) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
            R' ^ 2 * (d : ℝ) ^ 2 / (12 * (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have h2 : ((3 * R' * (d : ℝ) / (2 * Real.sqrt (n : ℝ))) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
            3 * R' * (d : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        rw [h1, div_pow, show (α ^ 2) ^ 3 = (α ^ 3) ^ 2 by ring]
        dsimp only [α]
        rw [h2]
        simp_rw [div_pow, mul_pow]
        rw [hsq]
        field_simp [hn_pos.ne']; ring
      have hfac : (δ - α ^ 2 / 3) * (δ ^ 2 + δ * (α ^ 2 / 3) + (α ^ 2 / 3) ^ 2) = 0 := by
        have : (δ - α ^ 2 / 3) * (δ ^ 2 + δ * (α ^ 2 / 3) + (α ^ 2 / 3) ^ 2) = δ ^ 3 - (α ^ 2 / 3) ^ 3 := by ring
        linarith
      have hpos : 0 < δ ^ 2 + δ * (α ^ 2 / 3) + (α ^ 2 / 3) ^ 2 := by positivity
      nlinarith
    have hδ_le_half : δ ≤ α / 2 := by
      rw [hδ_eq]; nlinarith [hα_pos, hα_le1]
    by_cases hα_eq1 : α = 1
    · -- At α = 1, regret ≤ 2 C n ≤ 6 n^(5/6) d C
      have hα3 : 3 * R' * (d : ℝ) / (2 * Real.sqrt (n : ℝ)) = 1 := by
        have h1 : α ^ (3 : ℕ) = 3 * R' * (d : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
          dsimp only [α]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rw [hα_eq1, one_pow] at h1; exact h1.symm
      exact bgdClaim9_part2_eq1 hd hn hC hα_pos hα_eq1 hδ_pos hδ_le_half hα3 T hBS
        hS'_closed hS'_conv hc_bound hc'_cont hc'_bound hxStar
    · -- Main case: 0 < α < 1
      have hα_lt1 : α < 1 := lt_of_le_of_ne hα_le1 hα_eq1
      set Smid : Set (EuclideanSpace ℝ (Fin d)) := bgdScale (1 - α / 2) S'
      have h0Smid : (0 : EuclideanSpace ℝ (Fin d)) ∈ Smid := ⟨0, h0S', smul_zero _⟩
      have hSmid_conv : Convex ℝ Smid := bgdScale_convex hS'_conv (1 - α / 2)
      have hSmid_sub : Smid ⊆ S' := by
        rintro _ ⟨s, hs, rfl⟩
        dsimp only
        have hcomb : (1 - α / 2) • s = (1 - α / 2) • s + (α / 2) • (0 : EuclideanSpace ℝ (Fin d)) := by
          rw [smul_zero, add_zero]
        rw [hcomb]
        exact hS'_conv hs h0S' (by linarith) (by linarith) (by ring)
      have hball_Smid : ∀ x ∈ bgdScale (1 - α) S', Metric.closedBall x δ ⊆ Smid :=
        bgdClaim9_hball_Smid hα_pos hα_lt1 hδ_le_half hS'_conv hBS
      set Lmid : ℝ := 2 * C / (α / 2)
      have hLmid_nn : 0 ≤ Lmid := by dsimp only [Lmid]; positivity
      have hc'_lip_mid : ∀ t, ∀ u1 ∈ Smid, ∀ u2 ∈ Smid, |c' t u1 - c' t u2| ≤ Lmid * ‖u1 - u2‖ :=
        fun t u1 hu1 u2 hu2 => by
          have := prove_claim_5 d (α / 2) 1 C (by linarith) (by linarith) zero_lt_one hC.le
            S' hS'_conv hBS (c' t) (hc'_conv t) (hc'_bound t) u1 hu1 u2 (hSmid_sub hu2)
          simpa [Lmid, mul_one] using this
      let cExt : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun t => bgdConvexLipExt Smid Lmid (c' t)
      have hmaster := bgdMasterBound_core hd hn zero_lt_one hR'_pos hC
        (by positivity : 0 ≤ 2 * C / α) hα_pos hα_lt1 hδ_pos (by linarith)
        hS'_closed hS'_conv hBS hST hc'_cont hc'_bound
        (fun t u1 hu1 u2 hu2 => by
          simpa [mul_one] using prove_claim_5 d α 1 C hα_pos hα_lt1.le zero_lt_one hC.le
            S' hS'_conv hBS (c' t) (hc'_conv t) (hc'_bound t) u1 hu1 u2 hu2)
        (fun t => bgdConvexLipExt_continuous ⟨0, h0Smid⟩ hLmid_nn (hc'_lip_mid t))
        (fun t => bgdConvexLipExt_convex ⟨0, h0Smid⟩ hSmid_conv hLmid_nn
          ((hc'_conv t).subset hSmid_sub hSmid_conv) (hc'_lip_mid t))
        (fun t u1 hu1 z hz => bgdConvexLipExt_eq_on hLmid_nn (hc'_lip_mid t) (hball_Smid u1 hu1 hz))
        (T xStar) ⟨xStar, hxStar, rfl⟩
      dsimp only [c'] at hmaster
      simp only [AffineEquiv.symm_apply_apply] at hmaster
      -- Simplify the first two terms: R' d C √n / δ = 2 α C n, 2 δ (2 C / α) n = (4/3) α C n
      have hα3 : α ^ 3 = 3 * R' * (d : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
        dsimp only [α]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hterm1 : R' * (d : ℝ) * C * Real.sqrt (n : ℝ) / δ = 2 * α * C * (n : ℝ) := by
        rw [hδ_eq]
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hRd : R' * (d : ℝ) = (2 / 3 : ℝ) * α ^ 3 * Real.sqrt (n : ℝ) := by
          have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          have hmul := congrArg (fun z => z * (2 * Real.sqrt (n : ℝ))) hα3
          rw [div_mul_cancel₀ _ (by positivity)] at hmul
          linarith
        calc R' * (d : ℝ) * C * Real.sqrt (n : ℝ) / (α ^ 2 / 3)
            = ((2 / 3 : ℝ) * α ^ 3 * Real.sqrt (n : ℝ)) * C * Real.sqrt (n : ℝ) / (α ^ 2 / 3) := by rw [hRd]
          _ = 2 * α * C * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by field_simp [hα_pos.ne']
          _ = 2 * α * C * (n : ℝ) := by rw [hsq]
      have hterm2 : 2 * δ * (2 * C / α) * (n : ℝ) = (4 / 3 : ℝ) * α * C * (n : ℝ) := by
        rw [hδ_eq]; field_simp [hα_pos.ne']; ring
      have hαn : α * (n : ℝ) = ((303 / 200 : ℝ) * (d : ℝ) ^ 2) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((5 : ℝ) / 6) := by
        have h1 : α = ((303 / 200 : ℝ) * (d : ℝ) ^ 2) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ (-(1 : ℝ) / 6) := by
          dsimp only [α, R']
          have hrew : 3 * (101 / 100 * (d : ℝ)) * (d : ℝ) / (2 * Real.sqrt (n : ℝ)) =
              ((303 / 200 : ℝ) * (d : ℝ) ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
              Real.rpow_neg hn_pos.le]; ring
          rw [hrew, Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
            ← Real.rpow_mul hn_pos.le]
          norm_num
        rw [h1, mul_assoc]
        congr 1
        conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      by_cases hd1 : d = 1
      · -- d = 1: sharper Observation 1 using [-1, 1] ⊆ S' ⊆ [-1.01, 1.01]
        have hobs1_sharp : ∑ t : Fin n, c t (T.symm ((1 - α) • T xStar)) - ∑ t : Fin n, c t xStar ≤
            (202 / 201 : ℝ) * α * C * (n : ℝ) :=
          bgdClaim9_obs1_d1 hd1 hC hα_pos hα_lt1 T hBS hST hc'_conv hc'_bound hxStar
        have htot : (872 / 201 : ℝ) * (α * (n : ℝ)) * C ≤ 6 * ((n : ℝ) ^ ((5 : ℝ) / 6)) * (d : ℝ) * C := by
          rw [hαn, hd1]; simp only [Nat.cast_one, one_pow, mul_one]
          have hnum : (872 / 201 : ℝ) * ((303 / 200 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 6 := by
            have h3 : ((872 / 201 : ℝ) * ((303 / 200 : ℝ) ^ ((1 : ℝ) / 3))) ^ (3 : ℕ) ≤ 6 ^ (3 : ℕ) := by
              have hpow3 : ((303 / 200 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 303 / 200 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              rw [mul_pow, hpow3]; norm_num
            by_contra hlt; push_neg at hlt
            have := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : 3 ≠ 0)
            linarith
          have hn56 : 0 ≤ (n : ℝ) ^ ((5 : ℝ) / 6) := Real.rpow_nonneg hn_pos.le _
          have h1 := mul_le_mul_of_nonneg_right hnum (mul_nonneg hn56 hC.le)
          linarith
        linarith [hmaster, hterm1, hterm2, hobs1_sharp, htot]
      · -- d ≥ 2: standard Observation 1 gives (16/3) α C n ≤ 6 n^(5/6) d C
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
        have hobs1 : ∑ t : Fin n, c t (T.symm ((1 - α) • T xStar)) - ∑ t : Fin n, c t xStar ≤
            2 * α * C * (n : ℝ) := by
          have hterm : ∀ t : Fin n, c' t ((1 - α) • T xStar) - c' t (T xStar) ≤ 2 * α * C := fun t => by
            have hx'_S' : T xStar ∈ S' := ⟨xStar, hxStar, rfl⟩
            have hcv := (hc'_conv t).2 h0S' hx'_S' hα_pos.le (by linarith : 0 ≤ 1 - α) (by ring)
            simp only [smul_eq_mul, smul_zero, zero_add] at hcv
            have h0 := abs_le.mp (hc'_bound t 0 h0S')
            have hx := abs_le.mp (hc'_bound t (T xStar) hx'_S')
            nlinarith
          rw [← Finset.sum_sub_distrib]
          calc ∑ t : Fin n, (c t (T.symm ((1 - α) • T xStar)) - c t xStar)
              ≤ ∑ _t : Fin n, (2 * α * C) := Finset.sum_le_sum fun t _ => by
                have ht := hterm t
                dsimp only [c'] at ht
                rwa [AffineEquiv.symm_apply_apply] at ht
            _ = 2 * α * C * (n : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have htot : (16 / 3 : ℝ) * (α * (n : ℝ)) * C ≤ 6 * ((n : ℝ) ^ ((5 : ℝ) / 6)) * (d : ℝ) * C := by
          rw [hαn]
          have hnum : (16 / 3 : ℝ) * (((303 / 200 : ℝ) * (d : ℝ) ^ 2) ^ ((1 : ℝ) / 3)) ≤ 6 * (d : ℝ) := by
            have h3 : ((16 / 3 : ℝ) * (((303 / 200 : ℝ) * (d : ℝ) ^ 2) ^ ((1 : ℝ) / 3))) ^ (3 : ℕ) ≤
                (6 * (d : ℝ)) ^ (3 : ℕ) := by
              have hpow3 : (((303 / 200 : ℝ) * (d : ℝ) ^ 2) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
                  (303 / 200 : ℝ) * (d : ℝ) ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
              rw [mul_pow, hpow3]
              have h1 : (16 / 3 : ℝ) ^ 3 * (303 / 200 * (d : ℝ) ^ 2) = (51712 / 225 : ℝ) * (d : ℝ) ^ 2 := by ring
              have h2 : (6 * (d : ℝ)) ^ 3 = 216 * (d : ℝ) ^ 3 := by ring
              rw [h1, h2]
              nlinarith [sq_nonneg (d : ℝ)]
            by_contra hlt; push_neg at hlt
            have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
            linarith
          have hn56 : 0 ≤ (n : ℝ) ^ ((5 : ℝ) / 6) := Real.rpow_nonneg hn_pos.le _
          have hmul := mul_le_mul_of_nonneg_right hnum (mul_nonneg hn56 hC.le)
          linarith
        linarith [hmaster, hterm1, hterm2, hobs1, htot]

theorem prove_claim_9 : claim_9 := by
  intro d hd R C hR hC S hS_closed hS_conv hSR T hBS hST
  have hS'_closed : IsClosed (T '' S) := by
    have hhomeo : IsClosed (T.symm ⁻¹' S) := hS_closed.preimage T.symm.continuous_of_finiteDimensional
    have heq : T '' S = T.symm ⁻¹' S := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨T.symm y, hy, T.apply_symm_apply y⟩
    rw [heq]; exact hhomeo
  have hS'_conv : Convex ℝ (T '' S) := hS_conv.affine_image T.toAffineMap
  exact ⟨bgdClaim9_part1 hd hR hC hS_closed hS_conv hSR T hBS hST hS'_closed hS'_conv,
    bgdClaim9_part2 hd hC T hBS hST hS'_closed hS'_conv⟩


-- ============================================================================
-- Section E: Refutation of claim_6 (Theorem 1 — dropped factor 12^(1/3))
-- ============================================================================

-- Helper: a function depending only on coordinates < k is independent of coordinate t ≥ k
private lemma bgdProd_integral_mul_indep {d m : ℕ} (hd : 0 < d) (t : Fin (m + 1))
    {H X : (Fin (m + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ}
    (hHX_int : MeasureTheory.Integrable (fun u => H u * X u) (bgdProdMeasure d (m + 1)))
    (hH_indep : ∀ (u1 u2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (urest : Fin m → _),
      H (t.insertNth u1 urest) = H (t.insertNth u2 urest))
    (hX_zero : ∀ urest, ∫ ut, X (t.insertNth ut urest) ∂(bgdSphereMeasure d) = 0) :
    ∫ u, H u * X u ∂(bgdProdMeasure d (m + 1)) = 0 := by
  rw [bgdProd_integral_coord hd t hHX_int]
  have hinner : ∀ urest, ∫ ut, H (t.insertNth ut urest) * X (t.insertNth ut urest) ∂(bgdSphereMeasure d) = 0 := by
    intro urest
    have hsp_ne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp [Metric.mem_sphere]⟩⟩
    set u0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := Classical.arbitrary _
    have hcongr : ∀ ut, H (t.insertNth ut urest) * X (t.insertNth ut urest) =
        H (t.insertNth u0 urest) * X (t.insertNth ut urest) := fun ut => by
      rw [hH_indep ut u0 urest]
    simp_rw [hcongr]
    rw [MeasureTheory.integral_const_mul, hX_zero urest, mul_zero]
  simp_rw [hinner]
  exact MeasureTheory.integral_zero _ _

private def bgdCyl (d : ℕ) (i0 : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (-1 : ℝ) ≤ x i0 ∧ x i0 ≤ 100 ∧ ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2 ≤ 1}

private lemma bgdCyl_scale_iff {d : ℕ} (i0 : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ bgdScale (9 / 10 : ℝ) (bgdCyl d i0) ↔
      -(9 / 10 : ℝ) ≤ z i0 ∧ z i0 ≤ 90 ∧
      ∑ i ∈ Finset.univ.erase i0, (z i) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    simp only [bgdCyl, Set.mem_setOf_eq] at hs
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine ⟨by linarith, by linarith, ?_⟩
    have : ∑ i ∈ Finset.univ.erase i0, (9 / 10 * s i) ^ 2 =
        (9 / 10 : ℝ) ^ 2 * ∑ i ∈ Finset.univ.erase i0, (s i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]; nlinarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(10 / 9 : ℝ) • z, ?_, by dsimp only; rw [smul_smul]; norm_num⟩
    simp only [bgdCyl, Set.mem_setOf_eq, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by linarith, by linarith, ?_⟩
    have : ∑ i ∈ Finset.univ.erase i0, (10 / 9 * z i) ^ 2 =
        (10 / 9 : ℝ) ^ 2 * ∑ i ∈ Finset.univ.erase i0, (z i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]; nlinarith

private lemma bgdCyl_proj_i0 {d : ℕ} (i0 : Fin d)
    (hS_ne : (bgdScale (9 / 10 : ℝ) (bgdCyl d i0)).Nonempty)
    (hS_closed : IsClosed (bgdScale (9 / 10 : ℝ) (bgdCyl d i0)))
    (hS_conv : Convex ℝ (bgdScale (9 / 10 : ℝ) (bgdCyl d i0)))
    (x : EuclideanSpace ℝ (Fin d)) :
    (bgdProj (bgdScale (9 / 10 : ℝ) (bgdCyl d i0)) x) i0 =
      max (-(9 / 10 : ℝ)) (min (90 : ℝ) (x i0)) := by
  have hnorm_split : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖v‖ ^ 2 = (v i0) ^ 2 + ∑ i ∈ Finset.univ.erase i0, (v i) ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq]
    have hsq : ∀ i : Fin d, ‖v i‖ ^ 2 = (v i) ^ 2 := fun i => by rw [Real.norm_eq_abs, sq_abs]
    simp_rw [hsq]
    exact (Finset.add_sum_erase Finset.univ (fun i => (v i) ^ 2) (Finset.mem_univ i0)).symm
  set p := bgdProj (bgdScale (9 / 10 : ℝ) (bgdCyl d i0)) x
  set a := max (-(9 / 10 : ℝ)) (min (90 : ℝ) (x i0))
  have hp_mem := (bgdCyl_scale_iff i0 p).mp (bgdProj_mem hS_ne hS_closed hS_conv x)
  let p' : EuclideanSpace ℝ (Fin d) :=
    WithLp.equiv 2 (Fin d → ℝ) |>.symm (fun i => if i = i0 then a else p i)
  have hp'_i0 : p' i0 = a := by simp [p']
  have hp'_ne : ∀ i ≠ i0, p' i = p i := fun i hi => by simp [p', hi]
  have hp'_mem : p' ∈ bgdScale (9 / 10 : ℝ) (bgdCyl d i0) := by
    rw [bgdCyl_scale_iff]
    refine ⟨by rw [hp'_i0]; exact le_max_left _ _,
      by rw [hp'_i0]; exact max_le (by norm_num) (min_le_left _ _), ?_⟩
    have hsum : ∑ i ∈ Finset.univ.erase i0, (p' i) ^ 2 = ∑ i ∈ Finset.univ.erase i0, (p i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [hp'_ne i (Finset.ne_of_mem_erase hi)]
    rw [hsum]; exact hp_mem.2.2
  have hmin : ‖x - p‖ ≤ ‖x - p'‖ := bgdProj_min hS_ne hS_closed hS_conv x hp'_mem
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x - p'‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmin 2
  rw [hnorm_split (x - p), hnorm_split (x - p')] at hsq
  have hrest_eq : ∑ i ∈ Finset.univ.erase i0, ((x - p) i) ^ 2 =
      ∑ i ∈ Finset.univ.erase i0, ((x - p') i) ^ 2 :=
    Finset.sum_congr rfl fun i hi => by
      simp only [PiLp.sub_apply, hp'_ne i (Finset.ne_of_mem_erase hi)]
  rw [hrest_eq] at hsq
  simp only [PiLp.sub_apply, hp'_i0] at hsq
  have hopt : (x i0 - p i0) ^ 2 ≥ (x i0 - a) ^ 2 + (p i0 - a) ^ 2 := by
    have hprod : (x i0 - a) * (p i0 - a) ≤ 0 := by
      dsimp only [a]
      by_cases h1 : x i0 ≤ -(9 / 10 : ℝ)
      · have : max (-(9 / 10 : ℝ)) (min (90 : ℝ) (x i0)) = -(9 / 10 : ℝ) := by
          rw [min_eq_right (by linarith), max_eq_left h1]
        rw [this]; nlinarith [hp_mem.1]
      · by_cases h2 : 90 ≤ x i0
        · have : max (-(9 / 10 : ℝ)) (min (90 : ℝ) (x i0)) = 90 := by
            rw [min_eq_left h2, max_eq_right (by norm_num)]
          rw [this]; nlinarith [hp_mem.2.1]
        · have : max (-(9 / 10 : ℝ)) (min (90 : ℝ) (x i0)) = x i0 := by
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [this]; simp
    nlinarith
  have hpa0 : (p i0 - a) ^ 2 ≤ 0 := by linarith
  nlinarith [sq_nonneg (p i0 - a)]

private lemma bgdIntegrable_add {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {f g : Ω → ℝ} (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ) :
    MeasureTheory.Integrable (fun ω => f ω + g ω) μ := hf.add hg

private lemma bgdIntegrable_sub {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {f g : Ω → ℝ} (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ) :
    MeasureTheory.Integrable (fun ω => f ω - g ω) μ := hf.sub hg

private lemma bgdIntegrable_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {f : Ω → ℝ} (hf : MeasureTheory.Integrable f μ) (c : ℝ) :
    MeasureTheory.Integrable (fun ω => c * f ω) μ := hf.const_mul c

private lemma bgdIntegrable_div_const {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {f : Ω → ℝ} (hf : MeasureTheory.Integrable f μ) (c : ℝ) :
    MeasureTheory.Integrable (fun ω => f ω / c) μ := hf.div_const c

private lemma bgdMartingale_kolmogorov {d m : ℕ} (hd : 0 < d)
    (X : Fin (m + 1) → (Fin (m + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ)
    {B v lam : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v) (hlam : 0 < lam)
    (hX_meas : ∀ t : Fin (m + 1), Measurable (X t))
    (hX_bound : ∀ t u, |X t u| ≤ B)
    (hX_cond_zero : ∀ (t : Fin (m + 1)) (urest : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      ∫ ut, X t (t.insertNth ut urest) ∂(bgdSphereMeasure d) = 0)
    (hX_sq_int : ∀ t : Fin (m + 1), ∫ u, (X t u) ^ 2 ∂(bgdProdMeasure d (m + 1)) ≤ v)
    (hX_indep : ∀ (s t : Fin (m + 1)), s.1 < t.1 →
      ∀ (u1 u2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (urest : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      X s (t.insertNth u1 urest) = X s (t.insertNth u2 urest)) :
    let M : (Fin (m + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℕ → ℝ :=
      fun u k => ∑ s ∈ Finset.range k, if h : s < m + 1 then X ⟨s, h⟩ u else 0
    let Ebad : Set (Fin (m + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ⋃ k ∈ Finset.range (m + 2), {u | (∀ j < k, -lam ≤ M u j) ∧ M u k < -lam}
    MeasurableSet Ebad ∧
    (∀ u, u ∉ Ebad → ∀ k ≤ m + 1, -lam ≤ M u k) ∧
    (bgdProdMeasure d (m + 1)).real Ebad ≤ ((m + 1 : ℝ) * v) / lam ^ 2 ∧
    (∀ k ≤ m + 1, ∫ u, |M u k| ∂(bgdProdMeasure d (m + 1)) ≤ Real.sqrt ((m + 1 : ℝ) * v)) := by
  haveI := bgdSphereMeasure_isProb hd
  haveI := bgdProdMeasure_isProb (n := m + 1) hd
  let M : (Fin (m + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℕ → ℝ :=
    fun u k => ∑ s ∈ Finset.range k, if h : s < m + 1 then X ⟨s, h⟩ u else 0
  let A : ℕ → Set (Fin (m + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    fun k => {u | (∀ j < k, -lam ≤ M u j) ∧ M u k < -lam}
  let Ebad : Set (Fin (m + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⋃ k ∈ Finset.range (m + 2), A k
  have hM_meas : ∀ k, Measurable (fun u => M u k) := fun k => by
    refine Finset.measurable_sum _ fun s _ => ?_
    by_cases h : s < m + 1
    · simp only [dif_pos h]; exact hX_meas ⟨s, h⟩
    · simp only [dif_neg h]; exact measurable_const
  have hM_bound : ∀ k u, |M u k| ≤ (k : ℝ) * B := fun k u => by
    dsimp only [M]
    calc |∑ s ∈ Finset.range k, if h : s < m + 1 then X ⟨s, h⟩ u else 0|
        ≤ ∑ s ∈ Finset.range k, |if h : s < m + 1 then X ⟨s, h⟩ u else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ Finset.range k, B := Finset.sum_le_sum fun s _ => by
          by_cases h : s < m + 1
          · simp only [dif_pos h]; exact hX_bound ⟨s, h⟩ u
          · simp only [dif_neg h, abs_zero]; exact hB
      _ = (k : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hM_indep : ∀ (k : ℕ) (t : Fin (m + 1)), k ≤ t.1 →
      ∀ (u1 u2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (urest : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      M (t.insertNth u1 urest) k = M (t.insertNth u2 urest) k := by
    intro k t hkt u1 u2 urest
    dsimp only [M]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hst : s < t.1 := lt_of_lt_of_le (Finset.mem_range.mp hs) hkt
    have hsn : s < m + 1 := lt_trans hst t.2
    rw [dif_pos hsn, dif_pos hsn]
    exact hX_indep ⟨s, hsn⟩ t hst u1 u2 urest
  have hM_sq_int : ∀ k : ℕ, MeasureTheory.Integrable (fun u => (M u k) ^ 2) (bgdProdMeasure d (m + 1)) :=
    fun k => MeasureTheory.Integrable.of_bound ((hM_meas k).pow_const 2).aestronglyMeasurable
      (((k : ℝ) * B) ^ 2) (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM_bound k u) 2)
  have hM_var : ∀ k : ℕ, k ≤ m + 1 →
      ∫ u, (M u k) ^ 2 ∂(bgdProdMeasure d (m + 1)) ≤ (k : ℝ) * v := by
    intro k hk
    induction k with
    | zero => simp [M]
    | succ k ih =>
      have hk_lt : k < m + 1 := hk
      let tk : Fin (m + 1) := ⟨k, hk_lt⟩
      have hM_succ : ∀ u, M u (k + 1) = M u k + X tk u := fun u => by
        dsimp only [M]; rw [Finset.sum_range_succ, dif_pos hk_lt]
      have hsq_exp : ∀ u, (M u (k + 1)) ^ 2 = (M u k) ^ 2 + 2 * (M u k * X tk u) + (X tk u) ^ 2 :=
        fun u => by rw [hM_succ]; ring
      have hcross_int : MeasureTheory.Integrable (fun u => M u k * X tk u) (bgdProdMeasure d (m + 1)) :=
        MeasureTheory.Integrable.of_bound ((hM_meas k).mul (hX_meas tk)).aestronglyMeasurable
          ((k : ℝ) * B * B) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hM_bound k u) (hX_bound tk u) (abs_nonneg _) (by positivity))
      have hcross_zero : ∫ u, M u k * X tk u ∂(bgdProdMeasure d (m + 1)) = 0 :=
        bgdProd_integral_mul_indep hd tk hcross_int (hM_indep k tk le_rfl) (hX_cond_zero tk)
      have hXsq_int : MeasureTheory.Integrable (fun u => (X tk u) ^ 2) (bgdProdMeasure d (m + 1)) :=
        MeasureTheory.Integrable.of_bound ((hX_meas tk).pow_const 2).aestronglyMeasurable
          (B ^ 2) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hX_bound tk u) 2)
      have hadd : ∫ u, (M u (k + 1)) ^ 2 ∂(bgdProdMeasure d (m + 1)) =
          (∫ u, (M u k) ^ 2 ∂(bgdProdMeasure d (m + 1))) +
          ∫ u, (X tk u) ^ 2 ∂(bgdProdMeasure d (m + 1)) := by
        simp_rw [hsq_exp]
        rw [MeasureTheory.integral_add
              (bgdIntegrable_add (hM_sq_int k) (bgdIntegrable_const_mul hcross_int 2)) hXsq_int,
          MeasureTheory.integral_add (hM_sq_int k) (bgdIntegrable_const_mul hcross_int 2),
          MeasureTheory.integral_const_mul, hcross_zero, mul_zero, add_zero]
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hX_sq_int tk
      push_cast
      linarith
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k => by
    have h1 : MeasurableSet {u | ∀ j ∈ Finset.range k, -lam ≤ M u j} := by
      rw [show {u | ∀ j ∈ Finset.range k, -lam ≤ M u j} =
          ⋂ j ∈ Finset.range k, {u | -lam ≤ M u j} by ext u; simp]
      exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le measurable_const (hM_meas j)
    have h2 : MeasurableSet {u | M u k < -lam} := measurableSet_lt (hM_meas k) measurable_const
    have heq : A k = {u | ∀ j ∈ Finset.range k, -lam ≤ M u j} ∩ {u | M u k < -lam} := by
      ext u; simp only [A, Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_range]
    rw [heq]; exact h1.inter h2
  have hEbad_meas : MeasurableSet Ebad := Finset.measurableSet_biUnion _ fun k _ => hA_meas k
  have hA_disj : Set.PairwiseDisjoint (Finset.range (m + 2) : Set ℕ) A := by
    intro j _ k _ hjk
    rw [Function.onFun, Set.disjoint_left]
    intro u huj huk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · linarith [huk.1 j hlt, huj.2]
    · linarith [huj.1 k hgt, huk.2]
  have hA_indep : ∀ (k : ℕ) (t : Fin (m + 1)), k ≤ t.1 →
      ∀ (u1 u2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (urest : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      (t.insertNth u1 urest ∈ A k ↔ t.insertNth u2 urest ∈ A k) := by
    intro k t hkt u1 u2 urest
    simp only [A, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [← hM_indep j t (le_trans hj.le hkt) u1 u2 urest]; exact h1 j hj
      · rw [← hM_indep k t hkt u1 u2 urest]; exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [hM_indep j t (le_trans hj.le hkt) u1 u2 urest]; exact h1 j hj
      · rw [hM_indep k t hkt u1 u2 urest]; exact h2
  have hA_bound : ∀ k ∈ Finset.range (m + 2),
      lam ^ 2 * (bgdProdMeasure d (m + 1)).real (A k) ≤
        ∫ u in A k, (M u (m + 1)) ^ 2 ∂(bgdProdMeasure d (m + 1)) := by
    intro k hk
    have hk_le : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdiff_eq : ∀ u, M u (m + 1) - M u k =
        ∑ s ∈ Finset.Ico k (m + 1), if h : s < m + 1 then X ⟨s, h⟩ u else 0 := fun u => by
      dsimp only [M]
      have := Finset.sum_range_add_sum_Ico (fun s => if h : s < m + 1 then X ⟨s, h⟩ u else 0) hk_le
      linarith
    have hcross0 : ∫ u in A k, M u k * (M u (m + 1) - M u k) ∂(bgdProdMeasure d (m + 1)) = 0 := by
      rw [← MeasureTheory.integral_indicator (hA_meas k)]
      have hrew : ∀ u, Set.indicator (A k) (fun u => M u k * (M u (m + 1) - M u k)) u =
          ∑ s ∈ Finset.Ico k (m + 1),
            (Set.indicator (A k) (fun u => M u k) u) * (if h : s < m + 1 then X ⟨s, h⟩ u else 0) := by
        intro u
        by_cases hu : u ∈ A k
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, hdiff_eq, Finset.mul_sum]
        · simp [Set.indicator_of_notMem hu]
      simp_rw [hrew]
      rw [bgdIntegral_finset_sum]
      · refine Finset.sum_eq_zero fun s hs => ?_
        have hks : k ≤ s := (Finset.mem_Ico.mp hs).1
        have hsn : s < m + 1 := (Finset.mem_Ico.mp hs).2
        simp only [dif_pos hsn]
        refine bgdProd_integral_mul_indep hd ⟨s, hsn⟩ ?_ ?_ (hX_cond_zero ⟨s, hsn⟩)
        · refine MeasureTheory.Integrable.of_bound
            (((hM_meas k).indicator (hA_meas k)).mul (hX_meas ⟨s, hsn⟩)).aestronglyMeasurable
            ((k : ℝ) * B * B) (Filter.Eventually.of_forall fun u => by
              rw [Real.norm_eq_abs, abs_mul]
              have hind_le : |Set.indicator (A k) (fun u => M u k) u| ≤ (k : ℝ) * B := by
                by_cases hu : u ∈ A k
                · rw [Set.indicator_of_mem hu]; exact hM_bound k u
                · rw [Set.indicator_of_notMem hu, abs_zero]; positivity
              exact mul_le_mul hind_le (hX_bound ⟨s, hsn⟩ u) (abs_nonneg _) (by positivity))
        · intro u1 u2 urest
          have hiff := hA_indep k ⟨s, hsn⟩ hks u1 u2 urest
          by_cases hu : Fin.insertNth (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ⟨s, hsn⟩ u1 urest ∈ A k
          · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hiff.mp hu), hM_indep k ⟨s, hsn⟩ hks u1 u2 urest]
          · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hiff.mpr hu)]
      · intro s hs
        have hsn : s < m + 1 := (Finset.mem_Ico.mp hs).2
        simp only [dif_pos hsn]
        refine MeasureTheory.Integrable.of_bound
          (((hM_meas k).indicator (hA_meas k)).mul (hX_meas ⟨s, hsn⟩)).aestronglyMeasurable
          ((k : ℝ) * B * B) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul]
            have hind_le : |Set.indicator (A k) (fun u => M u k) u| ≤ (k : ℝ) * B := by
              by_cases hu : u ∈ A k
              · rw [Set.indicator_of_mem hu]; exact hM_bound k u
              · rw [Set.indicator_of_notMem hu, abs_zero]; positivity
            exact mul_le_mul hind_le (hX_bound ⟨s, hsn⟩ u) (abs_nonneg _) (by positivity))
    have hsplit_int : ∫ u in A k, (M u (m + 1)) ^ 2 ∂(bgdProdMeasure d (m + 1)) =
        (∫ u in A k, (M u k) ^ 2 ∂(bgdProdMeasure d (m + 1))) +
        ∫ u in A k, (M u (m + 1) - M u k) ^ 2 ∂(bgdProdMeasure d (m + 1)) := by
      have hsq : ∀ u, (M u (m + 1)) ^ 2 =
          (M u k) ^ 2 + 2 * (M u k * (M u (m + 1) - M u k)) + (M u (m + 1) - M u k) ^ 2 :=
        fun u => by ring
      have hdiff_sq_int : MeasureTheory.IntegrableOn (fun u => (M u (m + 1) - M u k) ^ 2) (A k)
          (bgdProdMeasure d (m + 1)) :=
        (MeasureTheory.Integrable.of_bound (((hM_meas (m + 1)).sub (hM_meas k)).pow_const 2).aestronglyMeasurable
          (((m + 1 : ℝ) * B + (k : ℝ) * B) ^ 2) (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have hle : |M u (m + 1) - M u k| ≤ (m + 1 : ℝ) * B + (k : ℝ) * B := by
              have h1 := hM_bound (m + 1) u; push_cast at h1
              exact (abs_sub _ _).trans (add_le_add h1 (hM_bound k u))
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2)).integrableOn
      have hcross_on : MeasureTheory.IntegrableOn (fun u => M u k * (M u (m + 1) - M u k)) (A k)
          (bgdProdMeasure d (m + 1)) :=
        (MeasureTheory.Integrable.of_bound ((hM_meas k).mul ((hM_meas (m + 1)).sub (hM_meas k))).aestronglyMeasurable
          (((k : ℝ) * B) * ((m + 1 : ℝ) * B + (k : ℝ) * B))
          (Filter.Eventually.of_forall fun u => by
            dsimp only [Pi.mul_apply, Pi.sub_apply]
            rw [Real.norm_eq_abs, abs_mul]
            have h1 := hM_bound (m + 1) u; push_cast at h1
            exact mul_le_mul (hM_bound k u)
              ((abs_sub _ _).trans (add_le_add h1 (hM_bound k u)))
              (abs_nonneg _) (by positivity))).integrableOn
      simp_rw [hsq]
      rw [MeasureTheory.integral_add
            (bgdIntegrable_add (hM_sq_int k).integrableOn (bgdIntegrable_const_mul hcross_on 2))
            hdiff_sq_int,
        MeasureTheory.integral_add (hM_sq_int k).integrableOn (bgdIntegrable_const_mul hcross_on 2),
        MeasureTheory.integral_const_mul, hcross0, mul_zero, add_zero]
    have hlb_Ak : lam ^ 2 * (bgdProdMeasure d (m + 1)).real (A k) ≤
        ∫ u in A k, (M u k) ^ 2 ∂(bgdProdMeasure d (m + 1)) := by
      have hmono : ∫ _u in A k, lam ^ 2 ∂(bgdProdMeasure d (m + 1)) ≤
          ∫ u in A k, (M u k) ^ 2 ∂(bgdProdMeasure d (m + 1)) := by
        refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (by simp))
          (hM_sq_int k).integrableOn (hA_meas k) fun u hu => ?_
        have hlt : M u k < -lam := hu.2
        nlinarith
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm] at hmono
      exact hmono
    have hnn : 0 ≤ ∫ u in A k, (M u (m + 1) - M u k) ^ 2 ∂(bgdProdMeasure d (m + 1)) :=
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    linarith
  have hkolm : (bgdProdMeasure d (m + 1)).real Ebad ≤ ((m + 1 : ℝ) * v) / lam ^ 2 := by
    have hsum_meas : (bgdProdMeasure d (m + 1)).real Ebad =
        ∑ k ∈ Finset.range (m + 2), (bgdProdMeasure d (m + 1)).real (A k) := by
      dsimp only [Ebad, MeasureTheory.Measure.real]
      rw [MeasureTheory.measure_biUnion_finset hA_disj (fun k _ => hA_meas k),
        ENNReal.toReal_sum (fun k _ => MeasureTheory.measure_ne_top _ _)]
    have hsum_int : ∫ u in Ebad, (M u (m + 1)) ^ 2 ∂(bgdProdMeasure d (m + 1)) =
        ∑ k ∈ Finset.range (m + 2), ∫ u in A k, (M u (m + 1)) ^ 2 ∂(bgdProdMeasure d (m + 1)) :=
      MeasureTheory.integral_biUnion_finset (Finset.range (m + 2)) (fun k _ => hA_meas k)
        hA_disj (fun k _ => (hM_sq_int (m + 1)).integrableOn)
    have hle_tot : ∫ u in Ebad, (M u (m + 1)) ^ 2 ∂(bgdProdMeasure d (m + 1)) ≤
        ∫ u, (M u (m + 1)) ^ 2 ∂(bgdProdMeasure d (m + 1)) :=
      MeasureTheory.setIntegral_le_integral (hM_sq_int (m + 1)) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have hvar_n := hM_var (m + 1) le_rfl
    push_cast at hvar_n
    have h1 : lam ^ 2 * (bgdProdMeasure d (m + 1)).real Ebad ≤ (m + 1 : ℝ) * v := by
      rw [hsum_meas, Finset.mul_sum]
      calc ∑ k ∈ Finset.range (m + 2), lam ^ 2 * (bgdProdMeasure d (m + 1)).real (A k)
          ≤ ∑ k ∈ Finset.range (m + 2), ∫ u in A k, (M u (m + 1)) ^ 2 ∂(bgdProdMeasure d (m + 1)) :=
            Finset.sum_le_sum hA_bound
        _ = ∫ u in Ebad, (M u (m + 1)) ^ 2 ∂(bgdProdMeasure d (m + 1)) := hsum_int.symm
        _ ≤ ∫ u, (M u (m + 1)) ^ 2 ∂(bgdProdMeasure d (m + 1)) := hle_tot
        _ ≤ (m + 1 : ℝ) * v := hvar_n
    rw [le_div_iff₀ (sq_pos_of_pos hlam)]
    linarith
  have hgood : ∀ u, u ∉ Ebad → ∀ k ≤ m + 1, -lam ≤ M u k := by
    intro u hu
    by_contra hnot
    push_neg at hnot
    have hex : ∃ k, k ≤ m + 1 ∧ M u k < -lam := hnot
    let kmin := Nat.find hex
    have hkmin_spec := Nat.find_spec hex
    have hu_Ak : u ∈ A kmin := ⟨fun j hj => by
      by_contra hj_lt; push_neg at hj_lt
      exact Nat.find_min hex hj ⟨le_trans hj.le hkmin_spec.1, hj_lt⟩, hkmin_spec.2⟩
    exact hu (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hkmin_spec.1)) hu_Ak)
  have hM_abs_int : ∀ k ≤ m + 1,
      ∫ u, |M u k| ∂(bgdProdMeasure d (m + 1)) ≤ Real.sqrt ((m + 1 : ℝ) * v) := by
    intro k hk
    have hMabs_i : MeasureTheory.Integrable (fun u => |M u k|) (bgdProdMeasure d (m + 1)) :=
      MeasureTheory.Integrable.of_bound (hM_meas k).abs.aestronglyMeasurable
        ((k : ℝ) * B) (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_abs]; exact hM_bound k u)
    set s := ∫ u, |M u k| ∂(bgdProdMeasure d (m + 1))
    have hs_nn : 0 ≤ s := MeasureTheory.integral_nonneg fun _ => abs_nonneg _
    have hsq_le : s ^ 2 ≤ ∫ u, (M u k) ^ 2 ∂(bgdProdMeasure d (m + 1)) := by
      have hnn : 0 ≤ ∫ u, (|M u k| - s) ^ 2 ∂(bgdProdMeasure d (m + 1)) :=
        MeasureTheory.integral_nonneg fun _ => sq_nonneg _
      have hexp : ∀ u, (|M u k| - s) ^ 2 = (M u k) ^ 2 - 2 * s * |M u k| + s ^ 2 := fun u => by
        rw [sub_sq, sq_abs]; ring
      simp_rw [hexp] at hnn
      rw [MeasureTheory.integral_add
            (bgdIntegrable_sub (hM_sq_int k) (bgdIntegrable_const_mul hMabs_i (2 * s)))
            (MeasureTheory.integrable_const _),
        MeasureTheory.integral_sub (hM_sq_int k) (bgdIntegrable_const_mul hMabs_i (2 * s)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const, MeasureTheory.probReal_univ,
        one_smul] at hnn
      dsimp only [s] at hnn ⊢
      linarith
    have hvar_le : ∫ u, (M u k) ^ 2 ∂(bgdProdMeasure d (m + 1)) ≤ (m + 1 : ℝ) * v := by
      have h1 := hM_var k hk
      have hkn : (k : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast hk
      have h2 : (k : ℝ) * v ≤ (m + 1 : ℝ) * v := mul_le_mul_of_nonneg_right hkn hv
      linarith
    have hsq_rhs : (Real.sqrt ((m + 1 : ℝ) * v)) ^ 2 = (m + 1 : ℝ) * v :=
      Real.sq_sqrt (by positivity)
    have hs2 : s ^ 2 ≤ (Real.sqrt ((m + 1 : ℝ) * v)) ^ 2 := by linarith
    nlinarith [hs_nn, Real.sqrt_nonneg ((m + 1 : ℝ) * v)]
  exact ⟨hEbad_meas, hgood, hkolm, hM_abs_int⟩

private lemma bgdSum_min_le (n : ℕ) (μStep : ℝ) (hμ : 0 < μStep)
    (hhi : 90 / μStep < (n : ℝ)) (hlo : (891 / 10000 : ℝ) * (n : ℝ) ≤ 90 / μStep - 1) :
    ∑ k ∈ Finset.range n, min (90 : ℝ) ((k : ℝ) * μStep) ≤ (86 : ℝ) * (n : ℝ) := by
  let k0 : ℕ := Nat.floor (90 / μStep)
  have hk0_le_val : (k0 : ℝ) ≤ 90 / μStep := Nat.floor_le (by positivity)
  have hk0_gt_val : 90 / μStep - 1 < (k0 : ℝ) := by
    have := Nat.lt_floor_add_one (90 / μStep); linarith
  have hk0_le_n : k0 ≤ n := by
    have : (k0 : ℝ) < (n : ℝ) := lt_of_le_of_lt hk0_le_val hhi
    exact_mod_cast this.le
  rw [← Finset.sum_range_add_sum_Ico _ hk0_le_n]
  have h1 : ∑ k ∈ Finset.range k0, min (90 : ℝ) ((k : ℝ) * μStep) ≤ (45 : ℝ) * (k0 : ℝ) := by
    have hsum_k : ∑ k ∈ Finset.range k0, (k : ℝ) = (k0 : ℝ) * ((k0 : ℝ) - 1) / 2 := by
      induction k0 with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hle90 : μStep * (k0 : ℝ) ≤ 90 := by
      have := (le_div_iff₀' hμ).mp hk0_le_val; linarith
    calc ∑ k ∈ Finset.range k0, min (90 : ℝ) ((k : ℝ) * μStep)
        ≤ ∑ k ∈ Finset.range k0, ((k : ℝ) * μStep) := Finset.sum_le_sum fun k _ => min_le_right _ _
      _ = μStep * ∑ k ∈ Finset.range k0, (k : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = μStep * ((k0 : ℝ) * ((k0 : ℝ) - 1) / 2) := by rw [hsum_k]
      _ ≤ μStep * ((k0 : ℝ) * (k0 : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hμ.le
          nlinarith [Nat.cast_nonneg (α := ℝ) k0]
      _ = (μStep * (k0 : ℝ)) * (k0 : ℝ) / 2 := by ring
      _ ≤ 90 * (k0 : ℝ) / 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k0]
      _ = 45 * (k0 : ℝ) := by ring
  have h2 : ∑ k ∈ Finset.Ico k0 n, min (90 : ℝ) ((k : ℝ) * μStep) ≤ (90 : ℝ) * ((n : ℝ) - (k0 : ℝ)) := by
    calc ∑ k ∈ Finset.Ico k0 n, min (90 : ℝ) ((k : ℝ) * μStep)
        ≤ ∑ _k ∈ Finset.Ico k0 n, (90 : ℝ) := Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = (90 : ℝ) * ((n - k0 : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ = (90 : ℝ) * ((n : ℝ) - (k0 : ℝ)) := by rw [Nat.cast_sub hk0_le_n]
  have h45k0 : (4 : ℝ) * (n : ℝ) ≤ 45 * (k0 : ℝ) := by linarith
  linarith

private lemma bgdCyl_setup (d n : ℕ) (i0 : Fin d) :
    IsClosed (bgdCyl d i0) ∧
    Convex ℝ (bgdCyl d i0) ∧
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ bgdCyl d i0 ∧
    bgdCyl d i0 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 101 ∧
    (∀ _t : Fin n, ConvexOn ℝ (bgdCyl d i0) (fun x : EuclideanSpace ℝ (Fin d) => (99 - 2 * x i0) / 101)) ∧
    (∀ _t : Fin n, ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) => (99 - 2 * x i0) / 101) (bgdCyl d i0)) ∧
    (∀ _t : Fin n, ∀ x ∈ bgdCyl d i0, |(99 - 2 * x i0) / 101| ≤ (1 : ℝ)) ∧
    ((100 : ℝ) • EuclideanSpace.single i0 (1 : ℝ)) ∈ bgdCyl d i0 := by
  have hS_closed : IsClosed (bgdCyl d i0) := by
    have h1 : IsClosed {x : EuclideanSpace ℝ (Fin d) | (-1 : ℝ) ≤ x i0} :=
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ i0)
    have h2 : IsClosed {x : EuclideanSpace ℝ (Fin d) | x i0 ≤ (100 : ℝ)} :=
      isClosed_le (PiLp.continuous_apply 2 _ i0) continuous_const
    have h3 : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2 ≤ 1} := by
      have hcont_sum : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
          ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2) := by
        induction (Finset.univ.erase i0) using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have hfn : (fun x : EuclideanSpace ℝ (Fin d) => ∑ i ∈ insert a s, (x i) ^ 2) =
              fun x => (x a) ^ 2 + ∑ i ∈ s, (x i) ^ 2 := by
            ext x; exact Finset.sum_insert ha
          rw [hfn]
          exact ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) a).pow 2).add ih
      exact isClosed_le hcont_sum continuous_const
    have hS_eq : bgdCyl d i0 = ({x : EuclideanSpace ℝ (Fin d) | (-1 : ℝ) ≤ x i0} ∩
        {x : EuclideanSpace ℝ (Fin d) | x i0 ≤ (100 : ℝ)}) ∩
        {x : EuclideanSpace ℝ (Fin d) | ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2 ≤ 1} := by
      ext x; simp [bgdCyl, and_assoc]
    rw [hS_eq]
    exact (h1.inter h2).inter h3
  have hS_conv : Convex ℝ (bgdCyl d i0) := by
    intro x hx y hy a b ha hb hab
    simp only [bgdCyl, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    have hterm : ∀ i : Fin d, (a * x i + b * y i) ^ 2 ≤ a * (x i) ^ 2 + b * (y i) ^ 2 := fun i => by
      have hdiff : a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2 =
          a * b * (x i - y i) ^ 2 := by
        calc a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2
            = a * (a + b) * (x i) ^ 2 + b * (a + b) * (y i) ^ 2 - (a * x i + b * y i) ^ 2 := by
              rw [hab]; ring
          _ = a * b * (x i - y i) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
    calc ∑ i ∈ Finset.univ.erase i0, (a * x i + b * y i) ^ 2
        ≤ ∑ i ∈ Finset.univ.erase i0, (a * (x i) ^ 2 + b * (y i) ^ 2) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = a * ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2 + b * ∑ i ∈ Finset.univ.erase i0, (y i) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := by nlinarith
      _ = 1 := by linarith
  have hnorm_split : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ^ 2 = (x i0) ^ 2 + ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]
    have hsq : ∀ i : Fin d, ‖x i‖ ^ 2 = (x i) ^ 2 := fun i => by rw [Real.norm_eq_abs, sq_abs]
    simp_rw [hsq]
    exact (Finset.add_sum_erase Finset.univ (fun i => (x i) ^ 2) (Finset.mem_univ i0)).symm
  have hrS : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ bgdCyl d i0 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    rw [hnorm_split] at hsq
    have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i0, (x i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hx0_sq : (x i0) ^ 2 ≤ 1 := by linarith
    refine ⟨by nlinarith, by nlinarith, by linarith [sq_nonneg (x i0)]⟩
  have hSR : bgdCyl d i0 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 101 := by
    intro x hx
    simp only [bgdCyl, Set.mem_setOf_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (101 : ℝ) ^ 2 := by
      rw [hnorm_split]
      have hx0_sq : (x i0) ^ 2 ≤ (100 : ℝ) ^ 2 := by nlinarith
      linarith
    nlinarith [norm_nonneg x]
  have hc_conv : ∀ _t : Fin n, ConvexOn ℝ (bgdCyl d i0)
      (fun x : EuclideanSpace ℝ (Fin d) => (99 - 2 * x i0) / 101) := fun _ => by
    refine ⟨hS_conv, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : (99 - 2 * (a * x i0 + b * y i0)) / 101 =
        a * ((99 - 2 * x i0) / 101) + b * ((99 - 2 * y i0) / 101) := by
      calc (99 - 2 * (a * x i0 + b * y i0)) / 101
          = (99 * (a + b) - 2 * (a * x i0 + b * y i0)) / 101 := by rw [hab, mul_one]
        _ = a * ((99 - 2 * x i0) / 101) + b * ((99 - 2 * y i0) / 101) := by ring
    linarith
  have hc_cont : ∀ _t : Fin n, ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin d) => (99 - 2 * x i0) / 101) (bgdCyl d i0) := fun _ =>
    ((continuous_const.sub (continuous_const.mul (PiLp.continuous_apply 2 _ i0))).div_const 101).continuousOn
  have hc_bound : ∀ _t : Fin n, ∀ x ∈ bgdCyl d i0, |(99 - 2 * x i0) / 101| ≤ (1 : ℝ) := fun _ x hx => by
    simp only [bgdCyl, Set.mem_setOf_eq] at hx
    rw [abs_le]
    constructor <;> linarith
  have hxStar_mem : ((100 : ℝ) • EuclideanSpace.single i0 (1 : ℝ)) ∈ bgdCyl d i0 := by
    have hi0 : ((100 : ℝ) • EuclideanSpace.single i0 (1 : ℝ)) i0 = (100 : ℝ) := by
      simp [EuclideanSpace.single]
    refine ⟨by rw [hi0]; norm_num, by rw [hi0], ?_⟩
    have hzero : ∀ i ∈ Finset.univ.erase i0,
        (((100 : ℝ) • EuclideanSpace.single i0 (1 : ℝ)) i) ^ 2 = 0 := by
      intro i hi
      simp [EuclideanSpace.single, Finset.ne_of_mem_erase hi]
    rw [Finset.sum_eq_zero hzero]; norm_num
  exact ⟨hS_closed, hS_conv, hrS, hSR, hc_conv, hc_cont, hc_bound, hxStar_mem⟩

private lemma bgdRefute_arith (d m nSqrt : ℕ)
    (hd_cast : (d : ℝ) = 100000000) (hnSqrt_cast : (nSqrt : ℝ) = 15150000000000)
    (hn_cast : ((m + 1 : ℕ) : ℝ) = (nSqrt : ℝ) ^ 2)
    (μStep : ℝ) (hμStep_pos : 0 < μStep)
    (hμ_eq : μStep = 2 * (101 / (nSqrt : ℝ)) * (1 / 300) / (101 * (d : ℝ)))
    (Ey : ℕ → ℝ)
    (hEy_le : ∀ k < m + 1, Ey k ≤ min (90 : ℝ) ((k : ℝ) * μStep) +
      ((101 : ℝ) / Real.sqrt (d : ℝ) + 100 * (((101 : ℝ) ^ 2 / (d : ℝ)) / (9 / 10 : ℝ) ^ 2)))
    (hreg_le : ((∑ t : Fin (m + 1), (99 - 2 * Ey t.1) / 101) - ∑ _t : Fin (m + 1), (-1 : ℝ)) ≤
      3 * (1 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 6)) * ((d : ℝ) * (101 : ℝ) / (1 : ℝ)) ^ ((1 : ℝ) / 3)) :
    False := by
  let n : ℕ := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hsum_min : ∑ k ∈ Finset.range n, min (90 : ℝ) ((k : ℝ) * μStep) ≤ (86 : ℝ) * (n : ℝ) := by
    refine bgdSum_min_le n μStep hμStep_pos ?_ ?_
    · rw [hμ_eq, hn_cast, hnSqrt_cast, hd_cast]; norm_num
    · rw [hμ_eq, hn_cast, hnSqrt_cast, hd_cast]; norm_num
  have herr_le : (101 : ℝ) / Real.sqrt (d : ℝ) + 100 * (((101 : ℝ) ^ 2 / (d : ℝ)) / (9 / 10 : ℝ) ^ 2) ≤
      (1 / 10 : ℝ) := by
    have hsqd : Real.sqrt (d : ℝ) = 10000 := by
      have : (d : ℝ) = (10000 : ℝ) ^ 2 := by rw [hd_cast]; norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hsqd, hd_cast]; norm_num
  have hsum_y : ∑ k ∈ Finset.range n, Ey k ≤ (86 : ℝ) * (n : ℝ) + (1 / 10 : ℝ) * (n : ℝ) := by
    have h1 : ∑ k ∈ Finset.range n, Ey k ≤
        ∑ k ∈ Finset.range n, (min (90 : ℝ) ((k : ℝ) * μStep) +
          ((101 : ℝ) / Real.sqrt (d : ℝ) + 100 * (((101 : ℝ) ^ 2 / (d : ℝ)) / (9 / 10 : ℝ) ^ 2))) :=
      Finset.sum_le_sum fun k hk => hEy_le k (Finset.mem_range.mp hk)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2 : (n : ℝ) * ((101 : ℝ) / Real.sqrt (d : ℝ) +
        100 * (((101 : ℝ) ^ 2 / (d : ℝ)) / (9 / 10 : ℝ) ^ 2)) ≤ (n : ℝ) * (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left herr_le (Nat.cast_nonneg n)
    calc ∑ k ∈ Finset.range n, Ey k
        ≤ (∑ k ∈ Finset.range n, min (90 : ℝ) ((k : ℝ) * μStep)) +
            (n : ℝ) * ((101 : ℝ) / Real.sqrt (d : ℝ) +
              100 * (((101 : ℝ) ^ 2 / (d : ℝ)) / (9 / 10 : ℝ) ^ 2)) := h1
      _ ≤ (86 : ℝ) * (n : ℝ) + (n : ℝ) * (1 / 10 : ℝ) := add_le_add hsum_min h2
      _ = (86 : ℝ) * (n : ℝ) + (1 / 10 : ℝ) * (n : ℝ) := by ring
  have hLHS_lb : (27 / 100 : ℝ) * (n : ℝ) ≤
      (∑ t : Fin (m + 1), (99 - 2 * Ey t.1) / 101) - ∑ _t : Fin (m + 1), (-1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range Ey]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    change (27 / 100 : ℝ) * (n : ℝ) ≤
      ((n : ℝ) * 99 - 2 * ∑ k ∈ Finset.range n, Ey k) / 101 - (n : ℝ) * (-1)
    linarith only [hsum_y, hn_nn]
  have hRHS_lt : 3 * (1 : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 6)) * ((d : ℝ) * (101 : ℝ) / (1 : ℝ)) ^ ((1 : ℝ) / 3) <
      (27 / 100 : ℝ) * (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsplit : (n : ℝ) = (n : ℝ) ^ ((5 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hn16 : (n : ℝ) ^ ((1 : ℝ) / 6) = (nSqrt : ℝ) ^ ((1 : ℝ) / 3) := by
      have : (n : ℝ) = (nSqrt : ℝ) ^ (2 : ℝ) := by
        rw [hn_cast, Real.rpow_two]
      rw [this, ← Real.rpow_mul (Nat.cast_nonneg nSqrt)]; norm_num
    have hratio : 3 * (1 : ℝ) * ((d : ℝ) * (101 : ℝ) / (1 : ℝ)) ^ ((1 : ℝ) / 3) <
        (27 / 100 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [hn16]
      have hcube : (3 * (1 : ℝ) * ((d : ℝ) * (101 : ℝ) / (1 : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) <
          ((27 / 100 : ℝ) * (nSqrt : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
        have hpow1 : (((d : ℝ) * (101 : ℝ) / (1 : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
            (d : ℝ) * (101 : ℝ) / (1 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by rw [hd_cast]; norm_num)]; norm_num
        have hpow2 : ((nSqrt : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (nSqrt : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg nSqrt)]; norm_num
        rw [mul_pow, mul_pow, mul_pow, hpow1, hpow2]
        norm_num [hd_cast, hnSqrt_cast]
      by_contra hge; push_neg at hge
      have := pow_le_pow_left₀ (by positivity) hge 3
      linarith only [hcube, this]
    have hmul := mul_lt_mul_of_pos_right hratio (Real.rpow_pos_of_pos hn_pos ((5 : ℝ) / 6))
    calc 3 * (1 : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 6)) * ((d : ℝ) * (101 : ℝ) / (1 : ℝ)) ^ ((1 : ℝ) / 3)
        = (3 * (1 : ℝ) * ((d : ℝ) * (101 : ℝ) / (1 : ℝ)) ^ ((1 : ℝ) / 3)) * (n : ℝ) ^ ((5 : ℝ) / 6) := by ring
      _ < ((27 / 100 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 6)) * (n : ℝ) ^ ((5 : ℝ) / 6) := hmul
      _ = (27 / 100 : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6)) := by ring
      _ = (27 / 100 : ℝ) * (n : ℝ) := by rw [← hsplit]
  linarith only [hreg_le, hLHS_lb, hRHS_lt]

private lemma bgdRefute_cyl (d m nSqrt : ℕ)
    (hd_eq : d = 100000000) (hnSqrt_eq : nSqrt = 15150000000000)
    (hm_eq : m + 1 = nSqrt * nSqrt) (hclaim : claim_6) : False := by
  have hd : 0 < d := by omega
  have hd_cast : (d : ℝ) = 100000000 := by exact_mod_cast hd_eq
  have hnSqrt_cast : (nSqrt : ℝ) = 15150000000000 := by exact_mod_cast hnSqrt_eq
  let i0 : Fin d := ⟨0, hd⟩
  haveI := bgdSphereMeasure_isProb hd
  let n : ℕ := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hn_eq_sq : n = nSqrt * nSqrt := hm_eq
  have hn_cast : (n : ℝ) = (nSqrt : ℝ) ^ 2 := by
    rw [hn_eq_sq]; push_cast; ring
  haveI := bgdProdMeasure_isProb (n := n) hd
  let r : ℝ := 1
  let R0 : ℝ := 100
  let R : ℝ := 101
  let C : ℝ := 1
  let S : Set (EuclideanSpace ℝ (Fin d)) := bgdCyl d i0
  let c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x => (99 - 2 * x i0) / 101
  let xStar : EuclideanSpace ℝ (Fin d) := R0 • EuclideanSpace.single i0 (1 : ℝ)
  obtain ⟨hS_closed, hS_conv, hrS, hSR, hc_conv, hc_cont, hc_bound, hxStar_mem⟩ := bgdCyl_setup d n i0
  have hn_cond : (3 * R * (d : ℝ) / (2 * r)) ^ 2 ≤ (n : ℝ) := by
    rw [hn_cast, hnSqrt_cast, hd_cast]; norm_num [R, r]
  have hthm1 := hclaim d n hd hn r R C (by norm_num [r]) (by norm_num [r, R]) (by norm_num [C])
    S hS_closed hS_conv hrS hSR c hc_conv hc_cont hc_bound hn_cond xStar hxStar_mem
  -- Exact parameter values: √n = nSqrt, ν = 101 / nSqrt, α = 1/10, δ = 1/300
  have hsqrt_n : Real.sqrt (n : ℝ) = (nSqrt : ℝ) := by
    rw [hn_cast, Real.sqrt_sq (Nat.cast_nonneg nSqrt)]
  set ν : ℝ := R / (C * Real.sqrt (n : ℝ))
  set δ : ℝ := (r * R ^ 2 * (d : ℝ) ^ 2 / (12 * (n : ℝ))) ^ ((1 : ℝ) / 3)
  set α : ℝ := (3 * R * (d : ℝ) / (2 * r * Real.sqrt (n : ℝ))) ^ ((1 : ℝ) / 3)
  have hν_val : ν = 101 / (nSqrt : ℝ) := by
    dsimp only [ν]; rw [hsqrt_n]; norm_num [R, C]
  have hα_val : α = 1 / 10 := by
    dsimp only [α]; rw [hsqrt_n]
    have hinner : 3 * R * (d : ℝ) / (2 * r * (nSqrt : ℝ)) = (1 / 10 : ℝ) ^ (3 : ℕ) := by
      norm_num [R, hd_cast, r, hnSqrt_cast]
    rw [hinner, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hδ_val : δ = 1 / 300 := by
    dsimp only [δ]
    have hinner : r * R ^ 2 * (d : ℝ) ^ 2 / (12 * (n : ℝ)) = (1 / 300 : ℝ) ^ (3 : ℕ) := by
      rw [hn_cast]; norm_num [r, R, hd_cast, hnSqrt_cast]
    rw [hinner, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hα0 : 0 ≤ α := by rw [hα_val]; norm_num
  have hα1 : α ≤ 1 := by rw [hα_val]; norm_num
  have hδ0 : 0 ≤ δ := by rw [hδ_val]; norm_num
  have hδ_le : δ ≤ α * r := by rw [hδ_val, hα_val]; norm_num [r]
  have h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S := hrS (Metric.mem_closedBall_self (by norm_num [r]))
  have hSα_closed : IsClosed (bgdScale (1 - α) S) := bgdScale_closed_any ⟨0, h0S⟩ hS_closed (1 - α)
  have hSα_conv : Convex ℝ (bgdScale (1 - α) S) := bgdScale_convex hS_conv (1 - α)
  have hSα_ne : (bgdScale (1 - α) S).Nonempty := ⟨0, ⟨0, h0S, smul_zero _⟩⟩
  -- Explicit membership of bgdScale (1 - α) S = bgdScale (9/10) S
  have hS_eq_cyl : S = bgdCyl d i0 := rfl
  have h1mα : (1 : ℝ) - α = 9 / 10 := by rw [hα_val]; norm_num
  have hSα_iff : ∀ z : EuclideanSpace ℝ (Fin d),
      z ∈ bgdScale (1 - α) S ↔ -(9 / 10 : ℝ) ≤ z i0 ∧ z i0 ≤ 90 ∧
        ∑ i ∈ Finset.univ.erase i0, (z i) ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := fun z => by
    rw [hS_eq_cyl, h1mα]; exact bgdCyl_scale_iff i0 z
  -- First coordinate of projection onto bgdScale (1 - α) S is exact clipping to [-9/10, 90]
  have hproj_i0 : ∀ x : EuclideanSpace ℝ (Fin d),
      (bgdProj (bgdScale (1 - α) S) x) i0 = max (-(9 / 10 : ℝ)) (min (90 : ℝ) (x i0)) := fun x => by
    rw [hS_eq_cyl, h1mα]
    exact bgdCyl_proj_i0 i0
      (by rwa [← h1mα, ← hS_eq_cyl])
      (by rwa [← h1mα, ← hS_eq_cyl])
      (by rwa [← h1mα, ← hS_eq_cyl]) x
  -- Martingale increments X_t and running sums M_k
  set μStep : ℝ := 2 * ν * δ / (101 * (d : ℝ))
  have hμStep_pos : 0 < μStep := by dsimp only [μStep]; rw [hν_val, hδ_val]; positivity
  let y0 : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℕ → ℝ :=
    fun u k => (bgdY S c α δ ν u k) i0
  let ξ : Fin n → (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ :=
    fun t u => -ν * c t (bgdX S c α δ ν u t) * (u t).1 i0
  let X : Fin n → (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ :=
    fun t u => ξ t u - μStep
  let M : (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℕ → ℝ :=
    fun u k => ∑ s ∈ Finset.range k, if h : s < n then X ⟨s, h⟩ u else 0
  have hy0_meas : ∀ k : ℕ, Measurable (fun u => y0 u k) := fun k =>
    (PiLp.continuous_apply 2 _ i0).measurable.comp
      (bgdY_measurable hS_closed hS_conv (by norm_num [r]) hrS hc_cont hα0 hα1 hδ0 hδ_le ν k)
  have hξ_meas : ∀ t : Fin n, Measurable (ξ t) := fun t => by
    dsimp only [ξ, c, bgdX]
    have hx_m : Measurable (fun u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        (bgdY S c α δ ν u t.1 + δ • (u t).1) i0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i0).measurable.comp
        ((bgdY_measurable hS_closed hS_conv (by norm_num [r]) hrS hc_cont hα0 hα1 hδ0 hδ_le ν t.1).add
          ((continuous_id.const_smul δ).measurable.comp
            (continuous_subtype_val.measurable.comp (measurable_pi_apply (t : Fin n)))))
    have hu_m : Measurable (fun u : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (u t).1 i0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i0).measurable.comp
        (continuous_subtype_val.measurable.comp (measurable_pi_apply (t : Fin n)))
    exact (measurable_const.mul ((measurable_const.sub (measurable_const.mul hx_m)).div_const 101)).mul hu_m
  have hX_meas : ∀ t : Fin n, Measurable (X t) := fun t => (hξ_meas t).sub measurable_const
  have hξ_bound : ∀ t u, |ξ t u| ≤ ν := fun t u => by
    dsimp only [ξ]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by rw [hν_val]; positivity)]
    have hc_b := hc_bound t _ (bgdX_mem hS_closed hS_conv (by norm_num [r]) hrS c hα0 hα1 hδ0 hδ_le ν u t)
    have hu_b : |(u t).1 i0| ≤ 1 := by
      have := PiLp.norm_apply_le (u t).1 i0
      rw [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp (u t).2] at this; exact this
    have h1 : ν * |c t (bgdX S c α δ ν u t)| ≤ ν * 1 :=
      mul_le_mul_of_nonneg_left (by simpa [C] using hc_b) (by rw [hν_val]; positivity)
    calc ν * |c t (bgdX S c α δ ν u t)| * |(u t).1 i0| ≤ (ν * 1) * 1 :=
          mul_le_mul h1 hu_b (abs_nonneg _) (by rw [hν_val]; positivity)
      _ = ν := by ring
  have hX_bound : ∀ t u, |X t u| ≤ ν + μStep := fun t u => by
    dsimp only [X]
    calc |ξ t u - μStep| ≤ |ξ t u| + |μStep| := abs_sub _ _
      _ ≤ ν + μStep := by rw [abs_of_pos hμStep_pos]; linarith [hξ_bound t u]
  have hM_meas : ∀ k, Measurable (fun u => M u k) := fun k => by
    refine Finset.measurable_sum _ fun s _ => ?_
    by_cases h : s < n
    · simp only [dif_pos h]; exact hX_meas ⟨s, h⟩
    · simp only [dif_neg h]; exact measurable_const
  have hM_bound : ∀ k u, |M u k| ≤ (k : ℝ) * (ν + μStep) := fun k u => by
    dsimp only [M]
    calc |∑ s ∈ Finset.range k, if h : s < n then X ⟨s, h⟩ u else 0|
        ≤ ∑ s ∈ Finset.range k, |if h : s < n then X ⟨s, h⟩ u else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ Finset.range k, (ν + μStep) := Finset.sum_le_sum fun s _ => by
          by_cases h : s < n
          · simp only [dif_pos h]; exact hX_bound ⟨s, h⟩ u
          · simp only [dif_neg h, abs_zero]; linarith [hμStep_pos, show 0 ≤ ν by rw [hν_val]; positivity]
      _ = (k : ℝ) * (ν + μStep) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Coordinate-0 recursion for y0
  have hy0_succ : ∀ (t : Fin n) u,
      y0 u (t.1 + 1) = max (-(9 / 10 : ℝ)) (min (90 : ℝ) (y0 u t.1 + X t u + μStep)) := by
    intro t u
    dsimp only [y0]
    conv_lhs => unfold bgdY
    rw [dif_pos t.2, hproj_i0]
    congr 1; congr 1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, X, ξ, bgdX, Fin.eta]
    ring
  -- Conditional mean zero and second moment ≤ ν^2 / d of X_t
  have hsp_ne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨⟨EuclideanSpace.single i0 1, by simp [Metric.mem_sphere]⟩⟩
  have hX_cond_zero : ∀ (t : Fin (m + 1)) (urest : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      ∫ ut, X t (t.insertNth ut urest) ∂(bgdSphereMeasure d) = 0 := by
    intro t urest
    set u0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := Classical.arbitrary _
    set a : ℝ := y0 (t.insertNth u0 urest) t.1
    have hc_eval : ∀ z : EuclideanSpace ℝ (Fin d), c t z = (99 - 2 * z i0) / 101 := fun _ => rfl
    have hpt : ∀ ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        X t (t.insertNth ut urest) =
        (-ν * (99 - 2 * a) / 101) * ut.1 i0 + (2 * ν * δ / 101) * (ut.1 i0) ^ 2 - μStep := by
      intro ut
      have hy_eq : (bgdY S c α δ ν (t.insertNth ut urest) t.1) i0 = a := by
        dsimp only [a, y0]
        rw [bgdY_indep S c α δ ν t ut u0 urest t.1 le_rfl]
      dsimp only [X, ξ, bgdX]
      rw [Fin.insertNth_apply_same (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        hc_eval, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy_eq]
      ring
    simp_rw [hpt]
    have hint1 : MeasureTheory.Integrable
        (fun ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => ut.1 i0) (bgdSphereMeasure d) :=
      ((PiLp.continuous_apply 2 _ i0).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : MeasureTheory.Integrable
        (fun ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (ut.1 i0) ^ 2) (bgdSphereMeasure d) :=
      (((PiLp.continuous_apply 2 _ i0).comp continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_sub
          (bgdIntegrable_add (bgdIntegrable_const_mul hint1 _) (bgdIntegrable_const_mul hint2 _))
          (MeasureTheory.integrable_const _),
      MeasureTheory.integral_add (bgdIntegrable_const_mul hint1 _) (bgdIntegrable_const_mul hint2 _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    have h0 := bgdSphereExpect_coord_zero hd i0
    have hsq := bgdSphereExpect_coord_sq hd i0
    unfold bgdSphereExpect at h0 hsq
    rw [h0, hsq]
    dsimp only [μStep]
    ring
  have hX_sq_int : ∀ t : Fin (m + 1),
      ∫ u, (X t u) ^ 2 ∂(bgdProdMeasure d (m + 1)) ≤ ν ^ 2 / (d : ℝ) := by
    intro t
    haveI := bgdProdMeasure_isProb (n := m) hd
    have hXsq_int : MeasureTheory.Integrable (fun u => (X t u) ^ 2) (bgdProdMeasure d (m + 1)) :=
      MeasureTheory.Integrable.of_bound ((hX_meas t).pow_const 2).aestronglyMeasurable
        ((ν + μStep) ^ 2) (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hX_bound t u) 2)
    rw [bgdProd_integral_coord hd t hXsq_int]
    have hinner_le : ∀ urest, ∫ ut, (X t (t.insertNth ut urest)) ^ 2 ∂(bgdSphereMeasure d) ≤
        ν ^ 2 / (d : ℝ) := by
      intro urest
      have hins_cont : Continuous (fun ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
          Fin.insertNth (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) t ut urest) :=
        continuous_pi fun j => by
          by_cases hj : j = t
          · subst j
            have : (fun ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
                Fin.insertNth (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) t ut urest t) = id := by
              funext ut; exact Fin.insertNth_apply_same (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) t ut urest
            rw [this]; exact continuous_id
          · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
            subst hk
            have : (fun ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
                Fin.insertNth (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) t ut urest (t.succAbove k)) =
                fun _ => urest k := by
              funext ut; exact Fin.insertNth_apply_succAbove (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) t ut urest k
            rw [this]; exact continuous_const
      have hξ_int : MeasureTheory.Integrable
          (fun ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (ξ t (t.insertNth ut urest)) ^ 2)
          (bgdSphereMeasure d) :=
        MeasureTheory.Integrable.of_bound (((hξ_meas t).comp hins_cont.measurable).pow_const 2).aestronglyMeasurable
          (ν ^ 2) (Filter.Eventually.of_forall fun ut => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hξ_bound t _) 2)
      have hX_int : MeasureTheory.Integrable
          (fun ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => X t (t.insertNth ut urest))
          (bgdSphereMeasure d) :=
        MeasureTheory.Integrable.of_bound ((hX_meas t).comp hins_cont.measurable).aestronglyMeasurable
          (ν + μStep) (Filter.Eventually.of_forall fun ut => by rw [Real.norm_eq_abs]; exact hX_bound t _)
      have hvar : ∫ ut, (X t (t.insertNth ut urest)) ^ 2 ∂(bgdSphereMeasure d) ≤
          ∫ ut, (ξ t (t.insertNth ut urest)) ^ 2 ∂(bgdSphereMeasure d) := by
        have hdecomp : ∀ ut, (ξ t (t.insertNth ut urest)) ^ 2 =
            (X t (t.insertNth ut urest)) ^ 2 + 2 * μStep * X t (t.insertNth ut urest) + μStep ^ 2 :=
          fun ut => by dsimp only [X]; ring
        have hXsq_u : MeasureTheory.Integrable
            (fun ut => (X t (t.insertNth ut urest)) ^ 2) (bgdSphereMeasure d) :=
          MeasureTheory.Integrable.of_bound (((hX_meas t).comp hins_cont.measurable).pow_const 2).aestronglyMeasurable
            ((ν + μStep) ^ 2) (Filter.Eventually.of_forall fun ut => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hX_bound t _) 2)
        have hEq : ∫ ut, (ξ t (t.insertNth ut urest)) ^ 2 ∂(bgdSphereMeasure d) =
            (∫ ut, (X t (t.insertNth ut urest)) ^ 2 ∂(bgdSphereMeasure d)) + μStep ^ 2 := by
          simp_rw [hdecomp]
          rw [MeasureTheory.integral_add
                (bgdIntegrable_add hXsq_u (bgdIntegrable_const_mul hX_int _))
                (MeasureTheory.integrable_const _),
            MeasureTheory.integral_add hXsq_u (bgdIntegrable_const_mul hX_int _),
            MeasureTheory.integral_const_mul, hX_cond_zero t urest, mul_zero, add_zero,
            MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
        linarith [sq_nonneg μStep]
      have hξ_ub : ∀ ut, (ξ t (t.insertNth ut urest)) ^ 2 ≤ ν ^ 2 * (ut.1 i0) ^ 2 := fun ut => by
        dsimp only [ξ]
        rw [Fin.insertNth_apply_same (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)]
        have hc_b := hc_bound t (bgdX S c α δ ν (t.insertNth ut urest) t)
          (bgdX_mem hS_closed hS_conv (by norm_num [r]) hrS c hα0 hα1 hδ0 hδ_le ν (t.insertNth ut urest) t)
        have hc_abs : |c t (bgdX S c α δ ν (t.insertNth ut urest) t)| ≤ 1 := by simpa [C] using hc_b
        have hc_sq : (c t (bgdX S c α δ ν (t.insertNth ut urest) t)) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (c t (bgdX S c α δ ν (t.insertNth ut urest) t))]
        calc (-ν * c t (bgdX S c α δ ν (t.insertNth ut urest) t) * ut.1 i0) ^ 2
            = (c t (bgdX S c α δ ν (t.insertNth ut urest) t)) ^ 2 * (ν ^ 2 * (ut.1 i0) ^ 2) := by ring
          _ ≤ 1 * (ν ^ 2 * (ut.1 i0) ^ 2) := mul_le_mul_of_nonneg_right hc_sq (by positivity)
          _ = ν ^ 2 * (ut.1 i0) ^ 2 := one_mul _
      have hint_u2 : MeasureTheory.Integrable
          (fun ut : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => ν ^ 2 * (ut.1 i0) ^ 2)
          (bgdSphereMeasure d) :=
        ((((PiLp.continuous_apply 2 _ i0).comp continuous_subtype_val).pow 2).const_mul _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hmono := MeasureTheory.integral_mono hξ_int hint_u2 hξ_ub
      rw [MeasureTheory.integral_const_mul] at hmono
      have hsq := bgdSphereExpect_coord_sq hd i0
      unfold bgdSphereExpect at hsq
      rw [hsq] at hmono
      linarith [show ν ^ 2 * (1 / (d : ℝ)) = ν ^ 2 / (d : ℝ) by ring]
    have hinner_int : MeasureTheory.Integrable
        (fun urest : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
          ∫ ut, (X t (t.insertNth ut urest)) ^ 2 ∂(bgdSphereMeasure d))
        (bgdProdMeasure d m) := by
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => bgdSphereMeasure d) t
      have heq_p : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
          (Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =>
          (X t ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (m + 1) => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) t).symm p)) ^ 2) =
          (fun p => (X t (t.insertNth p.1 p.2)) ^ 2) := by
        ext ⟨ut, urest⟩; rfl
      have hint_prod : MeasureTheory.Integrable
          (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
            (Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =>
            (X t (t.insertNth p.1 p.2)) ^ 2)
          ((bgdSphereMeasure d).prod (MeasureTheory.Measure.pi fun _ : Fin m => bgdSphereMeasure d)) := by
        rw [← heq_p]
        exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hXsq_int
      exact hint_prod.integral_prod_right
    have hmono := MeasureTheory.integral_mono hinner_int
      (MeasureTheory.integrable_const (ν ^ 2 / (d : ℝ))) hinner_le
    simpa [MeasureTheory.integral_const, MeasureTheory.probReal_univ] using hmono
  -- Adaptedness of X_s to coordinates < s
  have hX_indep : ∀ (s t : Fin (m + 1)), s.1 < t.1 →
      ∀ (u1 u2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (urest : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      X s (t.insertNth u1 urest) = X s (t.insertNth u2 urest) := by
    intro s t hst u1 u2 urest
    dsimp only [X, ξ, bgdX]
    have hne : s ≠ t := fun h => by have := congrArg Fin.val h; omega
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    rw [bgdY_indep S c α δ ν t u1 u2 urest s.1 hst.le, ← hj,
      Fin.insertNth_apply_succAbove (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) t u1 urest j,
      Fin.insertNth_apply_succAbove (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) t u2 urest j]
  -- Apply modular Kolmogorov maximal inequality + L1 bound
  have hkolm_pkg := bgdMartingale_kolmogorov hd X
    (by linarith [hμStep_pos, show 0 ≤ ν by rw [hν_val]; positivity])
    (by positivity) (by norm_num : (0 : ℝ) < 9 / 10)
    hX_meas hX_bound hX_cond_zero hX_sq_int hX_indep
  dsimp only at hkolm_pkg
  let Ebad : Set (Fin (m + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⋃ k ∈ Finset.range (n + 1), {u | (∀ j < k, -(9 / 10 : ℝ) ≤ M u j) ∧ M u k < -(9 / 10 : ℝ)}
  have hEbad_meas : MeasurableSet Ebad := hkolm_pkg.1
  have hgood : ∀ u, u ∉ Ebad → ∀ k ≤ n, -(9 / 10 : ℝ) ≤ M u k := hkolm_pkg.2.1
  have hnv_eq : (m + 1 : ℝ) * (ν ^ 2 / (d : ℝ)) = R ^ 2 / (d : ℝ) := by
    have hcast : (m + 1 : ℝ) = (n : ℝ) := by dsimp only [n]; push_cast; ring
    rw [hcast, hν_val, hn_cast]
    have hns_ne : (nSqrt : ℝ) ≠ 0 := by rw [hnSqrt_cast]; norm_num
    field_simp [hns_ne]; norm_num [R]
  have hkolm : (bgdProdMeasure d (m + 1)).real Ebad ≤ (R ^ 2 / (d : ℝ)) / (9 / 10 : ℝ) ^ 2 := by
    have h1 := hkolm_pkg.2.2.1
    rw [hnv_eq] at h1
    exact h1
  have hM_abs_int : ∀ k ≤ n,
      ∫ u, |M u k| ∂(bgdProdMeasure d (m + 1)) ≤ R / Real.sqrt (d : ℝ) := fun k hk => by
    have h1 := hkolm_pkg.2.2.2 k hk
    rw [hnv_eq, Real.sqrt_div (sq_nonneg R), Real.sqrt_sq (by norm_num [R])] at h1
    exact h1
  -- Pointwise induction on good event: y0 u k ≤ min 90 (M u k + k * μStep)
  have hy0_good : ∀ u, u ∉ Ebad → ∀ k ≤ n, y0 u k ≤ min (90 : ℝ) (M u k + (k : ℝ) * μStep) := by
    intro u hu k hk
    induction k with
    | zero =>
      simp only [y0, bgdY, PiLp.zero_apply, M, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
        zero_mul, add_zero, le_min_iff]
      exact ⟨by norm_num, le_rfl⟩
    | succ k ih =>
      have hk_lt : k < m + 1 := hk
      have hM_succ : M u (k + 1) = M u k + X ⟨k, hk_lt⟩ u := by
        dsimp only [M]; rw [Finset.sum_range_succ, dif_pos hk_lt]
      have hprev := ih (Nat.le_of_succ_le hk)
      have hge_lo : -(9 / 10 : ℝ) ≤ M u (k + 1) + ((k + 1 : ℕ) : ℝ) * μStep := by
        have := hgood u hu (k + 1) hk
        have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * μStep := by positivity
        linarith
      rw [hy0_succ ⟨k, hk_lt⟩ u]
      refine max_le ?_ ?_
      · exact le_min (by norm_num) hge_lo
      · refine le_min (min_le_left _ _) ?_
        have h1 : min (90 : ℝ) (y0 u k + X ⟨k, hk_lt⟩ u + μStep) ≤ y0 u k + X ⟨k, hk_lt⟩ u + μStep :=
          min_le_right _ _
        have h2 : y0 u k ≤ M u k + (k : ℝ) * μStep := le_trans hprev (min_le_right _ _)
        rw [hM_succ]; push_cast; linarith
  -- Global pointwise bound on y0 u k for ALL u
  have hy0_all : ∀ (k : ℕ) (hk : k ≤ n) u,
      y0 u k ≤ min (90 : ℝ) ((k : ℝ) * μStep) + |M u k| + Set.indicator Ebad (fun _ => (100 : ℝ)) u := by
    intro k hk u
    by_cases hu : u ∈ Ebad
    · rw [Set.indicator_of_mem hu]
      have hy_m := (hSα_iff (bgdY S c α δ ν u k)).mp (bgdY_mem hS_closed hS_conv h0S c α δ ν u k)
      have hmin_nn : 0 ≤ min (90 : ℝ) ((k : ℝ) * μStep) := le_min (by norm_num) (by positivity)
      linarith [hy_m.2.1, abs_nonneg (M u k)]
    · rw [Set.indicator_of_notMem hu, add_zero]
      have hg := hy0_good u hu k hk
      have hmin_le : min (90 : ℝ) (M u k + (k : ℝ) * μStep) ≤ min (90 : ℝ) ((k : ℝ) * μStep) + |M u k| := by
        rcases le_total (90 : ℝ) ((k : ℝ) * μStep) with hle | hge
        · rw [min_eq_left hle]; linarith [min_le_left (90 : ℝ) (M u k + (k : ℝ) * μStep), abs_nonneg (M u k)]
        · rw [min_eq_right hge]; linarith [min_le_right (90 : ℝ) (M u k + (k : ℝ) * μStep), le_abs_self (M u k)]
      exact le_trans hg hmin_le
  -- Bound E[y0 u k] for every k < n
  have hy0_int_le : ∀ k < n,
      ∫ u, y0 u k ∂(bgdProdMeasure d (m + 1)) ≤
        min (90 : ℝ) ((k : ℝ) * μStep) + (R / Real.sqrt (d : ℝ) + 100 * ((R ^ 2 / (d : ℝ)) / (9 / 10 : ℝ) ^ 2)) := by
    intro k hk
    have hy_i : MeasureTheory.Integrable (fun u => y0 u k) (bgdProdMeasure d (m + 1)) :=
      MeasureTheory.Integrable.of_bound (hy0_meas k).aestronglyMeasurable 90
        (Filter.Eventually.of_forall fun u => by
          have hm := (hSα_iff (bgdY S c α δ ν u k)).mp (bgdY_mem hS_closed hS_conv h0S c α δ ν u k)
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hm.1, hm.2.1])
    have hMabs_i : MeasureTheory.Integrable (fun u => |M u k|) (bgdProdMeasure d (m + 1)) :=
      MeasureTheory.Integrable.of_bound (hM_meas k).abs.aestronglyMeasurable
        ((k : ℝ) * (ν + μStep)) (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_abs]; exact hM_bound k u)
    have hind_i : MeasureTheory.Integrable (Set.indicator Ebad (fun _ => (100 : ℝ)))
        (bgdProdMeasure d (m + 1)) :=
      (MeasureTheory.integrable_const (100 : ℝ)).indicator hEbad_meas
    have hmono := MeasureTheory.integral_mono hy_i
      (bgdIntegrable_add (bgdIntegrable_add (MeasureTheory.integrable_const _) hMabs_i) hind_i)
      (hy0_all k hk.le)
    rw [MeasureTheory.integral_add
          (bgdIntegrable_add (MeasureTheory.integrable_const _) hMabs_i) hind_i,
      MeasureTheory.integral_add (MeasureTheory.integrable_const _) hMabs_i,
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
      MeasureTheory.integral_indicator hEbad_meas, MeasureTheory.setIntegral_const, smul_eq_mul] at hmono
    linarith only [hmono, hM_abs_int k hk.le, hkolm]
  -- Sum over t : Fin n to lower bound expected regret
  have hcx_int : ∀ t : Fin (m + 1),
      MeasureTheory.Integrable (fun u => c t (bgdX S c α δ ν u t)) (bgdProdMeasure d (m + 1)) := fun t => by
    have hy_m := bgdY_measurable hS_closed hS_conv (by norm_num [r]) hrS hc_cont hα0 hα1 hδ0 hδ_le ν t.1
    have hx_m : Measurable (fun u => bgdX S c α δ ν u t) :=
      hy_m.add ((continuous_id.const_smul δ).measurable.comp
        (continuous_subtype_val.measurable.comp (measurable_pi_apply (t : Fin n))))
    refine MeasureTheory.Integrable.of_bound
      ((((continuous_const.sub (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i0))).div_const 101).measurable.comp hx_m).aestronglyMeasurable)
      C (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]
        exact hc_bound t _ (bgdX_mem hS_closed hS_conv (by norm_num [r]) hrS c hα0 hα1 hδ0 hδ_le ν u t))
  have hcx_eq : ∀ t : Fin (m + 1),
      ∫ u, c t (bgdX S c α δ ν u t) ∂(bgdProdMeasure d (m + 1)) =
        (99 - 2 * ∫ u, y0 u t.1 ∂(bgdProdMeasure d (m + 1))) / 101 := by
    intro t
    have hrew : ∀ u, c t (bgdX S c α δ ν u t) = (99 - 2 * y0 u t.1) / 101 - (2 * δ / 101) * (u t).1 i0 :=
      fun u => by
        simp only [c, bgdX, y0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hy_i : MeasureTheory.Integrable (fun u => y0 u t.1) (bgdProdMeasure d (m + 1)) :=
      MeasureTheory.Integrable.of_bound (hy0_meas t.1).aestronglyMeasurable 90
        (Filter.Eventually.of_forall fun u => by
          have hm := (hSα_iff (bgdY S c α δ ν u t.1)).mp (bgdY_mem hS_closed hS_conv h0S c α δ ν u t.1)
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith only [hm.1, hm.2.1])
    have hu_i : MeasureTheory.Integrable (fun u : Fin (m + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        (u t).1 i0) (bgdProdMeasure d (m + 1)) :=
      MeasureTheory.Integrable.of_bound
        ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i0).measurable.comp
          (continuous_subtype_val.measurable.comp (measurable_pi_apply (t : Fin (m + 1))))).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun u => by
          have := PiLp.norm_apply_le (u t).1 i0
          rwa [mem_sphere_zero_iff_norm.mp (u t).2] at this)
    have hu_zero : ∫ u, (u t).1 i0 ∂(bgdProdMeasure d (m + 1)) = 0 := by
      rw [bgdProd_integral_coord hd t hu_i]
      have h1 : ∀ urest, ∫ ut,
          (Fin.insertNth (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) t ut urest t).1 i0
            ∂(bgdSphereMeasure d) = 0 := fun urest => by
        simp_rw [Fin.insertNth_apply_same (α := fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)]
        exact bgdSphereExpect_coord_zero hd i0
      simp_rw [h1]; exact MeasureTheory.integral_zero _ _
    simp_rw [hrew]
    rw [MeasureTheory.integral_sub
          (bgdIntegrable_div_const (bgdIntegrable_sub (MeasureTheory.integrable_const _) (bgdIntegrable_const_mul hy_i 2)) 101)
          (bgdIntegrable_const_mul hu_i _),
      MeasureTheory.integral_const_mul, hu_zero, mul_zero, sub_zero,
      MeasureTheory.integral_div,
      MeasureTheory.integral_sub (MeasureTheory.integrable_const _) (bgdIntegrable_const_mul hy_i 2),
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, MeasureTheory.integral_const_mul]
  have hxStar_val : ∀ t : Fin (m + 1), c t xStar = -1 := fun _ => by
    have hi0 : xStar i0 = R0 := by simp [xStar, EuclideanSpace.single]
    dsimp only [c]; rw [hi0]; norm_num [R0]
  have hreg_eq :
      (∫ u, ∑ t : Fin (m + 1), c t (bgdX S c α δ ν u t) ∂(bgdProdMeasure d (m + 1))) -
        ∑ t : Fin (m + 1), c t xStar =
      (∑ t : Fin (m + 1), (99 - 2 * ∫ u, y0 u t.1 ∂(bgdProdMeasure d (m + 1))) / 101) -
        ∑ _t : Fin (m + 1), (-1 : ℝ) := by
    rw [bgdIntegral_finset_sum _ (fun t _ => hcx_int t)]
    congr 1
    · exact Finset.sum_congr rfl fun t _ => hcx_eq t
    · exact Finset.sum_congr rfl fun t _ => hxStar_val t
  have hthm1' : ((∑ t : Fin (m + 1), (99 - 2 * ∫ u, y0 u t.1 ∂(bgdProdMeasure d (m + 1))) / 101) -
      ∑ _t : Fin (m + 1), (-1 : ℝ)) ≤
      3 * (1 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 6)) * ((d : ℝ) * (101 : ℝ) / (1 : ℝ)) ^ ((1 : ℝ) / 3) := by
    rw [← hreg_eq]; exact hthm1
  exact bgdRefute_arith d m nSqrt hd_cast hnSqrt_cast hn_cast μStep hμStep_pos
    (by dsimp only [μStep]; rw [hν_val, hδ_val])
    (fun k => ∫ u, y0 u k ∂(bgdProdMeasure d (m + 1)))
    hy0_int_le hthm1'

theorem refute_claim_6 : ¬ claim_6 := fun hclaim =>
  bgdRefute_cyl 100000000 (15150000000000 * 15150000000000 - 1) 15150000000000
    rfl rfl (Nat.sub_add_cancel (by norm_num)) hclaim

end Audit.A6872
