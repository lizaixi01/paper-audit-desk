import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9193

-- AUTO-BUNDLED BY scripts/lean_bundle.py (chunks=21, max_chunk=758, total_lines=11364)

-- === MODULE: M00_Part.lean ===
open scoped BigOperators Matrix
open Finset Filter Topology

/-- Norm predicate on finite-dimensional Euclidean space. -/
def dda_IsNorm {d : ℕ} (nrm : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, 0 ≤ nrm x) ∧
  (∀ x, nrm x = 0 ↔ x = 0) ∧
  (∀ (c : ℝ) x, nrm (c • x) = |c| * nrm x) ∧
  (∀ x y, nrm (x + y) ≤ nrm x + nrm y)

/-- Dual norm with respect to the standard Euclidean inner product. -/
noncomputable def dda_dualNorm {d : ℕ}
    (nrm : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup { r : ℝ | ∃ u : EuclideanSpace ℝ (Fin d), nrm u ≤ 1 ∧ r = inner ℝ v u }

/-- Global subgradient predicate. -/
def dda_IsSubgrad {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x g : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin d), f y ≥ f x + inner ℝ g (y - x)

/-- Proximal setup: 1-strongly convex differentiable psi on closed convex X containing 0. -/
def dda_IsProxSetup {d : ℕ}
    (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  dda_IsNorm nrm ∧
  IsClosed X ∧
  Convex ℝ X ∧
  (0 : EuclideanSpace ℝ (Fin d)) ∈ X ∧
  (∀ x ∈ X, HasGradientAt psi (grad_psi x) x) ∧
  (∀ x ∈ X, ∀ y ∈ X,
    psi y ≥ psi x + inner ℝ (grad_psi x) (y - x) + (1 / 2 : ℝ) * (nrm (x - y)) ^ 2) ∧
  (∀ x ∈ X, 0 ≤ psi x) ∧
  psi 0 = 0

/-- Proximal projection minimizer predicate. -/
def dda_IsProj {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (a : ℝ) (w : EuclideanSpace ℝ (Fin d)) : Prop :=
  w ∈ X ∧ ∀ y ∈ X, inner ℝ z w + psi w / a ≤ inner ℝ z y + psi y / a

/-- Doubly stochastic matrix predicate. -/
def dda_IsDoublyStochastic {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1)

/-- Distributed dual averaging run starting at iteration 1 with z_i(1) = 0. -/
def dda_IsDDARun {n d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (alpha : ℕ → ℝ)
    (x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, z 1 i = 0) ∧
  (∀ t, 1 ≤ t → ∀ i, dda_IsSubgrad (f i) (x t i) (g t i)) ∧
  (∀ t, 1 ≤ t → ∀ i, z (t + 1) i = (∑ j, P i j • z t j) + g t i) ∧
  (∀ t, 1 ≤ t → ∀ i, dda_IsProj X psi (z t i) (alpha (t - 1)) (x t i))

/-- Distributed dual averaging run referencing only stepsizes alpha(t) for t >= 1
    (no alpha(0) evaluation; initial iterate satisfies x_i(1) = 0). -/
def dda_IsDDARunFrom1 {n d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (alpha : ℕ → ℝ)
    (x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, z 1 i = 0) ∧
  (∀ i, x 1 i = 0) ∧
  (∀ t, 1 ≤ t → ∀ i, dda_IsSubgrad (f i) (x t i) (g t i)) ∧
  (∀ t, 1 ≤ t → ∀ i, z (t + 1) i = (∑ j, P i j • z t j) + g t i) ∧
  (∀ t, 1 ≤ t → ∀ i, dda_IsProj X psi (z (t + 1) i) (alpha t) (x (t + 1) i))

lemma dda_IsDDARun_of_from1 {n d : ℕ}
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : dda_IsProxSetup nrm X psi grad_psi)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    {alpha : ℕ → ℝ} (ha1 : 0 < alpha 1)
    {x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hrun : dda_IsDDARunFrom1 X psi f P alpha x z g) :
    dda_IsDDARun X psi f P (fun t => if t = 0 then alpha 1 else alpha t) x z g := by
  refine ⟨hrun.1, hrun.2.2.1, hrun.2.2.2.1, fun t ht i => ?_⟩
  by_cases ht1 : t = 1
  · subst ht1
    simp only [Nat.sub_self, ↓reduceIte, hrun.1 i, hrun.2.1 i]
    refine ⟨hp.2.2.2.1, fun y hy => ?_⟩
    simp only [inner_zero_left, zero_add, hp.2.2.2.2.2.2.2, zero_div]
    exact div_nonneg (hp.2.2.2.2.2.2.1 y hy) ha1.le
  · have hpos : t - 1 ≠ 0 := by omega
    have heq : (t - 1) + 1 = t := by omega
    have h := hrun.2.2.2.2 (t - 1) (by omega) i
    rw [heq] at h
    simpa [hpos] using h

/-- Average objective f(x) = (1/n) * sum_i f_i(x). -/
noncomputable def dda_avgFun {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, f i x

/-- Average dual vector z_bar(t) = (1/n) * sum_i z_i(t). -/
noncomputable def dda_zBar {n d : ℕ}
    (z : ℕ → Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (1 / (n : ℝ)) • ∑ i : Fin n, z t i

/-- Running local average x_hat_i(T) = (1/T) * sum_{t=1}^T x_i(t). -/
noncomputable def dda_runAvg {n d : ℕ}
    (x : ℕ → Fin n → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (T : ℝ)) • ∑ t ∈ Finset.Icc 1 T, x t i

/-- Second singular value of an n x n real matrix (n >= 2). -/
noncomputable def dda_sigma2 {n : ℕ} (hn : 2 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self P).isHermitian.eigenvalues₀
    ⟨1, by rw [Fintype.card_fin]; omega⟩)

/-! ### Basic properties of dda_IsNorm and dda_dualNorm -/

private lemma dda_norm_zero {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) : nrm 0 = 0 :=
  (hn.2.1 0).mpr rfl

lemma dda_norm_neg {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) (x : EuclideanSpace ℝ (Fin d)) : nrm (-x) = nrm x := by
  have h := hn.2.2.1 (-1) x
  simpa using h

lemma dda_norm_sub_comm {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) (x y : EuclideanSpace ℝ (Fin d)) : nrm (x - y) = nrm (y - x) := by
  rw [← dda_norm_neg hn (x - y), neg_sub]

private lemma dda_norm_sub_le {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) (x y z : EuclideanSpace ℝ (Fin d)) :
    nrm (x - z) ≤ nrm (x - y) + nrm (y - z) := by
  have : x - z = (x - y) + (y - z) := by abel
  rw [this]
  exact hn.2.2.2 _ _

private lemma dda_norm_abs_sub_le {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) (x y : EuclideanSpace ℝ (Fin d)) :
    |nrm x - nrm y| ≤ nrm (x - y) := by
  rw [abs_le]
  constructor
  · have h1 := hn.2.2.2 (y - x) x
    simp only [sub_add_cancel] at h1
    rw [dda_norm_sub_comm hn] at h1
    linarith
  · have h1 := hn.2.2.2 (x - y) y
    simp only [sub_add_cancel] at h1
    linarith

lemma dda_norm_sum_le {d : ℕ} {ι : Type*} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin d)) :
    nrm (∑ i ∈ s, v i) ≤ ∑ i ∈ s, nrm (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dda_norm_zero hn]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (hn.2.2.2 _ _) (add_le_add_right ih _)

private lemma dda_norm_le_const_mul_eucl {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin d), nrm x ≤ C * ‖x‖ := by
  refine ⟨∑ j : Fin d, nrm (EuclideanSpace.single j (1 : ℝ)),
    Finset.sum_nonneg (fun j _ => hn.1 _), ?_⟩
  intro x
  have hx : x = ∑ j : Fin d, (x j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  calc nrm x
      = nrm (∑ j : Fin d, (x j) • EuclideanSpace.single j (1 : ℝ)) := by rw [← hx]
    _ ≤ ∑ j : Fin d, nrm ((x j) • EuclideanSpace.single j (1 : ℝ)) := dda_norm_sum_le hn _ _
    _ = ∑ j : Fin d, |x j| * nrm (EuclideanSpace.single j (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ => hn.2.2.1 _ _
    _ ≤ ∑ j : Fin d, ‖x‖ * nrm (EuclideanSpace.single j (1 : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_right _ (hn.1 _)
          have := PiLp.norm_apply_le x j
          simpa [Real.norm_eq_abs] using this
    _ = (∑ j : Fin d, nrm (EuclideanSpace.single j (1 : ℝ))) * ‖x‖ := by
          rw [← Finset.mul_sum, mul_comm]

private lemma dda_norm_continuous {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) : Continuous nrm := by
  obtain ⟨C, _, hC⟩ := dda_norm_le_const_mul_eucl hn
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun x y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C ‹_›]
  exact le_trans (dda_norm_abs_sub_le hn x y) (hC (x - y))

private lemma dda_eucl_le_const_mul_norm {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin d), c * ‖x‖ ≤ nrm x := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx, dda_norm_zero hn]
  · have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ (1 : ℝ), ?_⟩
      simp [EuclideanSpace.single]
    have hS_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_sphere 0 1
    obtain ⟨u0, hu0_mem, hu0_min⟩ :=
      hS_comp.exists_isMinOn hS_ne (dda_norm_continuous hn).continuousOn
    have hu0_ne : u0 ≠ 0 := by
      intro h0
      simp [h0] at hu0_mem
    have hpos : 0 < nrm u0 := lt_of_le_of_ne (hn.1 u0) (Ne.symm ((hn.2.1 u0).not.mpr hu0_ne))
    refine ⟨nrm u0, hpos, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, dda_norm_zero hn]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : (‖x‖⁻¹) • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hxn.ne']
      have hle : nrm u0 ≤ nrm ((‖x‖⁻¹) • x) := hu0_min hmem
      rw [hn.2.2.1, abs_of_pos (inv_pos.mpr hxn)] at hle
      have := mul_le_mul_of_nonneg_right hle hxn.le
      field_simp [hxn.ne'] at this
      linarith

private lemma dda_dualNorm_bddAbove {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) (v : EuclideanSpace ℝ (Fin d)) :
    BddAbove { r : ℝ | ∃ u : EuclideanSpace ℝ (Fin d), nrm u ≤ 1 ∧ r = inner ℝ v u } := by
  obtain ⟨c, hc, hce⟩ := dda_eucl_le_const_mul_norm hn
  refine ⟨‖v‖ / c, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  have h1 : inner ℝ v u ≤ ‖v‖ * ‖u‖ := real_inner_le_norm v u
  have h2 : ‖u‖ ≤ 1 / c := by
    have := le_trans (hce u) hu
    rw [le_div_iff₀' hc]
    exact this
  calc inner ℝ v u ≤ ‖v‖ * ‖u‖ := h1
    _ ≤ ‖v‖ * (1 / c) := mul_le_mul_of_nonneg_left h2 (norm_nonneg v)
    _ = ‖v‖ / c := by ring

lemma dda_dualNorm_nonneg {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ dda_dualNorm nrm v := by
  unfold dda_dualNorm
  refine le_csSup (dda_dualNorm_bddAbove hn v) ?_
  exact ⟨0, by simp [dda_norm_zero hn], by simp⟩

lemma dda_inner_le_dualNorm_mul {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) (v u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v u ≤ dda_dualNorm nrm v * nrm u := by
  by_cases hu : u = 0
  · simp [hu, dda_norm_zero hn]
  · have hpos : 0 < nrm u := lt_of_le_of_ne (hn.1 u) (Ne.symm ((hn.2.1 u).not.mpr hu))
    have hmem : inner ℝ v ((nrm u)⁻¹ • u) ∈
        { r : ℝ | ∃ w, nrm w ≤ 1 ∧ r = inner ℝ v w } := by
      refine ⟨(nrm u)⁻¹ • u, ?_, rfl⟩
      rw [hn.2.2.1, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hle : inner ℝ v ((nrm u)⁻¹ • u) ≤ dda_dualNorm nrm v :=
      le_csSup (dda_dualNorm_bddAbove hn v) hmem
    rw [real_inner_smul_right] at hle
    have := mul_le_mul_of_nonneg_right hle hpos.le
    field_simp [hpos.ne'] at this
    linarith

private lemma dda_dualNorm_le_of_forall {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) (v : EuclideanSpace ℝ (Fin d)) (B : ℝ)
    (hB : ∀ u, nrm u ≤ 1 → inner ℝ v u ≤ B) : dda_dualNorm nrm v ≤ B := by
  unfold dda_dualNorm
  refine csSup_le ⟨0, ⟨0, by simp [dda_norm_zero hn], by simp⟩⟩ ?_
  rintro r ⟨u, hu, rfl⟩
  exact hB u hu

lemma dda_dualNorm_isNorm {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) : dda_IsNorm (dda_dualNorm nrm) := by
  refine ⟨dda_dualNorm_nonneg hn, ?_, ?_, ?_⟩
  · intro v
    constructor
    · intro hv
      by_contra hne
      have hpos : 0 < nrm v := lt_of_le_of_ne (hn.1 v) (Ne.symm ((hn.2.1 v).not.mpr hne))
      have h1 := dda_inner_le_dualNorm_mul hn v v
      rw [hv, zero_mul] at h1
      have h2 : 0 < inner ℝ v v := real_inner_self_pos.mpr hne
      linarith
    · intro hv
      subst hv
      exact le_antisymm (dda_dualNorm_le_of_forall hn 0 0 fun u _ => by simp) (dda_dualNorm_nonneg hn 0)
  · intro c v
    apply le_antisymm
    · refine dda_dualNorm_le_of_forall hn (c • v) (|c| * dda_dualNorm nrm v) fun u hu => ?_
      rw [real_inner_smul_left]
      by_cases hc : 0 ≤ c
      · rw [abs_of_nonneg hc]
        have := dda_inner_le_dualNorm_mul hn v u
        have h2 := mul_le_mul_of_nonneg_left hu (dda_dualNorm_nonneg hn v)
        linarith [mul_le_mul_of_nonneg_left (le_trans this h2) hc]
      · push Not at hc
        rw [abs_of_neg hc]
        have hneg : c * inner ℝ v u = (-c) * inner ℝ v (-u) := by simp [inner_neg_right]
        rw [hneg]
        have := dda_inner_le_dualNorm_mul hn v (-u)
        rw [dda_norm_neg hn] at this
        have h2 := mul_le_mul_of_nonneg_left hu (dda_dualNorm_nonneg hn v)
        linarith [mul_le_mul_of_nonneg_left (le_trans this h2) (neg_nonneg.mpr hc.le)]
    · by_cases hc : c = 0
      · simp [hc, dda_dualNorm_nonneg hn]
      · have habs : 0 < |c| := abs_pos.mpr hc
        rw [← le_div_iff₀' habs]
        refine dda_dualNorm_le_of_forall hn v (dda_dualNorm nrm (c • v) / |c|) fun u hu => ?_
        rw [le_div_iff₀' habs]
        have hsign : |c| * inner ℝ v u = inner ℝ (c • v) ((if 0 ≤ c then (1 : ℝ) else -1) • u) := by
          split_ifs with hpos
          · simp [real_inner_smul_left, abs_of_nonneg hpos]
          · push Not at hpos
            simp [real_inner_smul_left, inner_neg_right, abs_of_neg hpos]
        rw [hsign]
        have hnu : nrm ((if 0 ≤ c then (1 : ℝ) else -1) • u) ≤ 1 := by
          rw [hn.2.2.1]
          split_ifs <;> simpa using hu
        exact le_trans (dda_inner_le_dualNorm_mul hn (c • v) _)
          (mul_le_of_le_one_right (dda_dualNorm_nonneg hn _) hnu)
  · intro v w
    refine dda_dualNorm_le_of_forall hn (v + w) (dda_dualNorm nrm v + dda_dualNorm nrm w) fun u hu => ?_
    rw [inner_add_left]
    have h1 := le_trans (dda_inner_le_dualNorm_mul hn v u)
      (mul_le_of_le_one_right (dda_dualNorm_nonneg hn v) hu)
    have h2 := le_trans (dda_inner_le_dualNorm_mul hn w u)
      (mul_le_of_le_one_right (dda_dualNorm_nonneg hn w) hu)
    linarith

lemma dda_subgrad_dualNorm_le {d : ℕ} {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hn : dda_IsNorm nrm) {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |f x - f y| ≤ L * nrm (x - y))
    {x g : EuclideanSpace ℝ (Fin d)} (hg : dda_IsSubgrad f x g) :
    dda_dualNorm nrm g ≤ L := by
  refine dda_dualNorm_le_of_forall hn g L fun u hu => ?_
  have h1 := hg (x + u)
  have h2 := hlip (x + u) x
  have hsub : (x + u) - x = u := by abel
  rw [hsub] at h1 h2
  have h3 : f (x + u) - f x ≤ L * nrm u := (abs_le.mp h2).2
  have h4 : L * nrm u ≤ L := mul_le_of_le_one_right hL hu
  linarith

/-! ### First-order optimality and projection existence/uniqueness/Lipschitzness -/

private lemma dda_proj_fo_opt {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX_conv : Convex ℝ X)
    {psi : EuclideanSpace ℝ (Fin d) → ℝ} {grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ x ∈ X, HasGradientAt psi (grad_psi x) x)
    {u : EuclideanSpace ℝ (Fin d)} {a : ℝ} (ha : 0 < a)
    {w : EuclideanSpace ℝ (Fin d)} (hw : dda_IsProj X psi u a w)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ X) :
    0 ≤ inner ℝ u (y - w) + (1 / a) * inner ℝ (grad_psi w) (y - w) := by
  let g : ℝ → ℝ := fun t => inner ℝ u (w + t • (y - w)) + psi (w + t • (y - w)) / a
  have hline : HasDerivAt (fun t : ℝ => w + t • (y - w)) (y - w) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • (y - w)) ((1 : ℝ) • (y - w)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (y - w)
    simpa using h1.const_add w
  have hpsi_d : HasDerivAt (fun t : ℝ => psi (w + t • (y - w))) (inner ℝ (grad_psi w) (y - w)) 0 := by
    have hp := (hgrad w hw.1).hasFDerivAt
    have hline' : HasDerivAt (fun t : ℝ => w + t • (y - w)) (y - w) 0 := hline
    have hEq : w + (0 : ℝ) • (y - w) = w := by simp
    rw [← hEq] at hp
    have hc := hp.comp_hasDerivAt (0 : ℝ) hline'
    simpa [Function.comp_def] using hc
  have hin_d : HasDerivAt (fun t : ℝ => inner ℝ u (w + t • (y - w))) (inner ℝ u (y - w)) 0 := by
    have hsimp : (fun t : ℝ => inner ℝ u (w + t • (y - w))) =
        (fun t : ℝ => inner ℝ u w + t * inner ℝ u (y - w)) := by
      funext t; rw [inner_add_right, real_inner_smul_right]
    rw [hsimp]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ u (y - w))).const_add (inner ℝ u w)
  have hg_d : HasDerivAt g (inner ℝ u (y - w) + (1 / a) * inner ℝ (grad_psi w) (y - w)) 0 := by
    have hdiv := hpsi_d.div_const a
    have hsum := HasDerivAt.add hin_d hdiv
    convert hsum using 1
    ring
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (g t - g 0)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (inner ℝ u (y - w) + (1 / a) * inner ℝ (grad_psi w) (y - w))) := by
    have hs := hg_d.hasDerivWithinAt (s := Set.Ioi 0)
    have hlim := (hasDerivWithinAt_iff_tendsto_slope).mp hs
    have hdiff : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := by
      ext t; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h.ne'⟩⟩
    rw [hdiff] at hlim
    refine hlim.congr fun t => ?_
    simp [slope_def_field, div_eq_inv_mul]
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ 1 := ht.2.le
  have hmem : w + t • (y - w) ∈ X := by
    have hEq : w + t • (y - w) = (1 - t) • w + t • y := by module
    rw [hEq]
    exact hX_conv hw.1 hy (by linarith) ht_pos.le (by ring)
  have hmin := hw.2 (w + t • (y - w)) hmem
  have hg0 : g 0 = inner ℝ u w + psi w / a := by simp [g]
  have hgt : 0 ≤ g t - g 0 := by
    rw [hg0]; dsimp [g]; linarith
  exact mul_nonneg (inv_nonneg.mpr ht_pos.le) hgt

lemma dda_proj_quad_growth {d : ℕ}
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : dda_IsProxSetup nrm X psi grad_psi)
    {u : EuclideanSpace ℝ (Fin d)} {a : ℝ} (ha : 0 < a)
    {w : EuclideanSpace ℝ (Fin d)} (hw : dda_IsProj X psi u a w)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ X) :
    inner ℝ u w + psi w / a + (1 / (2 * a)) * (nrm (w - y)) ^ 2 ≤
      inner ℝ u y + psi y / a := by
  have hsc := hp.2.2.2.2.2.1 w hw.1 y hy
  have hfo := dda_proj_fo_opt hp.2.2.1 hp.2.2.2.2.1 ha hw hy
  have hsc_div : (psi y - psi w - inner ℝ (grad_psi w) (y - w)) / a ≥
      (1 / (2 * a)) * (nrm (w - y)) ^ 2 := by
    have h1 : (1 / 2 : ℝ) * (nrm (w - y)) ^ 2 ≤ psi y - psi w - inner ℝ (grad_psi w) (y - w) := by
      linarith
    calc (1 / (2 * a)) * (nrm (w - y)) ^ 2
        = ((1 / 2 : ℝ) * (nrm (w - y)) ^ 2) / a := by ring
      _ ≤ (psi y - psi w - inner ℝ (grad_psi w) (y - w)) / a :=
          div_le_div_of_nonneg_right h1 ha.le
  have hsub : inner ℝ u (y - w) = inner ℝ u y - inner ℝ u w := inner_sub_right u y w
  linarith [hfo, hsc_div, hsub, (show (1 / a) * inner ℝ (grad_psi w) (y - w) =
    inner ℝ (grad_psi w) (y - w) / a by ring),
    (show (psi y - psi w - inner ℝ (grad_psi w) (y - w)) / a =
    psi y / a - psi w / a - inner ℝ (grad_psi w) (y - w) / a by ring)]

lemma dda_proj_lipschitz_aux {d : ℕ}
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : dda_IsProxSetup nrm X psi grad_psi)
    {a : ℝ} (ha : 0 < a)
    {u v w x : EuclideanSpace ℝ (Fin d)}
    (hw : dda_IsProj X psi u a w)
    (hx : dda_IsProj X psi v a x) :
    nrm (w - x) ≤ a * dda_dualNorm nrm (u - v) := by
  have hn := hp.1
  have hfo1 := dda_proj_fo_opt hp.2.2.1 hp.2.2.2.2.1 ha hw hx.1
  have hfo2 := dda_proj_fo_opt hp.2.2.1 hp.2.2.2.2.1 ha hx hw.1
  have hsc1 := hp.2.2.2.2.2.1 w hw.1 x hx.1
  have hsc2 := hp.2.2.2.2.2.1 x hx.1 w hw.1
  have hgrad_lb : (nrm (w - x)) ^ 2 ≤ inner ℝ (grad_psi w - grad_psi x) (w - x) := by
    rw [dda_norm_sub_comm hn x w] at hsc2
    have h1 : inner ℝ (grad_psi w) (x - w) = -inner ℝ (grad_psi w) (w - x) := by
      rw [← inner_neg_right, neg_sub]
    have h2 : inner ℝ (grad_psi w - grad_psi x) (w - x) =
        inner ℝ (grad_psi w) (w - x) - inner ℝ (grad_psi x) (w - x) := inner_sub_left _ _ _
    linarith
  have hgrad_ub : inner ℝ (grad_psi w - grad_psi x) (w - x) ≤ a * inner ℝ (u - v) (x - w) := by
    have h1 : inner ℝ u (x - w) = -inner ℝ u (w - x) := by rw [← inner_neg_right, neg_sub]
    have h2 : inner ℝ (grad_psi w) (x - w) = -inner ℝ (grad_psi w) (w - x) := by
      rw [← inner_neg_right, neg_sub]
    have h3 : inner ℝ (grad_psi w - grad_psi x) (w - x) =
        inner ℝ (grad_psi w) (w - x) - inner ℝ (grad_psi x) (w - x) := inner_sub_left _ _ _
    have h4 : inner ℝ (u - v) (x - w) = inner ℝ u (x - w) - inner ℝ v (x - w) :=
      inner_sub_left _ _ _
    have h5 := mul_le_mul_of_nonneg_left (show 0 ≤ inner ℝ u (x - w) + (1 / a) * inner ℝ (grad_psi w) (x - w) +
      (inner ℝ v (w - x) + (1 / a) * inner ℝ (grad_psi x) (w - x)) by linarith) ha.le
    have hv_neg : inner ℝ v (w - x) = -inner ℝ v (x - w) := by rw [← inner_neg_right, neg_sub]
    have hmul_id : ∀ t : ℝ, a * (1 / a * t) = t := fun t => by field_simp [ha.ne']
    have h5' : 0 ≤ a * inner ℝ u (x - w) + inner ℝ (grad_psi w) (x - w) +
        a * inner ℝ v (w - x) + inner ℝ (grad_psi x) (w - x) := by
      have : a * (inner ℝ u (x - w) + 1 / a * inner ℝ (grad_psi w) (x - w) +
          (inner ℝ v (w - x) + 1 / a * inner ℝ (grad_psi x) (w - x))) =
          a * inner ℝ u (x - w) + inner ℝ (grad_psi w) (x - w) +
          a * inner ℝ v (w - x) + inner ℝ (grad_psi x) (w - x) := by
        calc _ = a * inner ℝ u (x - w) + a * (1 / a * inner ℝ (grad_psi w) (x - w)) +
              a * inner ℝ v (w - x) + a * (1 / a * inner ℝ (grad_psi x) (w - x)) := by ring
          _ = _ := by rw [hmul_id, hmul_id]
      linarith
    have h4' : a * inner ℝ (u - v) (x - w) = a * inner ℝ u (x - w) - a * inner ℝ v (x - w) := by
      rw [h4]; ring
    have hv' : a * inner ℝ v (w - x) = -(a * inner ℝ v (x - w)) := by rw [hv_neg]; ring
    linarith [h5', h4', hv', h2, h3]
  have hdual := dda_inner_le_dualNorm_mul hn (u - v) (x - w)
  rw [dda_norm_sub_comm hn x w] at hdual
  have hsq : (nrm (w - x)) ^ 2 ≤ a * dda_dualNorm nrm (u - v) * nrm (w - x) := by
    have := mul_le_mul_of_nonneg_left hdual ha.le
    linarith
  by_cases hz : nrm (w - x) = 0
  · rw [hz]
    exact mul_nonneg ha.le (dda_dualNorm_nonneg hn _)
  · have hpos : 0 < nrm (w - x) := lt_of_le_of_ne (hn.1 _) (Ne.symm hz)
    nlinarith

lemma dda_proj_exists {d : ℕ}
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : dda_IsProxSetup nrm X psi grad_psi)
    (u : EuclideanSpace ℝ (Fin d)) {a : ℝ} (ha : 0 < a) :
    ∃ w : EuclideanSpace ℝ (Fin d), dda_IsProj X psi u a w := by
  have hn := hp.1
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ X := hp.2.2.2.1
  have hpsi_nonneg : ∀ x ∈ X, 0 ≤ psi x := hp.2.2.2.2.2.2.1
  have hpsi_zero : psi 0 = 0 := hp.2.2.2.2.2.2.2
  have h0_proj : dda_IsProj X psi 0 a 0 := by
    refine ⟨h0_mem, fun y hy => ?_⟩
    simp only [inner_zero_left, zero_add, hpsi_zero, zero_div]
    exact div_nonneg (hpsi_nonneg y hy) ha.le
  have hcoercive : ∀ y ∈ X, (1 / 2 : ℝ) * (nrm y) ^ 2 ≤ psi y := by
    intro y hy
    have hq := dda_proj_quad_growth hp ha h0_proj hy
    simp only [inner_zero_left, zero_add, hpsi_zero, zero_div, zero_sub, dda_norm_neg hn] at hq
    have := mul_le_mul_of_nonneg_left hq ha.le
    field_simp [ha.ne'] at this
    linarith
  let obj : EuclideanSpace ℝ (Fin d) → ℝ := fun y => inner ℝ u y + psi y / a
  let S : Set (EuclideanSpace ℝ (Fin d)) := X ∩ { y | obj y ≤ 0 }
  have h0_S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S :=
    ⟨h0_mem, by simp [obj, hpsi_zero]⟩
  have hobj_cont : ContinuousOn obj X := by
    refine (continuous_const.inner continuous_id).continuousOn.add ?_
    refine ContinuousOn.div_const ?_ a
    intro x hx
    exact (hp.2.2.2.2.1 x hx).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S := by
    have hsub_closed : IsClosed { y ∈ X | obj y ≤ 0 } :=
      hobj_cont.preimage_isClosed_of_isClosed hp.2.1 isClosed_Iic
    simpa [S, Set.ofPred_and, Set.mem_inter_iff] using hsub_closed
  obtain ⟨c, hc, hce⟩ := dda_eucl_le_const_mul_norm hn
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2 * a * dda_dualNorm nrm u / c, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : (1 / (2 * a)) * (nrm y) ^ 2 ≤ dda_dualNorm nrm u * nrm y := by
      have hc1 := div_le_div_of_nonneg_right (hcoercive y hy.1) ha.le
      have h2 : -inner ℝ u y = inner ℝ (-u) y := by simp [inner_neg_left]
      have h3 := dda_inner_le_dualNorm_mul hn (-u) y
      have hdn : dda_dualNorm nrm (-u) = dda_dualNorm nrm u := by
        simpa using (dda_dualNorm_isNorm hn).2.2.1 (-1) u
      rw [hdn] at h3
      have h4 : obj y ≤ 0 := hy.2
      dsimp [obj] at h4
      linarith [hc1, h2, h3, h4, (show (1 / 2 * (nrm y) ^ 2) / a = (1 / (2 * a)) * (nrm y) ^ 2 by ring)]
    have hny : nrm y ≤ 2 * a * dda_dualNorm nrm u := by
      by_cases hy0 : nrm y = 0
      · rw [hy0]
        exact mul_nonneg (mul_nonneg (by norm_num) ha.le) (dda_dualNorm_nonneg hn u)
      · have hpos : 0 < nrm y := lt_of_le_of_ne (hn.1 y) (Ne.symm hy0)
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * a by linarith)
        field_simp [ha.ne'] at hmul
        nlinarith
    have hce_y := hce y
    rw [le_div_iff₀' hc]
    linarith
  have hS_comp : IsCompact S := (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩)
  obtain ⟨w, hwS, hw_min⟩ :=
    hS_comp.exists_isMinOn ⟨0, h0_S⟩ (hobj_cont.mono Set.inter_subset_left)
  refine ⟨w, hwS.1, fun y hy => ?_⟩
  by_cases hy0 : obj y ≤ 0
  · exact hw_min ⟨hy, hy0⟩
  · push Not at hy0
    exact le_trans hwS.2 hy0.le

private lemma dda_proj_unique {d : ℕ}
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : dda_IsProxSetup nrm X psi grad_psi)
    {u : EuclideanSpace ℝ (Fin d)} {a : ℝ} (ha : 0 < a)
    {w x : EuclideanSpace ℝ (Fin d)}
    (hw : dda_IsProj X psi u a w) (hx : dda_IsProj X psi u a x) : w = x := by
  have h := dda_proj_lipschitz_aux hp ha hw hx
  rw [sub_self, dda_norm_zero (dda_dualNorm_isNorm hp.1), mul_zero] at h
  have h0 : nrm (w - x) = 0 := le_antisymm h (hp.1.1 _)
  exact sub_eq_zero.mp ((hp.1.2.1 _).mp h0)

lemma dda_proj_zero {d : ℕ}
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : dda_IsProxSetup nrm X psi grad_psi)
    {a : ℝ} (ha : 0 < a)
    {w : EuclideanSpace ℝ (Fin d)} (hw : dda_IsProj X psi 0 a w) : w = 0 := by
  refine dda_proj_unique hp ha hw ⟨hp.2.2.2.1, fun y hy => ?_⟩
  simp only [inner_zero_left, zero_add, hp.2.2.2.2.2.2.2, zero_div]
  exact div_nonneg (hp.2.2.2.2.2.2.1 y hy) ha.le

/-! ### Claim 1: Lemma 4 (Lipschitz continuity of projections) -/

/-- Lemma 4 (Appendix A.3): Projection operator is alpha-Lipschitz. -/
def aux_claim_1 : Prop :=
  ∀ (d : ℕ) (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    dda_IsNorm nrm →
    Convex ℝ X →
    (∀ x ∈ X, HasGradientAt psi (grad_psi x) x) →
    (∀ x ∈ X, ∀ y ∈ X,
      psi y ≥ psi x + inner ℝ (grad_psi x) (y - x) + (1 / 2 : ℝ) * (nrm (x - y)) ^ 2) →
    ∀ (a : ℝ), 0 < a →
    ∀ (u v w x : EuclideanSpace ℝ (Fin d)),
      dda_IsProj X psi u a w →
      dda_IsProj X psi v a x →
      nrm (w - x) ≤ a * dda_dualNorm nrm (u - v)

theorem aux_prove_claim_1 : aux_claim_1 := by
  intro d nrm X psi grad_psi hn hconv hgrad hsc a ha u v w x hw hx
  have hfo1 := dda_proj_fo_opt hconv hgrad ha hw hx.1
  have hfo2 := dda_proj_fo_opt hconv hgrad ha hx hw.1
  have hsc1 := hsc w hw.1 x hx.1
  have hsc2 := hsc x hx.1 w hw.1
  have hgrad_lb : (nrm (w - x)) ^ 2 ≤ inner ℝ (grad_psi w - grad_psi x) (w - x) := by
    rw [dda_norm_sub_comm hn x w] at hsc2
    have h1 : inner ℝ (grad_psi w) (x - w) = -inner ℝ (grad_psi w) (w - x) := by
      rw [← inner_neg_right, neg_sub]
    have h2 : inner ℝ (grad_psi w - grad_psi x) (w - x) =
        inner ℝ (grad_psi w) (w - x) - inner ℝ (grad_psi x) (w - x) := inner_sub_left _ _ _
    linarith
  have hgrad_ub : inner ℝ (grad_psi w - grad_psi x) (w - x) ≤ a * inner ℝ (u - v) (x - w) := by
    have h1 : inner ℝ u (x - w) = -inner ℝ u (w - x) := by rw [← inner_neg_right, neg_sub]
    have h2 : inner ℝ (grad_psi w) (x - w) = -inner ℝ (grad_psi w) (w - x) := by
      rw [← inner_neg_right, neg_sub]
    have h3 : inner ℝ (grad_psi w - grad_psi x) (w - x) =
        inner ℝ (grad_psi w) (w - x) - inner ℝ (grad_psi x) (w - x) := inner_sub_left _ _ _
    have h4 : inner ℝ (u - v) (x - w) = inner ℝ u (x - w) - inner ℝ v (x - w) :=
      inner_sub_left _ _ _
    have h5 := mul_le_mul_of_nonneg_left
      (show 0 ≤ inner ℝ u (x - w) + (1 / a) * inner ℝ (grad_psi w) (x - w) +
        (inner ℝ v (w - x) + (1 / a) * inner ℝ (grad_psi x) (w - x)) by linarith) ha.le
    have hv_neg : inner ℝ v (w - x) = -inner ℝ v (x - w) := by rw [← inner_neg_right, neg_sub]
    have hmul_id : ∀ t : ℝ, a * (1 / a * t) = t := fun t => by field_simp [ha.ne']
    have h5' : 0 ≤ a * inner ℝ u (x - w) + inner ℝ (grad_psi w) (x - w) +
        a * inner ℝ v (w - x) + inner ℝ (grad_psi x) (w - x) := by
      have : a * (inner ℝ u (x - w) + 1 / a * inner ℝ (grad_psi w) (x - w) +
          (inner ℝ v (w - x) + 1 / a * inner ℝ (grad_psi x) (w - x))) =
          a * inner ℝ u (x - w) + inner ℝ (grad_psi w) (x - w) +
          a * inner ℝ v (w - x) + inner ℝ (grad_psi x) (w - x) := by
        calc _ = a * inner ℝ u (x - w) + a * (1 / a * inner ℝ (grad_psi w) (x - w)) +
              a * inner ℝ v (w - x) + a * (1 / a * inner ℝ (grad_psi x) (w - x)) := by ring
          _ = _ := by rw [hmul_id, hmul_id]
      linarith
    have h4' : a * inner ℝ (u - v) (x - w) = a * inner ℝ u (x - w) - a * inner ℝ v (x - w) := by
      rw [h4]; ring
    have hv' : a * inner ℝ v (w - x) = -(a * inner ℝ v (x - w)) := by rw [hv_neg]; ring
    linarith [h5', h4', hv', h2, h3]
  have hdual := dda_inner_le_dualNorm_mul hn (u - v) (x - w)
  rw [dda_norm_sub_comm hn x w] at hdual
  have hsq : (nrm (w - x)) ^ 2 ≤ a * dda_dualNorm nrm (u - v) * nrm (w - x) := by
    have := mul_le_mul_of_nonneg_left hdual ha.le
    linarith
  by_cases hz : nrm (w - x) = 0
  · rw [hz]
    exact mul_nonneg ha.le (dda_dualNorm_nonneg hn _)
  · have hpos : 0 < nrm (w - x) := lt_of_le_of_ne (hn.1 _) (Ne.symm hz)
    nlinarith

/-! ### Claim 2: Lemma 1 (FTRL / Dual Averaging linear regret bound) -/

/-- Lemma 1 (Section 5.1): Linearized regret bound for single-objective dual averaging. -/
def aux_claim_2 : Prop :=
  ∀ (d : ℕ) (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    dda_IsProxSetup nrm X psi grad_psi →
    ∀ (alpha : ℕ → ℝ), (∀ t, 0 < alpha t) → Antitone alpha →
    ∀ (g x : ℕ → EuclideanSpace ℝ (Fin d)),
      (∀ t : ℕ, dda_IsProj X psi (∑ s ∈ Finset.Ico 1 (t + 1), g s) (alpha t) (x (t + 1))) →
      ∀ (T : ℕ), 1 ≤ T →
      ∀ x_star ∈ X,
        ∑ t ∈ Finset.Icc 1 T, inner ℝ (g t) (x t - x_star) ≤
          (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * (dda_dualNorm nrm (g t)) ^ 2 +
          psi x_star / alpha T

private lemma dda_ftrl_step {d : ℕ}
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : dda_IsProxSetup nrm X psi grad_psi)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    {z g xt xnext : EuclideanSpace ℝ (Fin d)}
    (hxt : dda_IsProj X psi z a xt)
    (hxn : dda_IsProj X psi (z + g) b xnext) :
    inner ℝ g xt ≤
      (inner ℝ (z + g) xnext + psi xnext / b) - (inner ℝ z xt + psi xt / a) +
      (1 / 2 : ℝ) * a * (dda_dualNorm nrm g) ^ 2 := by
  have h1 : psi xnext / a ≤ psi xnext / b :=
    div_le_div_of_nonneg_left (hp.2.2.2.2.2.2.1 xnext hxn.1) hb hba
  have h2 := dda_proj_quad_growth hp ha hxt hxn.1
  have h3 : -inner ℝ g (xnext - xt) ≤ dda_dualNorm nrm g * nrm (xt - xnext) := by
    have heq : -inner ℝ g (xnext - xt) = inner ℝ g (xt - xnext) := by
      rw [← inner_neg_right, neg_sub]
    rw [heq]
    exact dda_inner_le_dualNorm_mul hp.1 g (xt - xnext)
  have h4 : dda_dualNorm nrm g * nrm (xt - xnext) - (1 / (2 * a)) * (nrm (xt - xnext)) ^ 2 ≤
      (1 / 2 : ℝ) * a * (dda_dualNorm nrm g) ^ 2 := by
    have hsq : 0 ≤ (a * dda_dualNorm nrm g - nrm (xt - xnext)) ^ 2 := sq_nonneg _
    have hmul := div_nonneg hsq (show (0 : ℝ) ≤ 2 * a by linarith)
    field_simp [ha.ne'] at hmul ⊢
    linarith
  have h5 : inner ℝ (z + g) xnext = inner ℝ z xnext + inner ℝ g xnext := inner_add_left z g xnext
  have h6 : inner ℝ g xnext = inner ℝ g xt + inner ℝ g (xnext - xt) := by
    rw [inner_sub_right]; ring
  linarith

theorem aux_prove_claim_2 : aux_claim_2 := by
  intro d nrm X psi grad_psi hp alpha hpos hanti g x hproj T hT x_star hx_star
  let z : ℕ → EuclideanSpace ℝ (Fin d) := fun t => ∑ s ∈ Finset.Ico 1 t, g s
  have hz1 : z 1 = 0 := by simp [z]
  have hz_step : ∀ t, 1 ≤ t → z (t + 1) = z t + g t := by
    intro t ht
    simp only [z]
    rw [show Finset.Ico 1 (t + 1) = insert t (Finset.Ico 1 t) by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    abel
  let F : ℕ → ℝ := fun t => inner ℝ (z t) (x t) + psi (x t) / alpha (t - 1)
  have htel : ∀ m : ℕ,
      ∑ t ∈ Finset.Icc 1 m, inner ℝ (g t) (x t) ≤
        (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 m, alpha (t - 1) * (dda_dualNorm nrm (g t)) ^ 2 +
        (F (m + 1) - F 1) := by
    intro m
    induction m with
    | zero => simp [F]
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hxt : dda_IsProj X psi (z (k + 1)) (alpha k) (x (k + 1)) := by
        simpa [z] using hproj k
      have hxn : dda_IsProj X psi (z (k + 1) + g (k + 1)) (alpha (k + 1)) (x (k + 2)) := by
        have := hproj (k + 1)
        rw [show ∑ s ∈ Finset.Ico 1 (k + 1 + 1), g s = z (k + 1) + g (k + 1) by
          exact hz_step (k + 1) (Nat.succ_pos k)] at this
        exact this
      have hst := dda_ftrl_step hp (hpos k) (hpos (k + 1)) (hanti (Nat.le_succ k)) hxt hxn
      have hFk : F (k + 1) = inner ℝ (z (k + 1)) (x (k + 1)) + psi (x (k + 1)) / alpha k := by
        simp [F]
      have hFk1 : F (k + 2) =
          inner ℝ (z (k + 1) + g (k + 1)) (x (k + 2)) + psi (x (k + 2)) / alpha (k + 1) := by
        simp only [F, show k + 2 - 1 = k + 1 by omega]
        rw [hz_step (k + 1) (Nat.succ_pos k)]
      simp only [Nat.add_sub_cancel]
      linarith
  have hF1 : F 1 = 0 := by
    have hx1 : x 1 = 0 := dda_proj_zero hp (hpos 0) (by simpa using hproj 0)
    simp [F, hz1, hx1, hp.2.2.2.2.2.2.2]
  have hFT1 : F (T + 1) ≤ inner ℝ (z (T + 1)) x_star + psi x_star / alpha T := by
    have h := hproj T
    exact h.2 x_star hx_star
  have hlin : ∑ t ∈ Finset.Icc 1 T, inner ℝ (g t) (x t - x_star) =
      (∑ t ∈ Finset.Icc 1 T, inner ℝ (g t) (x t)) - inner ℝ (z (T + 1)) x_star := by
    simp only [inner_sub_right, Finset.sum_sub_distrib, z, sum_inner]
    have hI : Finset.Icc 1 T = Finset.Ico 1 (T + 1) := by ext s; simp
    rw [hI]
  linarith [htel T]

-- === MODULE: M01_Lemma2.lean ===
/-- Lemma 2 (Section 5.1, printed form): uses on-X Lipschitz (L433), explicit subgradient
    dual-norm bound (L444), printed `-z̄(t)` in `y(t)` (L1196), and printed `α(t)` in the
    deviation error terms (L1269, L1275). Refuted by `d = 1, n = 2, T = 2`. -/
def claim_1 : Prop :=
  ∀ (n d : ℕ) (_hn : 1 ≤ n)
    (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    dda_IsProxSetup nrm X psi grad_psi →
    ∀ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ), 0 ≤ L →
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    (∀ i, ∀ x ∈ X, ∀ y ∈ X, |f i x - f i y| ≤ L * nrm (x - y)) →
    (∀ i, ∀ x ∈ X, ∀ v, dda_IsSubgrad (f i) x v → dda_dualNorm nrm v ≤ L) →
    ∀ (P : Matrix (Fin n) (Fin n) ℝ), dda_IsDoublyStochastic P →
    ∀ (alpha : ℕ → ℝ), (∀ t, 0 < alpha t) → Antitone alpha →
    ∀ (x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)) (y : ℕ → EuclideanSpace ℝ (Fin d)),
      dda_IsDDARun X psi f P alpha x z g →
      (∀ t, 1 ≤ t → dda_IsProj X psi (-dda_zBar z t) (alpha (t - 1)) (y t)) →
      ∀ (T : ℕ), 1 ≤ T →
      ∀ x_star ∈ X, ∀ i : Fin n,
        (∑ t ∈ Finset.Icc 1 T, (dda_avgFun f (x t i) - dda_avgFun f x_star) ≤
          (∑ t ∈ Finset.Icc 1 T, (dda_avgFun f (y t) - dda_avgFun f x_star)) +
          L * ∑ t ∈ Finset.Icc 1 T, alpha t * dda_dualNorm nrm (dda_zBar z t - z t i)) ∧
        (dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star ≤
          dda_avgFun f ((1 / (T : ℝ)) • ∑ t ∈ Finset.Icc 1 T, y t) - dda_avgFun f x_star +
          (L / (T : ℝ)) *
            ∑ t ∈ Finset.Icc 1 T, alpha t * dda_dualNorm nrm (dda_zBar z t - z t i))

lemma dda_avgFun_lip_on {n d : ℕ} (hn : 1 ≤ n)
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hlip : ∀ i, ∀ x ∈ X, ∀ y ∈ X, |f i x - f i y| ≤ L * nrm (x - y))
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) (hy : y ∈ X) :
    |dda_avgFun f x - dda_avgFun f y| ≤ L * nrm (x - y) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold dda_avgFun
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
  calc (1 / (n : ℝ)) * |∑ i : Fin n, (f i x - f i y)|
      ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |f i x - f i y| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hn_pos.le)
    _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (L * nrm (x - y)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hlip i x hx y hy)
          (one_div_nonneg.mpr hn_pos.le)
    _ = L * nrm (x - y) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        field_simp [hn_pos.ne']

lemma dda_proj_1d_clip {z a : ℝ} (ha : 0 < a) :
    dda_IsProj ({x : EuclideanSpace ℝ (Fin 1) | |x 0| ≤ 1})
      (fun x : EuclideanSpace ℝ (Fin 1) => (1 / 2 : ℝ) * (x 0) ^ 2)
      (EuclideanSpace.single 0 z) a
      (EuclideanSpace.single 0 (max (-1) (min 1 (-a * z)))) := by
  let w0 : ℝ := max (-1) (min 1 (-a * z))
  have hw0_abs : |w0| ≤ 1 := by
    rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_left _ _)
  refine ⟨by change |(EuclideanSpace.single 0 w0 : EuclideanSpace ℝ (Fin 1)) 0| ≤ 1; simpa using hw0_abs,
    fun y hy => ?_⟩
  have hy_abs : -1 ≤ y 0 ∧ y 0 ≤ 1 := abs_le.mp hy
  have hi_w : inner ℝ (EuclideanSpace.single 0 z : EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single 0 w0) = z * w0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hi_y : inner ℝ (EuclideanSpace.single 0 z : EuclideanSpace ℝ (Fin 1)) y = z * y 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hsw : (EuclideanSpace.single 0 w0 : EuclideanSpace ℝ (Fin 1)) 0 = w0 := by simp
  dsimp only
  rw [hi_w, hi_y, hsw]
  have hkey : 0 ≤ (y 0 - w0) * (z + w0 / a) := by
    by_cases h1 : -a * z ≤ -1
    · have hw : w0 = -1 := by
        dsimp [w0]; rw [min_eq_right (by linarith), max_eq_left h1]
      rw [hw]
      have hz : z + (-1) / a ≥ 0 := by
        have h' : 1 / a ≤ z := by rw [div_le_iff₀ ha]; linarith
        rw [neg_div]
        linarith
      exact mul_nonneg (by linarith [hy_abs.1]) hz
    · push Not at h1
      by_cases h2 : 1 ≤ -a * z
      · have hw : w0 = 1 := by
          dsimp [w0]; rw [min_eq_left h2, max_eq_right (by norm_num)]
        rw [hw]
        have hz : z + 1 / a ≤ 0 := by
          have h' : 1 / a ≤ -z := by rw [div_le_iff₀ ha]; linarith
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hy_abs.2]) hz
      · push Not at h2
        have hw : w0 = -a * z := by
          dsimp [w0]; rw [min_eq_right h2.le, max_eq_right h1.le]
        rw [hw]
        have : z + -a * z / a = 0 := by field_simp [ha.ne']; ring
        rw [this, mul_zero]
  have hquad : (z * y 0 + (1 / 2 : ℝ) * (y 0) ^ 2 / a) -
      (z * w0 + (1 / 2 : ℝ) * w0 ^ 2 / a) =
      (y 0 - w0) * (z + w0 / a) + (y 0 - w0) ^ 2 / (2 * a) := by
    field_simp [ha.ne']; ring
  have hsq : 0 ≤ (y 0 - w0) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by positivity)
  linarith

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let nrm : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => ‖x‖
  let X : Set (EuclideanSpace ℝ (Fin 1)) := { x | |x 0| ≤ 1 }
  let psi : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (1 / 2 : ℝ) * (x 0) ^ 2
  let grad_psi : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x => x
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x =>
    if i = 0 then 2 * x 0 else -(x 0)
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let alpha : ℕ → ℝ := fun t => if t ≤ 1 then 1 else 1 / 100
  let g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ i =>
    if i = 0 then EuclideanSpace.single 0 2 else EuclideanSpace.single 0 (-1)
  let z : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun t i =>
    if i = 0 then EuclideanSpace.single 0 (2 * ((t - 1 : ℕ) : ℝ))
    else EuclideanSpace.single 0 (-((t - 1 : ℕ) : ℝ))
  let x : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun t i =>
    EuclideanSpace.single 0 (max (-1) (min 1 (-(alpha (t - 1)) * (z t i) 0)))
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun t =>
    EuclideanSpace.single 0 (max (-1) (min 1 (alpha (t - 1) * (dda_zBar z t) 0)))
  have hnorm : dda_IsNorm nrm := ⟨norm_nonneg, fun _ => norm_eq_zero,
    fun c v => by simp [nrm, norm_smul, Real.norm_eq_abs], norm_add_le⟩
  have hdual_eq : ∀ v : EuclideanSpace ℝ (Fin 1), dda_dualNorm nrm v = |v 0| := by
    intro v; refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, 0, by simp [nrm], by simp⟩ ?_
      rintro r ⟨u, hu, rfl⟩
      have hnrm_u : |u 0| ≤ 1 := by
        simpa [nrm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs] using hu
      have hin : inner ℝ v u = v 0 * u 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, mul_comm]
      rw [hin]; have := abs_le.mp hnrm_u
      rcases le_total 0 (v 0) with hv | hv <;> [rw [abs_of_nonneg hv]; rw [abs_of_nonpos hv]] <;> nlinarith
    · let sgn : ℝ := if 0 ≤ v 0 then 1 else -1
      let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 sgn
      have hu : nrm u ≤ 1 := by
        simp only [nrm, u, EuclideanSpace.norm_eq, Fin.sum_univ_one,
          Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
        simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, sgn]
        split_ifs <;> norm_num
      have hin : inner ℝ v u = |v 0| := by
        simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, sgn]
        split_ifs with hv <;> [exact (abs_of_nonneg hv).symm; exact (abs_of_neg (lt_of_not_ge hv)).symm]
      rw [← hin]
      have hcs := dda_inner_le_dualNorm_mul hnorm v u
      have hnn := dda_dualNorm_nonneg hnorm v
      nlinarith
  have hgrad_all : ∀ v : EuclideanSpace ℝ (Fin 1), HasGradientAt psi v v := by
    intro v
    have hsq : HasGradientAt (fun u : EuclideanSpace ℝ (Fin 1) => (1 / 2 : ℝ) * ‖u‖ ^ 2) v v := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((hasFDerivAt_id v).norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv (by
        ext w; simp [innerSL_apply_apply])
    have heq : psi = fun u : EuclideanSpace ℝ (Fin 1) => (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      funext u
      simp only [psi, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (sq_nonneg _)]
    rwa [heq]
  have hprox : dda_IsProxSetup nrm X psi grad_psi := by
    refine ⟨hnorm, ?_, ?_, ?_, fun v _ => hgrad_all v, ?_, ?_, ?_⟩
    · have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 1) => |v 0|) :=
        (EuclideanSpace.proj (0 : Fin 1) |>.continuous).abs
      exact isClosed_Iic.preimage hcont
    · intro a ha b hb s t hs ht hst
      change |s * a 0 + t * b 0| ≤ 1
      have ha' : -1 ≤ a 0 ∧ a 0 ≤ 1 := abs_le.mp ha
      have hb' : -1 ≤ b 0 ∧ b 0 ≤ 1 := abs_le.mp hb
      rw [abs_le]; constructor <;> nlinarith
    · simp [X]
    · intro a _ b _
      have heq : nrm (a - b) ^ 2 = (a 0 - b 0) ^ 2 := by
        simp only [nrm, EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply,
          Real.norm_eq_abs, sq_abs]
        rw [Real.sq_sqrt (sq_nonneg _)]
      have hin : inner ℝ a (b - a) = a 0 * (b 0 - a 0) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, mul_comm]
      simp only [psi, grad_psi, heq, hin]; linarith [sq_nonneg (a 0 - b 0)]
    · intro a _; simp only [psi]; positivity
    · simp [psi]
  have hconv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) := by
    intro i; fin_cases i
    · refine ⟨convex_univ, fun a _ b _ s t _ _ _ => ?_⟩
      change 2 * (s * a 0 + t * b 0) ≤ s * (2 * a 0) + t * (2 * b 0); linarith
    · refine ⟨convex_univ, fun a _ b _ s t _ _ _ => ?_⟩
      change -(s * a 0 + t * b 0) ≤ s * (-a 0) + t * (-b 0); linarith
  have hlip : ∀ i : Fin 2, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ 2 * nrm (a - b) := by
    intro i a _ b _
    have hnrm_eq : nrm (a - b) = |a 0 - b 0| := by
      simp only [nrm, EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rw [hnrm_eq]; fin_cases i
    · change |2 * a 0 - 2 * b 0| ≤ 2 * |a 0 - b 0|
      rw [show 2 * a 0 - 2 * b 0 = 2 * (a 0 - b 0) by ring, abs_mul]; norm_num
    · change |-a 0 - -b 0| ≤ 2 * |a 0 - b 0|
      rw [show -a 0 - -b 0 = -(a 0 - b 0) by ring, abs_neg]; linarith [abs_nonneg (a 0 - b 0)]
  have hsg_bound : ∀ i : Fin 2, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ 2 := by
    intro i a _ v hsg
    rw [hdual_eq]
    have h1 := hsg (a + EuclideanSpace.single 0 1)
    have h2 := hsg (a + EuclideanSpace.single 0 (-1))
    have hin1 : inner ℝ v (a + EuclideanSpace.single 0 1 - a) = v 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hin2 : inner ℝ v (a + EuclideanSpace.single 0 (-1) - a) = -v 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hin1] at h1; rw [hin2] at h2
    fin_cases i
    · change 2 * (a 0 + 1) ≥ 2 * a 0 + v 0 at h1
      change 2 * (a 0 + (-1)) ≥ 2 * a 0 + -v 0 at h2
      rw [abs_le]; constructor <;> linarith
    · change -(a 0 + 1) ≥ -a 0 + v 0 at h1
      change -(a 0 + (-1)) ≥ -a 0 + -v 0 at h2
      rw [abs_le]; constructor <;> linarith
  have hP : dda_IsDoublyStochastic P :=
    ⟨fun i j => by simp [P, Matrix.one_apply]; split_ifs <;> norm_num,
     fun i => by simp [P, Matrix.one_apply],
     fun j => by simp [P, Matrix.one_apply]⟩
  have ha_pos : ∀ t, 0 < alpha t := fun t => by dsimp [alpha]; split_ifs <;> norm_num
  have ha_anti : Antitone alpha := fun a b hab => by
    dsimp [alpha]; split_ifs <;> linarith
  have hz_eq : ∀ t i, z t i = EuclideanSpace.single 0 ((z t i) 0) := by
    intro t i; ext j; fin_cases j; simp
  have hrun : dda_IsDDARun X psi f P alpha x z g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; ext j; fin_cases j; fin_cases i <;> simp [z]
    · intro t _ i y'
      fin_cases i
      · simp [f, g, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; linarith
      · simp [f, g, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    · intro t ht i; ext j; fin_cases j; fin_cases i
      · simp [z, g, P, Matrix.one_apply, Fin.sum_univ_two, EuclideanSpace.single]
        have : ((t : ℕ) : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : t = (t - 1) + 1)
        rw [this]; ring
      · simp [z, g, P, Matrix.one_apply, Fin.sum_univ_two, EuclideanSpace.single]
        have : ((t : ℕ) : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : t = (t - 1) + 1)
        rw [this]; ring
    · intro t _ i
      have hpr := dda_proj_1d_clip (z := (z t i) 0) (ha_pos (t - 1))
      rwa [← hz_eq t i] at hpr
  have hy_proj : ∀ t, 1 ≤ t → dda_IsProj X psi (-dda_zBar z t) (alpha (t - 1)) (y t) := by
    intro t _
    have hzb : -dda_zBar z t = EuclideanSpace.single 0 (-(dda_zBar z t) 0) := by
      ext j; fin_cases j; simp
    have hpr := dda_proj_1d_clip (z := -(dda_zBar z t) 0) (ha_pos (t - 1))
    rw [← hzb] at hpr
    have hneg : -(alpha (t - 1)) * -(dda_zBar z t) 0 = alpha (t - 1) * (dda_zBar z t) 0 := by ring
    rwa [hneg] at hpr
  have hbad := (h 2 1 (by norm_num) nrm X psi grad_psi hprox f 2 (by norm_num) hconv hlip hsg_bound
    P hP alpha ha_pos ha_anti x z g y hrun hy_proj 2 (by norm_num) 0 (by simp [X]) 1).1
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc2, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)] at hbad
  simp only [dda_avgFun, dda_zBar, f, x, y, z, alpha, hdual_eq, Fin.sum_univ_two,
    PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
    show ¬((2 : ℕ) ≤ 1) by decide] at hbad
  norm_num at hbad

-- === MODULE: M01_Part.lean ===
lemma dda_avgFun_lip {n d : ℕ} (hn : 1 ≤ n)
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hlip : ∀ i x y, |f i x - f i y| ≤ L * nrm (x - y))
    (x y : EuclideanSpace ℝ (Fin d)) :
    |dda_avgFun f x - dda_avgFun f y| ≤ L * nrm (x - y) :=
  dda_avgFun_lip_on hn (X := Set.univ) (fun i a _ b _ => hlip i a b) (Set.mem_univ x) (Set.mem_univ y)

lemma dda_avgFun_convex {n d : ℕ} (hn : 1 ≤ n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (dda_avgFun f) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold dda_avgFun
  have hsum : ∑ i : Fin n, f i (a • x + b • y) ≤
      ∑ i : Fin n, (a * f i x + b * f i y) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact (hconv i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  calc (1 / (n : ℝ)) * ∑ i : Fin n, f i (a • x + b • y)
      ≤ (1 / (n : ℝ)) * (a * ∑ i : Fin n, f i x + b * ∑ i : Fin n, f i y) :=
        mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hn_pos.le)
    _ = a * ((1 / (n : ℝ)) * ∑ i : Fin n, f i x) + b * ((1 / (n : ℝ)) * ∑ i : Fin n, f i y) := by
        ring

/-! ### Claim 4: Theorem 1 (Basic convergence result / Master theorem) -/

/-- Theorem 1 (Section 3.1): Basic convergence bound decomposing optimization and network error. -/
def aux_claim_4 : Prop :=
  ∀ (n d : ℕ) (_hn : 1 ≤ n)
    (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    dda_IsProxSetup nrm X psi grad_psi →
    ∀ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ), 0 ≤ L →
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    (∀ i x y, |f i x - f i y| ≤ L * nrm (x - y)) →
    ∀ (P : Matrix (Fin n) (Fin n) ℝ), dda_IsDoublyStochastic P →
    ∀ (alpha : ℕ → ℝ), (∀ t, 0 < alpha t) → Antitone alpha →
    ∀ (x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)),
      dda_IsDDARun X psi f P alpha x z g →
      ∀ (T : ℕ), 1 ≤ T →
      ∀ x_star ∈ X, ∀ i : Fin n,
        dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star ≤
          psi x_star / ((T : ℝ) * alpha T) +
          (L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
          (2 * L / ((n : ℝ) * (T : ℝ))) *
            ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
              alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) +
          (L / (T : ℝ)) *
            ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i)

private lemma dda_zBar_step {n d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : dda_IsDoublyStochastic P)
    {alpha : ℕ → ℝ}
    {x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hrun : dda_IsDDARun X psi f P alpha x z g)
    {t : ℕ} (ht : 1 ≤ t) :
    dda_zBar z (t + 1) = dda_zBar z t + (1 / (n : ℝ)) • ∑ j : Fin n, g t j := by
  unfold dda_zBar
  have hsum : ∑ i : Fin n, z (t + 1) i =
      (∑ j : Fin n, z t j) + ∑ j : Fin n, g t j := by
    calc ∑ i : Fin n, z (t + 1) i
        = ∑ i : Fin n, ((∑ j : Fin n, P i j • z t j) + g t i) :=
          Finset.sum_congr rfl fun i _ => hrun.2.2.1 t ht i
      _ = (∑ i : Fin n, ∑ j : Fin n, P i j • z t j) + ∑ i : Fin n, g t i :=
          Finset.sum_add_distrib
      _ = (∑ j : Fin n, ∑ i : Fin n, P i j • z t j) + ∑ i : Fin n, g t i := by
          rw [Finset.sum_comm]
      _ = (∑ j : Fin n, (∑ i : Fin n, P i j) • z t j) + ∑ i : Fin n, g t i := by
          congr 1; exact Finset.sum_congr rfl fun j _ => (Finset.sum_smul).symm
      _ = (∑ j : Fin n, z t j) + ∑ i : Fin n, g t i := by
          congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hP.2.2 j, one_smul]
  rw [hsum, smul_add]

lemma dda_zBar_eq_sum {n d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : dda_IsDoublyStochastic P)
    {alpha : ℕ → ℝ}
    {x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hrun : dda_IsDDARun X psi f P alpha x z g)
    {t : ℕ} (ht : 1 ≤ t) :
    dda_zBar z t = ∑ s ∈ Finset.Ico 1 t, (1 / (n : ℝ)) • ∑ j : Fin n, g s j := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simp [dda_zBar, hrun.1]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      rw [dda_zBar_step hP hrun hk1, ih hk1]
      rw [show Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) by
        ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      abel

private lemma dda_running_sum_y_bound {n d : ℕ} (hn : 1 ≤ n)
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : dda_IsProxSetup nrm X psi grad_psi)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ L * nrm (a - b))
    (hsg : ∀ i, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ L)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : dda_IsDoublyStochastic P)
    {alpha : ℕ → ℝ} (hpos : ∀ t, 0 < alpha t) (hanti : Antitone alpha)
    {x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hrun : dda_IsDDARun X psi f P alpha x z g)
    (hy : ∀ t, 1 ≤ t → dda_IsProj X psi (dda_zBar z t) (alpha (t - 1)) (y t))
    {T : ℕ} (hT : 1 ≤ T)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ X) :
    ∑ t ∈ Finset.Icc 1 T, (dda_avgFun f (y t) - dda_avgFun f x_star) ≤
      psi x_star / alpha T +
      (L ^ 2 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
      (2 * L / (n : ℝ)) *
        ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
          alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdnorm := dda_dualNorm_isNorm hp.1
  let gbar : ℕ → EuclideanSpace ℝ (Fin d) := fun s => (1 / (n : ℝ)) • ∑ j : Fin n, g s j
  have hg_norm : ∀ s, 1 ≤ s → ∀ j : Fin n, dda_dualNorm nrm (g s j) ≤ L :=
    fun s hs j => hsg j (x s j) (hrun.2.2.2 s hs j).1 (g s j) (hrun.2.1 s hs j)
  have hgbar_norm : ∀ s, 1 ≤ s → dda_dualNorm nrm (gbar s) ≤ L := by
    intro s hs
    calc dda_dualNorm nrm (gbar s)
        = (1 / (n : ℝ)) * dda_dualNorm nrm (∑ j : Fin n, g s j) := by
          simp only [gbar, hdnorm.2.2.1, abs_of_pos (one_div_pos.mpr hn_pos)]
      _ ≤ (1 / (n : ℝ)) * ∑ j : Fin n, dda_dualNorm nrm (g s j) :=
          mul_le_mul_of_nonneg_left (dda_norm_sum_le hdnorm _ _) (one_div_nonneg.mpr hn_pos.le)
      _ ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, L :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hg_norm s hs j)
            (one_div_nonneg.mpr hn_pos.le)
      _ = L := by
          simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn_pos.ne']
  have hproj_gbar : ∀ t : ℕ, dda_IsProj X psi (∑ s ∈ Finset.Ico 1 (t + 1), gbar s) (alpha t) (y (t + 1)) := by
    intro t
    have h := hy (t + 1) (Nat.succ_pos t)
    have hz_eq := dda_zBar_eq_sum hP hrun (Nat.succ_pos t)
    simp only [Nat.add_sub_cancel] at h
    rw [hz_eq] at h
    exact h
  have hftrl := aux_prove_claim_2 d nrm X psi grad_psi hp alpha hpos hanti gbar y hproj_gbar T hT x_star hx_star
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      dda_avgFun f (y t) - dda_avgFun f x_star ≤
        inner ℝ (gbar t) (y t - x_star) +
        (2 * L / (n : ℝ)) * ∑ j : Fin n,
          alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hj_bound : ∀ j : Fin n,
        f j (y t) - f j x_star ≤
          inner ℝ (g t j) (y t - x_star) +
          2 * L * (alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j)) := by
      intro j
      have h1 : f j (y t) - f j (x t j) ≤ L * nrm (y t - x t j) :=
        (abs_le.mp (hlip j (y t) (hy t ht1).1 (x t j) (hrun.2.2.2 t ht1 j).1)).2
      have h2 : f j (x t j) - f j x_star ≤ inner ℝ (g t j) (x t j - x_star) := by
        have hs := hrun.2.1 t ht1 j x_star
        have : x_star - x t j = -(x t j - x_star) := by abel
        rw [this, inner_neg_right] at hs
        linarith
      have h3 : inner ℝ (g t j) (x t j - x_star) =
          inner ℝ (g t j) (y t - x_star) + inner ℝ (g t j) (x t j - y t) := by
        have : x t j - x_star = (y t - x_star) + (x t j - y t) := by abel
        rw [this, inner_add_right]
      have h4 : inner ℝ (g t j) (x t j - y t) ≤ L * nrm (y t - x t j) := by
        calc inner ℝ (g t j) (x t j - y t)
            ≤ dda_dualNorm nrm (g t j) * nrm (x t j - y t) :=
              dda_inner_le_dualNorm_mul hp.1 _ _
          _ ≤ L * nrm (x t j - y t) :=
              mul_le_mul_of_nonneg_right (hg_norm t ht1 j) (hp.1.1 _)
          _ = L * nrm (y t - x t j) := by rw [dda_norm_sub_comm hp.1]
      have h5 : nrm (y t - x t j) ≤ alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) :=
        dda_proj_lipschitz_aux hp (hpos (t - 1)) (hy t ht1) (hrun.2.2.2 t ht1 j)
      have h6 := mul_le_mul_of_nonneg_left h5 hL
      linarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj_bound j
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hg_eq : (1 / (n : ℝ)) * ∑ j : Fin n, inner ℝ (g t j) (y t - x_star) =
        inner ℝ (gbar t) (y t - x_star) := by
      simp only [gbar, real_inner_smul_left, sum_inner]
    have hmul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hn_pos.le)
    simp only [dda_avgFun]
    rw [mul_sub, mul_add, hg_eq] at hmul
    linarith [hmul, (show (1 / (n : ℝ)) * (2 * L * ∑ j : Fin n,
      alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j)) =
      (2 * L / (n : ℝ)) * ∑ j : Fin n,
        alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) by ring)]
  have hsum_step := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_step
  have hsq_term : (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 T,
      alpha (t - 1) * (dda_dualNorm nrm (gbar t)) ^ 2 ≤
      (L ^ 2 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) := by
    have hs : ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * (dda_dualNorm nrm (gbar t)) ^ 2 ≤
        ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * L ^ 2 := by
      refine Finset.sum_le_sum fun t ht => ?_
      apply mul_le_mul_of_nonneg_left _ (hpos (t - 1)).le
      have h1 := hgbar_norm t (Finset.mem_Icc.mp ht).1
      have h2 := dda_dualNorm_nonneg hp.1 (gbar t)
      nlinarith
    rw [← Finset.sum_mul] at hs
    linarith
  linarith

lemma dda_thm1_onX {n d : ℕ} (hn : 1 ≤ n)
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : dda_IsProxSetup nrm X psi grad_psi)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hlip : ∀ i, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ L * nrm (a - b))
    (hsg : ∀ i, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ L)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : dda_IsDoublyStochastic P)
    {alpha : ℕ → ℝ} (hpos : ∀ t, 0 < alpha t) (hanti : Antitone alpha)
    {x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hrun : dda_IsDDARun X psi f P alpha x z g)
    {T : ℕ} (hT : 1 ≤ T)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ X) (i : Fin n) :
    dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star ≤
      psi x_star / ((T : ℝ) * alpha T) +
      (L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
      (2 * L / ((n : ℝ) * (T : ℝ))) *
        ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
          alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) +
      (L / (T : ℝ)) *
        ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hex_y : ∀ t, ∃ w, dda_IsProj X psi (dda_zBar z t) (alpha (t - 1)) w :=
    fun t => dda_proj_exists hp (dda_zBar z t) (hpos (t - 1))
  let y : ℕ → EuclideanSpace ℝ (Fin d) := fun t => Classical.choose (hex_y t)
  have hy : ∀ t, 1 ≤ t → dda_IsProj X psi (dda_zBar z t) (alpha (t - 1)) (y t) :=
    fun t _ => Classical.choose_spec (hex_y t)
  have hy_bound := dda_running_sum_y_bound hn hp hL hlip hsg hP hpos hanti hrun hy hT hx_star
  have htr : ∑ t ∈ Finset.Icc 1 T, (dda_avgFun f (x t i) - dda_avgFun f x_star) ≤
      (∑ t ∈ Finset.Icc 1 T, (dda_avgFun f (y t) - dda_avgFun f x_star)) +
      L * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i) := by
    have hstep : ∀ t ∈ Finset.Icc 1 T,
        dda_avgFun f (x t i) - dda_avgFun f x_star ≤
          (dda_avgFun f (y t) - dda_avgFun f x_star) +
          L * (alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i)) := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hdist := dda_proj_lipschitz_aux hp (hpos (t - 1)) (hrun.2.2.2 t ht1 i) (hy t ht1)
      rw [dda_norm_sub_comm (dda_dualNorm_isNorm hp.1) (z t i) (dda_zBar z t)] at hdist
      have h1 := (abs_le.mp (dda_avgFun_lip_on hn hlip (hrun.2.2.2 t ht1 i).1 (hy t ht1).1)).2
      have h2 := mul_le_mul_of_nonneg_left hdist hL
      linarith
    calc ∑ t ∈ Finset.Icc 1 T, (dda_avgFun f (x t i) - dda_avgFun f x_star)
        ≤ ∑ t ∈ Finset.Icc 1 T, ((dda_avgFun f (y t) - dda_avgFun f x_star) +
            L * (alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i))) :=
          Finset.sum_le_sum hstep
      _ = (∑ t ∈ Finset.Icc 1 T, (dda_avgFun f (y t) - dda_avgFun f x_star)) +
          L * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_x : ∑ t ∈ Finset.Icc 1 T, (dda_avgFun f (x t i) - dda_avgFun f x_star) ≤
      psi x_star / alpha T +
      (L ^ 2 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
      (2 * L / (n : ℝ)) *
        ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
          alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) +
      L * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i) := by
    linarith
  have hjensen : dda_avgFun f (dda_runAvg x T i) ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, dda_avgFun f (x t i) := by
    have hcv := dda_avgFun_convex hn hconv
    have hcard : (Finset.Icc 1 T).card = T := by simp
    have hj := hcv.map_sum_le (t := Finset.Icc 1 T)
      (w := fun _ => (1 / (T : ℝ)))
      (p := fun t => x t i)
      (fun _ _ => one_div_nonneg.mpr hT_pos.le)
      (by simp [Finset.sum_const, hcard, nsmul_eq_mul, hT_pos.ne'])
      (fun _ _ => Set.mem_univ _)
    simpa [dda_runAvg, Finset.smul_sum, Finset.mul_sum] using hj
  have hdiv : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (dda_avgFun f (x t i) - dda_avgFun f x_star) =
      (1 / (T : ℝ)) * (∑ t ∈ Finset.Icc 1 T, dda_avgFun f (x t i)) - dda_avgFun f x_star := by
    have hcard : (Finset.Icc 1 T).card = T := by simp
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp [hT_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hsum_x (one_div_nonneg.mpr hT_pos.le)
  rw [hdiv] at hmul
  have hfinal_eq :
      (1 / (T : ℝ)) * (psi x_star / alpha T +
        (L ^ 2 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
        (2 * L / (n : ℝ)) *
          ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
            alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) +
        L * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i)) =
      psi x_star / ((T : ℝ) * alpha T) +
      (L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
      (2 * L / ((n : ℝ) * (T : ℝ))) *
        ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
          alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) +
      (L / (T : ℝ)) *
        ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i) := by
    ring
  linarith

theorem aux_prove_claim_4 : aux_claim_4 := by
  intro n d hn nrm X psi grad_psi hp f L hL hconv hlip P hP alpha hpos hanti x z g hrun T hT x_star hx_star i
  exact dda_thm1_onX hn hp hL hconv (fun j a _ b _ => hlip j a b)
    (fun j _ _ v hsg => dda_subgrad_dualNorm_le hp.1 hL (hlip j) hsg)
    hP hpos hanti hrun hT hx_star i

/-! ### Claim 15: Proposition 2 (Appendix D, composite objectives / linear RDA) -/

/-- Composite projection operator minimizer predicate. -/
def dda_IsCompProj {d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi phi : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℕ) (z : EuclideanSpace ℝ (Fin d)) (a : ℝ) (w : EuclideanSpace ℝ (Fin d)) : Prop :=
  w ∈ X ∧ ∀ y ∈ X, inner ℝ z w + (t : ℝ) * phi w + psi w / a ≤
    inner ℝ z y + (t : ℝ) * phi y + psi y / a

/-- Proposition 2 (Appendix D): Printed statement omits phi(0) = 0. -/
def claim_9 : Prop :=
  ∀ (d : ℕ) (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi phi : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    dda_IsProxSetup nrm X psi grad_psi →
    Continuous phi →
    ConvexOn ℝ Set.univ phi →
    (∀ x, 0 ≤ phi x) →
    ∀ (alpha : ℕ → ℝ), (∀ t, 0 < alpha t) → Antitone alpha →
    ∀ (g x : ℕ → EuclideanSpace ℝ (Fin d)),
      (∀ t : ℕ, dda_IsCompProj X psi phi t (∑ _s ∈ Finset.Ico 1 (t + 1), g t) (alpha t) (x (t + 1))) →
      ∀ (T : ℕ), 1 ≤ T →
      ∀ x_star ∈ X,
        ∑ t ∈ Finset.Icc 1 T, (inner ℝ (g t) (x t - x_star) + phi (x t) - phi x_star) ≤
          psi x_star / alpha T +
          (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * (dda_dualNorm nrm (g t)) ^ 2

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  let nrm : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => ‖x‖
  let X : Set (EuclideanSpace ℝ (Fin 1)) := { x | 0 ≤ x 0 ∧ x 0 ≤ 1 }
  let psi : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (1 / 2 : ℝ) * (x 0) ^ 2
  let grad_psi : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x => x
  let phi : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (1 - x 0) ^ 2
  let alpha : ℕ → ℝ := fun _ => 10
  let g : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ => 0
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun t =>
    if t ≤ 1 then 0 else EuclideanSpace.single 0 (20 * ((t - 1 : ℕ) : ℝ) / (20 * ((t - 1 : ℕ) : ℝ) + 1))
  let x_star : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hnorm : dda_IsNorm nrm := ⟨norm_nonneg, fun _ => norm_eq_zero,
    fun c v => by simp [nrm, norm_smul, Real.norm_eq_abs], norm_add_le⟩
  have hgrad_all : ∀ v : EuclideanSpace ℝ (Fin 1), HasGradientAt psi v v := by
    intro v
    have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) => (1 / 2 : ℝ) * ‖y‖ ^ 2) v v := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((hasFDerivAt_id v).norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv (by
        ext w
        simp [innerSL_apply_apply])
    have heq : psi = fun y : EuclideanSpace ℝ (Fin 1) => (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
      funext y
      simp only [psi, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (sq_nonneg _)]
    rwa [heq]
  have hprox : dda_IsProxSetup nrm X psi grad_psi := by
    refine ⟨hnorm, ?_, ?_, ?_, fun v _ => hgrad_all v, ?_, ?_, ?_⟩
    · have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
        EuclideanSpace.proj (0 : Fin 1) |>.continuous
      exact (isClosed_Ici.preimage hcont).inter (isClosed_Iic.preimage hcont)
    · intro a ha b hb s t hs ht hst
      constructor
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [ha.1, hb.1]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [ha.2, hb.2]
    · simp [X]
    · intro a _ b _
      have heq : nrm (a - b) ^ 2 = (a 0 - b 0) ^ 2 := by
        simp only [nrm, EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        rw [Real.sq_sqrt (sq_nonneg _)]
      have hinner : inner ℝ (grad_psi a) (b - a) = a 0 * (b 0 - a 0) := by
        simp [grad_psi, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        ring
      rw [heq, hinner]
      simp only [psi]
      linarith [sq_nonneg (a 0 - b 0)]
    · intro a _
      simp only [psi]; positivity
    · simp [psi]
  have hphi_cont : Continuous phi := by
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
      EuclideanSpace.proj (0 : Fin 1) |>.continuous
    exact (continuous_const.sub hcont).pow 2
  have hphi_conv : ConvexOn ℝ Set.univ phi := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    simp only [phi, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hlin : 1 - (s * a 0 + t * b 0) = s * (1 - a 0) + t * (1 - b 0) := by linarith
    rw [hlin]
    have := mul_nonneg (mul_nonneg hs ht) (sq_nonneg ((1 - a 0) - (1 - b 0)))
    nlinarith
  have hproj : ∀ t : ℕ, dda_IsCompProj X psi phi t (∑ s ∈ Finset.Ico 1 (t + 1), g s) (alpha t) (x (t + 1)) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      refine ⟨by simp [x, X], fun y _ => ?_⟩
      simp only [g, x, Finset.sum_const_zero, inner_zero_left, zero_add, Nat.cast_zero, zero_mul,
        psi, alpha, le_refl, ↓reduceIte, PiLp.zero_apply, zero_pow (by norm_num : 2 ≠ 0), zero_div,
        mul_zero]
      positivity
    · have hnot : ¬ (t + 1 ≤ 1) := by omega
      have hden_pos : (0 : ℝ) < 20 * (t : ℝ) + 1 := by positivity
      have hs0 : ∀ r : ℝ, (EuclideanSpace.single (0 : Fin 1) r) 0 = r := by
        intro r; simp [EuclideanSpace.single, Pi.single_apply]
      refine ⟨?_, fun y _ => ?_⟩
      · simp only [x, hnot, ↓reduceIte, Nat.add_sub_cancel, X, Set.mem_ofPred_eq, hs0]
        constructor
        · positivity
        · rw [div_le_one hden_pos]; linarith
      · simp only [g, x, hnot, ↓reduceIte, Nat.add_sub_cancel, Finset.sum_const_zero,
          inner_zero_left, zero_add, psi, phi, alpha, hs0]
        have hdiff : (t : ℝ) * (1 - y 0) ^ 2 + 1 / 2 * y 0 ^ 2 / 10 -
            ((t : ℝ) * (1 - 20 * (t : ℝ) / (20 * (t : ℝ) + 1)) ^ 2 +
              1 / 2 * (20 * (t : ℝ) / (20 * (t : ℝ) + 1)) ^ 2 / 10) =
            (20 * (t : ℝ) + 1) / 20 * (y 0 - 20 * (t : ℝ) / (20 * (t : ℝ) + 1)) ^ 2 := by
          field_simp [hden_pos.ne']; ring
        have hnn : 0 ≤ (20 * (t : ℝ) + 1) / 20 * (y 0 - 20 * (t : ℝ) / (20 * (t : ℝ) + 1)) ^ 2 := by
          positivity
        linarith
  have hres := h 1 nrm X psi phi grad_psi hprox hphi_cont hphi_conv (fun _ => sq_nonneg _)
    alpha (fun _ => by norm_num [alpha]) (fun _ _ _ => le_rfl) g x hproj 1 le_rfl x_star
    (by simp [X, x_star, EuclideanSpace.single])
  simp only [Finset.Icc_self, Finset.sum_singleton, g, x, x_star, phi, psi, alpha,
    inner_zero_left, zero_add, le_refl, ↓reduceIte, PiLp.zero_apply, sub_zero, one_pow,
    EuclideanSpace.single, Pi.single_apply, zero_pow (by norm_num : 2 ≠ 0),
    (dda_dualNorm_isNorm hnorm).2.1 0 |>.mpr rfl, mul_zero, add_zero] at hres
  norm_num at hres

/-! ### Stage B: Spectral mixing, Theorem 2, Laplacian, Corollary 1 (a)(b)(d), Proposition 1 -/

/-! #### General spectral helpers for symmetric matrices -/

private lemma dda_eucl_sum_sq_eq_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (v i) ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ => by simp [Real.norm_eq_abs, sq_abs]

lemma dda_exists_orth_in_span2 {n : ℕ}
    (u b1 b2 : EuclideanSpace ℝ (Fin n))
    (hb1 : ‖b1‖ = 1) (hb2 : ‖b2‖ = 1) (h12 : inner ℝ b1 b2 = 0) :
    ∃ (c1 c2 : ℝ), inner ℝ u (c1 • b1 + c2 • b2) = 0 ∧
      0 < ∑ i : Fin n, ((c1 • b1 + c2 • b2) i) ^ 2 := by
  let a1 := inner ℝ u b1
  let a2 := inner ℝ u b2
  by_cases h : a1 = 0 ∧ a2 = 0
  · refine ⟨1, 0, by simp [a1, h.1], ?_⟩
    rw [dda_eucl_sum_sq_eq_norm_sq]; simp [hb1]
  · refine ⟨a2, -a1,
      by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; dsimp [a1, a2]; ring, ?_⟩
    rw [dda_eucl_sum_sq_eq_norm_sq, norm_add_sq_real, norm_smul, norm_smul, hb1, hb2,
      real_inner_smul_left, real_inner_smul_right, h12]
    simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero]
    have hne : a1 ≠ 0 ∨ a2 ≠ 0 := by tauto
    rcases hne with h1 | h2
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg a2]
    · linarith [sq_pos_of_ne_zero h2, sq_nonneg a1]

lemma dda_eig_at {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card (Fin n))) :
    hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k) =
      hA.eigenvalues₀ k := by
  unfold Matrix.IsHermitian.eigenvalues
  congr 1
  exact Fin.ext (by
    have h := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm_apply_apply k
    exact congr_arg Fin.val h)

lemma dda_basis_sum_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (k : Fin n) : ∑ i : Fin n, (hA.eigenvectorBasis k i) ^ 2 = 1 := by
  rw [dda_eucl_sum_sq_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 k, one_pow]

lemma dda_basis_quad_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (k : Fin n) :
    ∑ i : Fin n, (hA.eigenvectorBasis k i) * (A.mulVec (hA.eigenvectorBasis k)) i =
      hA.eigenvalues k := by
  have hm := hA.mulVec_eigenvectorBasis k
  rw [hm]
  calc ∑ i : Fin n, hA.eigenvectorBasis k i * (hA.eigenvalues k * hA.eigenvectorBasis k i)
      = hA.eigenvalues k * ∑ i : Fin n, (hA.eigenvectorBasis k i) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = hA.eigenvalues k := by rw [dda_basis_sum_sq hA k, mul_one]

lemma dda_inner_ones_mulVec {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : dda_IsDoublyStochastic P) (b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))) (P.toEuclideanLin b) =
      inner ℝ (WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))) b := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, P i j * b j = ∑ j : Fin n, b j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hP.2.2 j, one_mul]
  calc inner ℝ (WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))) (P.toEuclideanLin b)
      = ∑ i : Fin n, (∑ j : Fin n, P i j * b j) * 1 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec]
    _ = ∑ i : Fin n, ∑ j : Fin n, P i j * b j := Finset.sum_congr rfl fun _ _ => mul_one _
    _ = ∑ j : Fin n, b j := h1
    _ = ∑ j : Fin n, b j * 1 := Finset.sum_congr rfl fun _ _ => (mul_one _).symm
    _ = inner ℝ (WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))) b := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

lemma dda_herm_quad_eq_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, v i * (A.mulVec v) i =
      ∑ k : Fin n, hA.eigenvalues k * (inner ℝ (hA.eigenvectorBasis k) v) ^ 2 := by
  let b := hA.eigenvectorBasis
  have hv : v = ∑ k : Fin n, (inner ℝ (b k) v) • b k := (b.sum_repr' v).symm
  have hAv : A.toEuclideanLin v =
      ∑ k : Fin n, (hA.eigenvalues k * inner ℝ (b k) v) • b k := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    have hmul : A.toEuclideanLin (b k) = hA.eigenvalues k • b k := by
      ext i
      have := congr_fun (hA.mulVec_eigenvectorBasis k) i
      simpa [Matrix.toLpLin_apply] using this
    rw [hmul, smul_smul, mul_comm]
  have hinner : ∑ i : Fin n, v i * (A.mulVec v) i = inner ℝ v (A.toEuclideanLin v) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply, mul_comm]
  rw [hinner, hAv, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right, real_inner_comm v (b k)]
  ring

lemma dda_norm_sq_eq_sum_basis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (v i) ^ 2 = ∑ k : Fin n, (inner ℝ (hA.eigenvectorBasis k) v) ^ 2 := by
  have hv : ‖v‖ ^ 2 = ∑ k : Fin n, ‖inner ℝ (hA.eigenvectorBasis k) v‖ ^ 2 :=
    (hA.eigenvectorBasis.sum_sq_norm_inner_right v).symm
  have hl : ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [← hl, hv]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma dda_herm_quad_le_max {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, v i * (A.mulVec v) i ≤
      hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ * ∑ i : Fin n, (v i) ^ 2 := by
  rw [dda_herm_quad_eq_sum hA v, dda_norm_sq_eq_sum_basis hA v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact hA.eigenvalues₀_antitone (show (⟨0, _⟩ : Fin (Fintype.card (Fin n))) ≤ _ from Nat.zero_le _)

lemma dda_herm_quad_ge_min {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    hA.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ * ∑ i : Fin n, (v i) ^ 2 ≤
      ∑ i : Fin n, v i * (A.mulVec v) i := by
  rw [dda_herm_quad_eq_sum hA v, dda_norm_sq_eq_sum_basis hA v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply hA.eigenvalues₀_antitone
  change ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm k).val ≤ n - 1
  have := lt_of_lt_of_eq ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm k).isLt
    (Fintype.card_fin n)
  omega

lemma dda_herm_quad_le_second {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {u : EuclideanSpace ℝ (Fin n)} (hu_ne : u ≠ 0)
    (hu_eig : A.mulVec u = (hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩) • u)
    {v : EuclideanSpace ℝ (Fin n)} (horth : inner ℝ u v = 0) :
    ∑ i : Fin n, v i * (A.mulVec v) i ≤
      hA.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ * ∑ i : Fin n, (v i) ^ 2 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let lam0 := hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
  let lam1 := hA.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩
  have h01 : lam1 ≤ lam0 := hA.eigenvalues₀_antitone (show (0 : ℕ) ≤ 1 by omega)
  by_cases heq : lam0 = lam1
  · change _ ≤ lam1 * _; rw [← heq]; exact dda_herm_quad_le_max (by omega) hA v
  · have hlt : lam1 < lam0 := lt_of_le_of_ne h01 (Ne.symm heq)
    let k0 : Fin n := e ⟨0, by rw [Fintype.card_fin]; omega⟩
    have hother : ∀ k : Fin n, k ≠ k0 → hA.eigenvalues k ≤ lam1 := by
      intro k hk
      have hsymm : e.symm k ≠ ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
        intro h0; exact hk (by rw [← e.apply_symm_apply k, h0])
      have hge : 1 ≤ (e.symm k).val := by
        have := Fin.val_ne_of_ne hsymm; dsimp at this; omega
      exact hA.eigenvalues₀_antitone (show (⟨1, _⟩ : Fin (Fintype.card (Fin n))) ≤ e.symm k from hge)
    have hu_quad : ∑ i : Fin n, u i * (A.mulVec u) i = lam0 * ∑ i : Fin n, (u i) ^ 2 := by
      rw [hu_eig]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hsum_zero : ∑ k : Fin n, (lam0 - hA.eigenvalues k) *
        (inner ℝ (hA.eigenvectorBasis k) u) ^ 2 = 0 := by
      have h1 := dda_herm_quad_eq_sum hA u
      have h2 := dda_norm_sq_eq_sum_basis hA u
      have h3 : ∑ k : Fin n, (lam0 - hA.eigenvalues k) *
          (inner ℝ (hA.eigenvectorBasis k) u) ^ 2 =
          lam0 * ∑ k : Fin n, (inner ℝ (hA.eigenvectorBasis k) u) ^ 2 -
          ∑ k : Fin n, hA.eigenvalues k * (inner ℝ (hA.eigenvectorBasis k) u) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h4 : lam0 * ∑ i : Fin n, (u i) ^ 2 =
          lam0 * ∑ k : Fin n, (inner ℝ (hA.eigenvectorBasis k) u) ^ 2 := by rw [h2]
      linarith
    have hu_comp : ∀ k : Fin n, k ≠ k0 → inner ℝ (hA.eigenvectorBasis k) u = 0 := by
      intro k hk
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ (lam0 - hA.eigenvalues j) *
          (inner ℝ (hA.eigenvectorBasis j) u) ^ 2 := fun j _ =>
        mul_nonneg (sub_nonneg.mpr (hA.eigenvalues₀_antitone
          (show (⟨0, _⟩ : Fin (Fintype.card (Fin n))) ≤ _ from Nat.zero_le _))) (sq_nonneg _)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero k (Finset.mem_univ k)
      have hpos : 0 < lam0 - hA.eigenvalues k := by linarith [hother k hk]
      have hsq0 : (inner ℝ (hA.eigenvectorBasis k) u) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq0
    have hu_eq : u = (inner ℝ (hA.eigenvectorBasis k0) u) • hA.eigenvectorBasis k0 := by
      conv_lhs => rw [← hA.eigenvectorBasis.sum_repr' u]
      exact Finset.sum_eq_single k0 (fun k _ hk => by rw [hu_comp k hk, zero_smul]) (by simp)
    have hcoeff_ne : inner ℝ (hA.eigenvectorBasis k0) u ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hu_eq
      exact hu_ne hu_eq
    have hv_k0 : inner ℝ (hA.eigenvectorBasis k0) v = 0 := by
      rw [hu_eq, real_inner_smul_left] at horth
      exact (mul_eq_zero.mp horth).resolve_left hcoeff_ne
    rw [dda_herm_quad_eq_sum hA v, dda_norm_sq_eq_sum_basis hA v, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = k0
    · subst hk; simp [hv_k0]
    · exact mul_le_mul_of_nonneg_right (hother k hk) (sq_nonneg _)

-- === MODULE: M02_Part.lean ===
lemma dda_herm_quad_ge_second_min {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {u : EuclideanSpace ℝ (Fin n)} (hu_ne : u ≠ 0)
    (hu_eig : A.mulVec u = (hA.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩) • u)
    {v : EuclideanSpace ℝ (Fin n)} (horth : inner ℝ u v = 0) :
    hA.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ * ∑ i : Fin n, (v i) ^ 2 ≤
      ∑ i : Fin n, v i * (A.mulVec v) i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let lamN := hA.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
  let lamP := hA.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
  have hle : lamN ≤ lamP := hA.eigenvalues₀_antitone (show n - 2 ≤ n - 1 by omega)
  by_cases heq : lamN = lamP
  · change lamP * _ ≤ _; rw [← heq]; exact dda_herm_quad_ge_min (by omega) hA v
  · have hlt : lamN < lamP := lt_of_le_of_ne hle heq
    let kN : Fin n := e ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
    have hother : ∀ k : Fin n, k ≠ kN → lamP ≤ hA.eigenvalues k := by
      intro k hk
      have hsymm : e.symm k ≠ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ := by
        intro h0; exact hk (by rw [← e.apply_symm_apply k, h0])
      have hlt_val : (e.symm k).val < n := lt_of_lt_of_eq (e.symm k).isLt (Fintype.card_fin n)
      have hne_val := Fin.val_ne_of_ne hsymm
      dsimp at hne_val
      have hle_val : (e.symm k).val ≤ n - 2 := by omega
      exact hA.eigenvalues₀_antitone (show e.symm k ≤ ⟨n - 2, _⟩ from hle_val)
    have hu_quad : ∑ i : Fin n, u i * (A.mulVec u) i = lamN * ∑ i : Fin n, (u i) ^ 2 := by
      rw [hu_eig]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hsum_zero : ∑ k : Fin n, (hA.eigenvalues k - lamN) *
        (inner ℝ (hA.eigenvectorBasis k) u) ^ 2 = 0 := by
      have h1 := dda_herm_quad_eq_sum hA u
      have h2 := dda_norm_sq_eq_sum_basis hA u
      have h3 : ∑ k : Fin n, (hA.eigenvalues k - lamN) *
          (inner ℝ (hA.eigenvectorBasis k) u) ^ 2 =
          ∑ k : Fin n, hA.eigenvalues k * (inner ℝ (hA.eigenvectorBasis k) u) ^ 2 -
          lamN * ∑ k : Fin n, (inner ℝ (hA.eigenvectorBasis k) u) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h4 : lamN * ∑ i : Fin n, (u i) ^ 2 =
          lamN * ∑ k : Fin n, (inner ℝ (hA.eigenvectorBasis k) u) ^ 2 := by rw [h2]
      linarith
    have hu_comp : ∀ k : Fin n, k ≠ kN → inner ℝ (hA.eigenvectorBasis k) u = 0 := by
      intro k hk
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ (hA.eigenvalues j - lamN) *
          (inner ℝ (hA.eigenvectorBasis j) u) ^ 2 := fun j _ =>
        mul_nonneg (sub_nonneg.mpr (hA.eigenvalues₀_antitone (by
          change (e.symm j).val ≤ n - 1
          have := lt_of_lt_of_eq (e.symm j).isLt (Fintype.card_fin n); omega))) (sq_nonneg _)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero k (Finset.mem_univ k)
      have hpos : 0 < hA.eigenvalues k - lamN := by linarith [hother k hk]
      exact sq_eq_zero_iff.mp (by nlinarith)
    have hu_eq : u = (inner ℝ (hA.eigenvectorBasis kN) u) • hA.eigenvectorBasis kN := by
      conv_lhs => rw [← hA.eigenvectorBasis.sum_repr' u]
      exact Finset.sum_eq_single kN (fun k _ hk => by rw [hu_comp k hk, zero_smul]) (by simp)
    have hcoeff_ne : inner ℝ (hA.eigenvectorBasis kN) u ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hu_eq; exact hu_ne hu_eq
    have hv_kN : inner ℝ (hA.eigenvectorBasis kN) v = 0 := by
      rw [hu_eq, real_inner_smul_left] at horth
      exact (mul_eq_zero.mp horth).resolve_left hcoeff_ne
    rw [dda_herm_quad_eq_sum hA v, dda_norm_sq_eq_sum_basis hA v, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k = kN
    · subst hk; simp [hv_kN]
    · exact mul_le_mul_of_nonneg_right (hother k hk) (sq_nonneg _)

/-! #### Doubly stochastic matrix contraction and mixing bounds -/

lemma dda_ds_l2_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : dda_IsDoublyStochastic P) (v : Fin n → ℝ) :
    ∑ i : Fin n, (P.mulVec v i) ^ 2 ≤ ∑ j : Fin n, (v j) ^ 2 := by
  have hrow : ∀ i : Fin n, (P.mulVec v i) ^ 2 ≤ ∑ j : Fin n, P i j * (v j) ^ 2 := by
    intro i
    have hcv : ConvexOn ℝ Set.univ (fun r : ℝ => r ^ 2) := Even.convexOn_pow (by decide : Even 2)
    have hj := hcv.map_sum_le (t := Finset.univ) (w := fun j => P i j) (p := v)
      (fun j _ => hP.1 i j) (hP.2.1 i) (fun _ _ => Set.mem_univ _)
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using hj
  calc ∑ i : Fin n, (P.mulVec v i) ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n, P i j * (v j) ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = ∑ j : Fin n, (∑ i : Fin n, P i j) * (v j) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin n, (v j) ^ 2 := Finset.sum_congr rfl fun j _ => by rw [hP.2.2 j, one_mul]

lemma dda_ds_mul_ones {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : dda_IsDoublyStochastic P) : P.mulVec (fun _ => (1 : ℝ)) = fun _ => 1 := by
  funext i; simp [Matrix.mulVec, dotProduct, hP.2.1 i]

lemma dda_ds_transpose {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : dda_IsDoublyStochastic P) : dda_IsDoublyStochastic Pᵀ :=
  ⟨fun i j => hP.1 j i, fun i => hP.2.2 i, fun j => hP.2.1 j⟩

lemma dda_ds_mul {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : dda_IsDoublyStochastic P) (hQ : dda_IsDoublyStochastic Q) :
    dda_IsDoublyStochastic (P * Q) := by
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hP.1 i k) (hQ.1 k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.2.1, mul_one]
    exact hP.2.1 i
  · intro j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hP.2.2, one_mul]
    exact hQ.2.2 j

lemma dda_ds_pow {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : dda_IsDoublyStochastic P) : ∀ k : ℕ, dda_IsDoublyStochastic (P ^ k)
  | 0 => ⟨fun i j => by simp [Matrix.one_apply]; split_ifs <;> norm_num,
          fun i => by simp [Matrix.one_apply],
          fun j => by simp [Matrix.one_apply]⟩
  | k + 1 => by rw [pow_succ]; exact dda_ds_mul (dda_ds_pow hP k) hP

lemma dda_ds_quad_ptp {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∑ i : Fin n, v i * ((Pᴴ * P).mulVec v) i = ∑ i : Fin n, (P.mulVec v i) ^ 2 := by
  have h1 : (Pᴴ * P).mulVec v = Pᵀ.mulVec (P.mulVec v) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_mulVec]
  rw [h1]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hL : ∑ i : Fin n, v i * ∑ j : Fin n, P j i * ∑ k : Fin n, P j k * v k =
      ∑ j : Fin n, (∑ i : Fin n, P j i * v i) * (∑ k : Fin n, P j k * v k) := by
    calc ∑ i : Fin n, v i * ∑ j : Fin n, P j i * ∑ k : Fin n, P j k * v k
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, v i * (P j i * (P j k * v k)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, (P j i * v i) * (P j k * v k) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ j : Fin n, (∑ i : Fin n, P j i * v i) * (∑ k : Fin n, P j k * v k) :=
          Finset.sum_congr rfl fun j _ => by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simpa only [sq] using hL

lemma dda_ds_ptp_eig0 {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : dda_IsDoublyStochastic P) :
    (Matrix.posSemidef_conjTranspose_mul_self P).isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; omega⟩ = 1 := by
  let hH := (Matrix.posSemidef_conjTranspose_mul_self P).isHermitian
  let oneV : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hnorm_pos : 0 < ∑ i : Fin n, (oneV i) ^ 2 := by
    have : ∑ i : Fin n, (oneV i) ^ 2 = (n : ℝ) := by simp [oneV]
    rw [this]; exact Nat.cast_pos.mpr hn
  have hge : 1 ≤ hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
    have hq := dda_herm_quad_le_max hn hH oneV
    have h1 : ∑ i : Fin n, oneV i * ((Pᴴ * P).mulVec oneV) i = ∑ i : Fin n, (oneV i) ^ 2 := by
      rw [dda_ds_quad_ptp P oneV]
      have := dda_ds_mul_ones hP
      simp_rw [show P.mulVec oneV = fun _ => (1 : ℝ) from this]
      simp [oneV]
    rw [h1] at hq
    nlinarith
  have hle : hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ 1 := by
    let k0 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) ⟨0, by rw [Fintype.card_fin]; omega⟩
    let b0 := hH.eigenvectorBasis k0
    have hq : ∑ i : Fin n, b0 i * ((Pᴴ * P).mulVec b0) i =
        hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ * ∑ i : Fin n, (b0 i) ^ 2 := by
      have hm : (Pᴴ * P).mulVec b0 = (hH.eigenvalues k0) • b0 := hH.mulVec_eigenvectorBasis k0
      have hev : hH.eigenvalues k0 = hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
        simp [Matrix.IsHermitian.eigenvalues, k0]
      rw [hm, hev]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hbn : ∑ i : Fin n, (b0 i) ^ 2 = 1 := by
      have := hH.eigenvectorBasis.orthonormal.1 k0
      have hsq : ‖b0‖ ^ 2 = 1 := by rw [this]; norm_num
      have hl : ‖b0‖ ^ 2 = ∑ i : Fin n, (b0 i) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Finset.sum_congr rfl fun _ _ => by simp [Real.norm_eq_abs, sq_abs]
      linarith
    rw [dda_ds_quad_ptp P b0, hbn, mul_one] at hq
    have hbd := dda_ds_l2_le hP b0
    rw [hbn] at hbd
    linarith
  exact le_antisymm hle hge

lemma dda_sigma2_nonneg {n : ℕ} (hn : 2 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ dda_sigma2 hn P :=
  Real.sqrt_nonneg _

lemma dda_sigma2_le_one {n : ℕ} (hn : 2 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : dda_IsDoublyStochastic P) : dda_sigma2 hn P ≤ 1 := by
  unfold dda_sigma2
  have hle : (Matrix.posSemidef_conjTranspose_mul_self P).isHermitian.eigenvalues₀
      ⟨1, by rw [Fintype.card_fin]; omega⟩ ≤ 1 := by
    rw [← dda_ds_ptp_eig0 (by omega) hP]
    exact (Matrix.posSemidef_conjTranspose_mul_self P).isHermitian.eigenvalues₀_antitone
      (by change (0 : ℕ) ≤ 1; omega)
  exact (Real.sqrt_le_iff).mpr ⟨zero_le_one, by simpa using hle⟩

lemma dda_ds_orth_contraction {n : ℕ} (hn : 2 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : dda_IsDoublyStochastic P) (v : Fin n → ℝ) (hsum : ∑ i : Fin n, v i = 0) :
    ∑ i : Fin n, (P.mulVec v i) ^ 2 ≤ (dda_sigma2 hn P) ^ 2 * ∑ i : Fin n, (v i) ^ 2 := by
  let hH := (Matrix.posSemidef_conjTranspose_mul_self P).isHermitian
  let oneV : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hone_ne : oneV ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, by omega⟩
    norm_num [oneV] at this
  have hone_eig : (Pᴴ * P).mulVec oneV =
      (hH.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩) • oneV := by
    rw [dda_ds_ptp_eig0 (by omega) hP, one_smul,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec]
    have h1 : P.mulVec oneV = oneV := dda_ds_mul_ones hP
    rw [h1]
    exact dda_ds_mul_ones (dda_ds_transpose hP)
  have horth : inner ℝ oneV vE = 0 := by
    simp [oneV, vE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hsum]
  have hle := dda_herm_quad_le_second hn hH hone_ne hone_eig horth
  have hev_nn : 0 ≤ hH.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ := by
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self P
    let k1 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) ⟨1, by rw [Fintype.card_fin]; omega⟩
    have := hpsd.eigenvalues_nonneg k1
    simpa [Matrix.IsHermitian.eigenvalues, k1] using this
  rw [dda_ds_quad_ptp P vE] at hle
  unfold dda_sigma2
  rw [Real.sq_sqrt hev_nn]
  exact hle

private lemma dda_ds_pow_l1_le_sqrt {n : ℕ} (hn : 2 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : dda_IsDoublyStochastic P) (k : ℕ) (i : Fin n) :
    ∑ j : Fin n, |(P ^ k) i j - 1 / (n : ℝ)| ≤ Real.sqrt n * (dda_sigma2 hn P) ^ k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let w : ℕ → Fin n → ℝ := fun m j => (P ^ m) i j - 1 / (n : ℝ)
  have hw_sum : ∀ m : ℕ, ∑ j : Fin n, w m j = 0 := by
    intro m
    simp only [w, Finset.sum_sub_distrib, (dda_ds_pow hP m).2.1 i, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  have hw_step : ∀ m : ℕ, w (m + 1) = Pᵀ.mulVec (w m) := by
    intro m; funext j
    simp only [w, pow_succ, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hs : ∑ l : Fin n, P l j * ((P ^ m) i l - 1 / (n : ℝ)) =
        (∑ l : Fin n, (P ^ m) i l * P l j) - (∑ l : Fin n, P l j) * (1 / (n : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hs, hP.2.2 j, one_mul]
  have hpt_sig : dda_sigma2 hn Pᵀ = dda_sigma2 hn P := by
    unfold dda_sigma2
    congr 1
    have hchar : (Pᵀᴴ * Pᵀ).charpoly = (Pᴴ * P).charpoly := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose, Matrix.charpoly_mul_comm]
    have hroots := (Matrix.posSemidef_conjTranspose_mul_self Pᵀ).isHermitian.sort_roots_charpoly_eq_eigenvalues₀
    have hroots2 := (Matrix.posSemidef_conjTranspose_mul_self P).isHermitian.sort_roots_charpoly_eq_eigenvalues₀
    rw [hchar] at hroots
    have heq := List.ofFn_inj.mp (hroots.symm.trans hroots2)
    exact congr_fun heq ⟨1, by rw [Fintype.card_fin]; omega⟩
  have hl2_ind : ∀ m : ℕ,
      ∑ j : Fin n, (w m j) ^ 2 ≤ (dda_sigma2 hn P) ^ (2 * m) * ∑ j : Fin n, (w 0 j) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hw_step m]
      have hc := dda_ds_orth_contraction hn (dda_ds_transpose hP) (w m) (hw_sum m)
      rw [hpt_sig] at hc
      have hpow : (dda_sigma2 hn P) ^ (2 * (m + 1)) =
          (dda_sigma2 hn P) ^ 2 * (dda_sigma2 hn P) ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]
      rw [hpow, mul_assoc]
      exact le_trans hc (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
  have hw0 : ∑ j : Fin n, (w 0 j) ^ 2 ≤ 1 := by
    have h1 : ∑ j : Fin n, (w 0 j) ^ 2 = ∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 -
        2 / (n : ℝ) * ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j +
        ∑ _j : Fin n, (1 / (n : ℝ)) ^ 2 := by
      simp only [w, pow_zero, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have ha : ∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 = 1 := by
      simp [Matrix.one_apply]
    have hb : ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by
      simp [Matrix.one_apply]
    have hc : ∑ _j : Fin n, (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn_pos.ne']
    rw [h1, ha, hb, hc]
    have h2 : 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hcs : (∑ j : Fin n, |w k j|) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, (w k j) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun j => |w k j|)
    simpa [sq_abs] using h
  have hsq_le : (∑ j : Fin n, |w k j|) ^ 2 ≤ (Real.sqrt n * (dda_sigma2 hn P) ^ k) ^ 2 := by
    have h1 := le_trans (hl2_ind k) (mul_le_of_le_one_right (pow_nonneg (dda_sigma2_nonneg hn P) _) hw0)
    have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
    have h3 : (Real.sqrt n * (dda_sigma2 hn P) ^ k) ^ 2 =
        (n : ℝ) * (dda_sigma2 hn P) ^ (2 * k) := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le, ← pow_mul, mul_comm k 2]
    linarith [hcs, h2, h3]
  have hnn : 0 ≤ Real.sqrt n * (dda_sigma2 hn P) ^ k :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (dda_sigma2_nonneg hn P) _)
  nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (w k j))]

lemma dda_ds_l1_le_two {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : dda_IsDoublyStochastic P) (i : Fin n) :
    ∑ j : Fin n, |P i j - 1 / (n : ℝ)| ≤ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc ∑ j : Fin n, |P i j - 1 / (n : ℝ)|
      ≤ ∑ j : Fin n, (|P i j| + |1 / (n : ℝ)|) :=
        Finset.sum_le_sum fun j _ => abs_sub _ _
    _ = (∑ j : Fin n, P i j) + ∑ _j : Fin n, (1 / (n : ℝ)) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => abs_of_nonneg (hP.1 i j)
        · exact Finset.sum_congr rfl fun j _ => abs_of_pos (one_div_pos.mpr hn_pos)
    _ = 2 := by
        rw [hP.2.1 i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']; ring

private lemma dda_z_unroll {n d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    {alpha : ℕ → ℝ}
    {x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hrun : dda_IsDDARun X psi f P alpha x z g)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    z t i = ∑ s ∈ Finset.Ico 1 t, ∑ j : Fin n, (P ^ (t - 1 - s)) i j • g s j := by
  induction t generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp [hrun.1 i]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      rw [hrun.2.2.1 k hk1 i]
      rw [show Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) by
        ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
      have hlast : ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j • g k j = g k i := by
        simp [Matrix.one_apply]
      rw [hlast, add_comm]
      congr 1
      calc ∑ j : Fin n, P i j • z k j
          = ∑ j : Fin n, P i j • ∑ s ∈ Finset.Ico 1 k, ∑ l : Fin n, (P ^ (k - 1 - s)) j l • g s l :=
            Finset.sum_congr rfl fun j _ => by rw [ih hk1 j]
        _ = ∑ s ∈ Finset.Ico 1 k, ∑ j : Fin n, P i j • ∑ l : Fin n, (P ^ (k - 1 - s)) j l • g s l := by
            simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
        _ = ∑ s ∈ Finset.Ico 1 k, ∑ l : Fin n, (∑ j : Fin n, P i j * (P ^ (k - 1 - s)) j l) • g s l := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp_rw [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => (Finset.sum_smul).symm
        _ = ∑ s ∈ Finset.Ico 1 k, ∑ l : Fin n, (P ^ (k - s)) i l • g s l := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hsl : s < k := (Finset.mem_Ico.mp hs).2
            have hpow : P ^ (k - s) = P * P ^ (k - 1 - s) := by
              rw [show k - s = (k - 1 - s) + 1 by omega, pow_succ']
            rw [hpow]
            exact Finset.sum_congr rfl fun l _ => by simp [Matrix.mul_apply]

lemma dda_z_dev_bound_onX {n d : ℕ} (hn : 1 ≤ n)
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ} (hnrm : dda_IsNorm nrm)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hsg : ∀ i, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ L)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : dda_IsDoublyStochastic P)
    {alpha : ℕ → ℝ}
    {x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hrun : dda_IsDDARun X psi f P alpha x z g)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    dda_dualNorm nrm (dda_zBar z t - z t i) ≤
      L * ∑ k ∈ Finset.Ico 0 (t - 1), ∑ j : Fin n, |(P ^ k) i j - 1 / (n : ℝ)| := by
  have hdnorm := dda_dualNorm_isNorm hnrm
  have hg_norm : ∀ s, 1 ≤ s → ∀ j : Fin n, dda_dualNorm nrm (g s j) ≤ L :=
    fun s hs j => hsg j (x s j) (hrun.2.2.2 s hs j).1 (g s j) (hrun.2.1 s hs j)
  have hdiff : dda_zBar z t - z t i =
      ∑ s ∈ Finset.Ico 1 t, ∑ j : Fin n, (1 / (n : ℝ) - (P ^ (t - 1 - s)) i j) • g s j := by
    rw [dda_zBar_eq_sum hP hrun ht, dda_z_unroll hrun ht i, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
  rw [hdiff]
  calc dda_dualNorm nrm (∑ s ∈ Finset.Ico 1 t, ∑ j : Fin n,
          (1 / (n : ℝ) - (P ^ (t - 1 - s)) i j) • g s j)
      ≤ ∑ s ∈ Finset.Ico 1 t, dda_dualNorm nrm (∑ j : Fin n,
          (1 / (n : ℝ) - (P ^ (t - 1 - s)) i j) • g s j) := dda_norm_sum_le hdnorm _ _
    _ ≤ ∑ s ∈ Finset.Ico 1 t, ∑ j : Fin n,
          |(P ^ (t - 1 - s)) i j - 1 / (n : ℝ)| * L := by
        refine Finset.sum_le_sum fun s hs => ?_
        calc dda_dualNorm nrm (∑ j : Fin n, (1 / (n : ℝ) - (P ^ (t - 1 - s)) i j) • g s j)
            ≤ ∑ j : Fin n, dda_dualNorm nrm ((1 / (n : ℝ) - (P ^ (t - 1 - s)) i j) • g s j) :=
              dda_norm_sum_le hdnorm _ _
          _ = ∑ j : Fin n, |(P ^ (t - 1 - s)) i j - 1 / (n : ℝ)| *
                dda_dualNorm nrm (g s j) := by
              refine Finset.sum_congr rfl fun j _ => by rw [hdnorm.2.2.1, abs_sub_comm]
          _ ≤ ∑ j : Fin n, |(P ^ (t - 1 - s)) i j - 1 / (n : ℝ)| * L :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hg_norm s (Finset.mem_Ico.mp hs).1 j) (abs_nonneg _)
    _ = L * ∑ s ∈ Finset.Ico 1 t, ∑ j : Fin n, |(P ^ (t - 1 - s)) i j - 1 / (n : ℝ)| := by
        simp_rw [← Finset.sum_mul, mul_comm _ L]
    _ = L * ∑ k ∈ Finset.Ico 0 (t - 1), ∑ j : Fin n, |(P ^ k) i j - 1 / (n : ℝ)| := by
        congr 1
        refine Finset.sum_nbij' (fun s => t - 1 - s) (fun k => t - 1 - k)
          (fun s hs => by simp only [Finset.mem_Ico] at hs ⊢; omega)
          (fun k hk => by simp only [Finset.mem_Ico] at hk ⊢; omega)
          (fun s hs => by simp only [Finset.mem_Ico] at hs; omega)
          (fun k hk => by simp only [Finset.mem_Ico] at hk; omega)
          (fun _ _ => rfl)

lemma dda_z_dev_bound {n d : ℕ} (hn : 1 ≤ n)
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ} (hnrm : dda_IsNorm nrm)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i x y, |f i x - f i y| ≤ L * nrm (x - y))
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : dda_IsDoublyStochastic P)
    {alpha : ℕ → ℝ}
    {x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hrun : dda_IsDDARun X psi f P alpha x z g)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    dda_dualNorm nrm (dda_zBar z t - z t i) ≤
      L * ∑ k ∈ Finset.Ico 0 (t - 1), ∑ j : Fin n, |(P ^ k) i j - 1 / (n : ℝ)| :=
  dda_z_dev_bound_onX hn hnrm hL (fun j _ _ v hsg => dda_subgrad_dualNorm_le hnrm hL (hlip j) hsg)
    hP hrun ht i

lemma dda_sum_inv_sqrt_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ t ∈ Finset.Icc 1 m, (1 / Real.sqrt (t : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) - 1 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    have hk1_pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
    have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      rw [div_le_iff₀ hk1_pos]
      have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hsq0 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
      have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      nlinarith [Real.sqrt_nonneg (k : ℝ)]
    linarith

lemma dda_mixing_sum_le {n T t : ℕ} (i : Fin n) (hn : 2 ≤ n) (hT : 1 ≤ T) (htT : t ≤ T)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : dda_IsDoublyStochastic P)
    (hgap : dda_sigma2 hn P < 1) :
    ∑ k ∈ Finset.Ico 0 (t - 1), ∑ j : Fin n, |(P ^ k) i j - 1 / (n : ℝ)| ≤
      2 * Real.log ((T : ℝ) * Real.sqrt n) / (1 - dda_sigma2 hn P) + 3 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hTn_ge : 1 ≤ (T : ℝ) * Real.sqrt n := by
    have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have h2 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt zero_le_one hn_pos.le]; norm_cast; omega
    nlinarith
  have hlog_nn : 0 ≤ Real.log ((T : ℝ) * Real.sqrt n) := Real.log_nonneg hTn_ge
  let s := dda_sigma2 hn P
  have hs_nn : 0 ≤ s := dda_sigma2_nonneg hn P
  have hg_pos : 0 < 1 - s := by linarith
  by_cases hs0 : s = 0
  · rw [show dda_sigma2 hn P = 0 from hs0, sub_zero, div_one]
    have hterm : ∀ k ∈ Finset.Ico 0 (t - 1),
        ∑ j : Fin n, |(P ^ k) i j - 1 / (n : ℝ)| ≤ if k = 0 then (2 : ℝ) else 0 := by
      intro k _
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]
        exact dda_ds_l1_le_two (by omega) (dda_ds_pow hP 0) i
      · simp only [hk, ↓reduceIte]
        have h := dda_ds_pow_l1_le_sqrt hn hP k i
        rw [show dda_sigma2 hn P = 0 from hs0, zero_pow hk, mul_zero] at h
        exact h
    calc ∑ k ∈ Finset.Ico 0 (t - 1), ∑ j : Fin n, |(P ^ k) i j - 1 / (n : ℝ)|
        ≤ ∑ k ∈ Finset.Ico 0 (t - 1), (if k = 0 then (2 : ℝ) else 0) :=
          Finset.sum_le_sum hterm
      _ ≤ 2 := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> norm_num
      _ ≤ 2 * Real.log ((T : ℝ) * Real.sqrt n) + 3 := by linarith
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    have hlog_inv_ge : 1 - s ≤ Real.log s⁻¹ := by
      have h := Real.log_le_sub_one_of_pos hs_pos
      rw [Real.log_inv]
      linarith
    have hlog_inv_pos : 0 < Real.log s⁻¹ := lt_of_lt_of_le hg_pos hlog_inv_ge
    let m0 : ℕ := Nat.floor (Real.log ((T : ℝ) * Real.sqrt n) / Real.log s⁻¹)
    have hm0_le : (m0 : ℝ) ≤ Real.log ((T : ℝ) * Real.sqrt n) / (1 - s) := by
      calc (m0 : ℝ)
          ≤ Real.log ((T : ℝ) * Real.sqrt n) / Real.log s⁻¹ :=
            Nat.floor_le (div_nonneg hlog_nn hlog_inv_pos.le)
        _ ≤ Real.log ((T : ℝ) * Real.sqrt n) / (1 - s) :=
            div_le_div_of_nonneg_left hlog_nn hg_pos hlog_inv_ge
    have htail_one : ∀ k : ℕ, m0 + 1 ≤ k →
        ∑ j : Fin n, |(P ^ k) i j - 1 / (n : ℝ)| ≤ 1 / (T : ℝ) := by
      intro k hk
      have hk_gt : Real.log ((T : ℝ) * Real.sqrt n) / Real.log s⁻¹ < (k : ℝ) := by
        have := Nat.lt_floor_add_one (Real.log ((T : ℝ) * Real.sqrt n) / Real.log s⁻¹)
        have hcast : (m0 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hmul : Real.log ((T : ℝ) * Real.sqrt n) < (k : ℝ) * Real.log s⁻¹ := by
        rwa [div_lt_iff₀ hlog_inv_pos] at hk_gt
      have hsk : s ^ k ≤ 1 / ((T : ℝ) * Real.sqrt n) := by
        have h1 : Real.log (s ^ k) ≤ Real.log (1 / ((T : ℝ) * Real.sqrt n)) := by
          rw [Real.log_pow, one_div, Real.log_inv]
          rw [Real.log_inv] at hmul
          linarith
        have := (Real.log_le_log_iff (pow_pos hs_pos k)
          (one_div_pos.mpr (mul_pos hT_pos (Real.sqrt_pos.mpr hn_pos)))).mp h1
        exact this
      calc ∑ j : Fin n, |(P ^ k) i j - 1 / (n : ℝ)|
          ≤ Real.sqrt n * s ^ k := dda_ds_pow_l1_le_sqrt hn hP k i
        _ ≤ Real.sqrt n * (1 / ((T : ℝ) * Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left hsk (Real.sqrt_nonneg _)
        _ = 1 / (T : ℝ) := by
            have hsr : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            field_simp [hT_pos.ne', hsr]
    have hsplit : ∑ k ∈ Finset.Ico 0 (t - 1), ∑ j : Fin n, |(P ^ k) i j - 1 / (n : ℝ)| ≤
        ∑ k ∈ Finset.Ico 0 (t - 1), (if k ≤ m0 then (2 : ℝ) else 1 / (T : ℝ)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with hk
      · exact dda_ds_l1_le_two (by omega) (dda_ds_pow hP k) i
      · exact htail_one k (by omega)
    have hcard_le : ((Finset.Ico 0 (t - 1)).filter (fun k => k ≤ m0)).card ≤ m0 + 1 := by
      calc ((Finset.Ico 0 (t - 1)).filter (fun k => k ≤ m0)).card
          ≤ (Finset.Icc 0 m0).card := Finset.card_le_card fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega
        _ = m0 + 1 := by simp
    have hcard_gt : ((Finset.Ico 0 (t - 1)).filter (fun k => ¬ k ≤ m0)).card ≤ T := by
      calc ((Finset.Ico 0 (t - 1)).filter (fun k => ¬ k ≤ m0)).card
          ≤ (Finset.Ico 0 (t - 1)).card := Finset.card_filter_le _ _
        _ = t - 1 := by simp
        _ ≤ T := by omega
    have hsum_ite : ∑ k ∈ Finset.Ico 0 (t - 1), (if k ≤ m0 then (2 : ℝ) else 1 / (T : ℝ)) =
        (((Finset.Ico 0 (t - 1)).filter (fun k => k ≤ m0)).card : ℝ) * 2 +
        (((Finset.Ico 0 (t - 1)).filter (fun k => ¬ k ≤ m0)).card : ℝ) * (1 / (T : ℝ)) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    rw [hsum_ite] at hsplit
    have h1 : (((Finset.Ico 0 (t - 1)).filter (fun k => k ≤ m0)).card : ℝ) * 2 ≤
        2 * (m0 : ℝ) + 2 := by
      have : (((Finset.Ico 0 (t - 1)).filter (fun k => k ≤ m0)).card : ℝ) ≤ (m0 : ℝ) + 1 := by
        exact_mod_cast hcard_le
      linarith
    have h2 : (((Finset.Ico 0 (t - 1)).filter (fun k => ¬ k ≤ m0)).card : ℝ) * (1 / (T : ℝ)) ≤ 1 := by
      have : (((Finset.Ico 0 (t - 1)).filter (fun k => ¬ k ≤ m0)).card : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast hcard_gt
      have := mul_le_mul_of_nonneg_right this (one_div_nonneg.mpr hT_pos.le)
      field_simp [hT_pos.ne'] at this ⊢
      linarith
    have h2m : 2 * (m0 : ℝ) ≤ 2 * Real.log ((T : ℝ) * Real.sqrt n) / (1 - s) := by
      calc 2 * (m0 : ℝ)
          ≤ 2 * (Real.log ((T : ℝ) * Real.sqrt n) / (1 - s)) := by linarith
        _ = 2 * Real.log ((T : ℝ) * Real.sqrt n) / (1 - s) := by ring
    linarith [hsplit, h1, h2, h2m]

lemma dda_log_two_gt : (0.69 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

lemma dda_claim5_small_T {n : ℕ} (hn : 2 ≤ n) {T : ℕ} (hT : 2 ≤ T) (hT_le4 : T ≤ 4)
    {L R gg : ℝ} (hL : 0 < L) (hR : 0 < R) (hgg_pos : 0 < gg) (hgg_le : gg ≤ 1)
    {alpha : ℕ → ℝ} (ha_pos : ∀ t, 0 < alpha t)
    (ha_le : ∀ t, alpha t ≤ R * Real.sqrt gg / (4 * L))
    {dev : ℕ → Fin n → ℝ}
    (hdev_lin : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin n, dev t j ≤ 2 * L * ((t - 1 : ℕ) : ℝ))
    (i : Fin n) {lhs t1 : ℝ}
    (hmast : lhs ≤ t1 +
      (L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
      (2 * L / ((n : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n, alpha (t - 1) * dev t j +
      (L / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dev t i)
    (ht1 : t1 ≤ 4 * (R * L / Real.sqrt T) / Real.sqrt gg) :
    lhs ≤ 8 * (R * L / Real.sqrt T) * (Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gg) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsqg_pos : 0 < Real.sqrt gg := Real.sqrt_pos.mpr hgg_pos
  have hsqg_le1 : Real.sqrt gg ≤ 1 := by rw [Real.sqrt_le_iff]; exact ⟨zero_le_one, by linarith⟩
  let cc : ℝ := R * Real.sqrt gg / (4 * L)
  have htri : ∑ t ∈ Finset.Icc 1 T, ((t - 1 : ℕ) : ℝ) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
    have hnat : 2 * ∑ t ∈ Finset.Icc 1 T, (t - 1) = T * (T - 1) := by
      have hshift : ∑ t ∈ Finset.Icc 1 T, (t - 1) = ∑ k ∈ Finset.range T, k :=
        Finset.sum_nbij' (fun t => t - 1) (fun k => k + 1)
          (fun t ht => by simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega)
          (fun k hk => by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
          (fun t ht => by simp only [Finset.mem_Icc] at ht; omega)
          (fun _ _ => by omega)
          (fun _ _ => rfl)
      rw [hshift, mul_comm 2, Finset.sum_range_id_mul_two, mul_comm]
    have hreal : 2 * ∑ t ∈ Finset.Icc 1 T, ((t - 1 : ℕ) : ℝ) = (T : ℝ) * ((T : ℝ) - 1) := by
      have := congr_arg (fun k : ℕ => (k : ℝ)) hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ T)] at this
      exact this
    linarith
  have ha_sum : ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) ≤ cc * (T : ℝ) := by
    calc ∑ t ∈ Finset.Icc 1 T, alpha (t - 1)
        ≤ ∑ _t ∈ Finset.Icc 1 T, cc := Finset.sum_le_sum fun t _ => ha_le (t - 1)
      _ = cc * (T : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hdev_sum : ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * (2 * L * ((t - 1 : ℕ) : ℝ)) ≤
      cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2) := by
    calc ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * (2 * L * ((t - 1 : ℕ) : ℝ))
        ≤ ∑ t ∈ Finset.Icc 1 T, cc * (2 * L) * ((t - 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun t _ => by
            have := mul_le_mul_of_nonneg_right (ha_le (t - 1))
              (show 0 ≤ 2 * L * ((t - 1 : ℕ) : ℝ) by positivity)
            linarith
      _ = cc * (2 * L) * ∑ t ∈ Finset.Icc 1 T, ((t - 1 : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2) := by rw [htri]
  have ht2 : (L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) ≤
      (L ^ 2 / (2 * (T : ℝ))) * (cc * (T : ℝ)) :=
    mul_le_mul_of_nonneg_left ha_sum (by positivity)
  have ht3 : (2 * L / ((n : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n, alpha (t - 1) * dev t j ≤
      (2 * L / (T : ℝ)) * (cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2)) := by
    have hs : ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n, alpha (t - 1) * dev t j ≤
        (n : ℝ) * (cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2)) := by
      calc ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n, alpha (t - 1) * dev t j
          ≤ ∑ t ∈ Finset.Icc 1 T, ∑ _j : Fin n, alpha (t - 1) * (2 * L * ((t - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hdev_lin t ht j) (ha_pos (t - 1)).le
        _ = (n : ℝ) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * (2 * L * ((t - 1 : ℕ) : ℝ)) := by
            have hc : ∀ t : ℕ, ∑ _j : Fin n, alpha (t - 1) * (2 * L * ((t - 1 : ℕ) : ℝ)) =
                (n : ℝ) * (alpha (t - 1) * (2 * L * ((t - 1 : ℕ) : ℝ))) := fun t => by
              simp [Finset.sum_const, nsmul_eq_mul]
            simp_rw [hc, ← Finset.mul_sum]
        _ ≤ (n : ℝ) * (cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2)) :=
            mul_le_mul_of_nonneg_left hdev_sum hn_pos.le
    have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * L / ((n : ℝ) * (T : ℝ)) by positivity)
    exact hmul.trans_eq (by field_simp [hn_pos.ne', hT_pos.ne'])
  have ht4 : (L / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dev t i ≤
      (L / (T : ℝ)) * (cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2)) :=
    mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hdev_lin t ht i) (ha_pos (t - 1)).le).trans hdev_sum)
      (by positivity)
  let B : ℝ := (1 / (8 * Real.sqrt T)) * (T : ℝ) + (3 / (2 * Real.sqrt T)) * ((T : ℝ) * ((T : ℝ) - 1) / 2)
  have heq_r : (L ^ 2 / (2 * (T : ℝ))) * (cc * (T : ℝ)) +
      (2 * L / (T : ℝ)) * (cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2)) +
      (L / (T : ℝ)) * (cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2)) =
      (R * L / Real.sqrt T) * Real.sqrt gg * B := by
    have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    have ha : (L ^ 2 / (2 * (T : ℝ))) * (cc * (T : ℝ)) =
        (R * L / Real.sqrt T) * Real.sqrt gg * ((1 / (8 * Real.sqrt T)) * (T : ℝ)) := by
      dsimp [cc]
      calc _ = (R * L * Real.sqrt gg / 8) := by field_simp [hL.ne', hT_pos.ne']; ring
        _ = (R * L * Real.sqrt gg / 8) * ((T : ℝ) / (Real.sqrt T * Real.sqrt T)) := by
            rw [hsq, div_self hT_pos.ne', mul_one]
        _ = _ := by ring
    have hb : (2 * L / (T : ℝ)) * (cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2)) +
        (L / (T : ℝ)) * (cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2)) =
        (R * L / Real.sqrt T) * Real.sqrt gg * ((3 / (2 * Real.sqrt T)) * ((T : ℝ) * ((T : ℝ) - 1) / 2)) := by
      dsimp [cc]
      calc _ = (3 * R * L * Real.sqrt gg / 4) * ((T : ℝ) - 1) := by field_simp [hL.ne', hT_pos.ne']; ring
        _ = (3 * R * L * Real.sqrt gg / 4) * (((T : ℝ) * ((T : ℝ) - 1)) / (Real.sqrt T * Real.sqrt T)) := by
            rw [hsq, mul_div_cancel_left₀ _ hT_pos.ne']
        _ = _ := by ring
    dsimp [B]; rw [mul_add, ← ha, ← hb]; ring
  have hcoeff : 4 + B ≤ 8 * Real.log ((T : ℝ) * Real.sqrt 2) := by
    have hlog2 := dda_log_two_gt
    have hsim : B = Real.sqrt T * (1 / 8 + 3 * ((T : ℝ) - 1) / 4) := by
      have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
      dsimp [B]; field_simp [hsqT_pos.ne']; nlinarith [hsq]
    rw [hsim]
    interval_cases T
    · have hl : Real.log ((2 : ℕ) * Real.sqrt 2) = (3 / 2 : ℝ) * Real.log 2 := by
        push_cast; rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne',
          Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [hl]; norm_num
      have hsq2 : Real.sqrt 2 ≤ 1.42 := by rw [Real.sqrt_le_iff]; norm_num
      linarith
    · have hl : Real.log ((3 : ℕ) * Real.sqrt 2) = Real.log 3 + Real.log 2 / 2 := by
        push_cast; rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne',
          Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hlog3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
      rw [hl]; norm_num
      have hsq3 : Real.sqrt 3 ≤ 1.74 := by rw [Real.sqrt_le_iff]; norm_num
      linarith
    · have hl : Real.log ((4 : ℕ) * Real.sqrt 2) = (5 / 2 : ℝ) * Real.log 2 := by
        push_cast
        have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne', h4, Real.log_pow,
          Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast; ring
      rw [hl]; norm_num
      have hsq4 : Real.sqrt 4 = 2 := by norm_num
      linarith
  have hlog_mono : Real.log ((T : ℝ) * Real.sqrt 2) ≤ Real.log ((T : ℝ) * Real.sqrt n) :=
    Real.log_le_log (mul_pos hT_pos (Real.sqrt_pos.mpr (by norm_num)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hn)) hT_pos.le)
  have hB_nn : 0 ≤ B := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    dsimp [B]; positivity
  have hsg : Real.sqrt gg ≤ 1 / Real.sqrt gg := by
    rw [le_div_iff₀ hsqg_pos]; nlinarith [hsqg_le1]
  have hfin : 4 / Real.sqrt gg + Real.sqrt gg * B ≤ 8 * Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gg := by
    calc 4 / Real.sqrt gg + Real.sqrt gg * B
        ≤ 4 / Real.sqrt gg + (1 / Real.sqrt gg) * B :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hsg hB_nn)
      _ = (4 + B) / Real.sqrt gg := by ring
      _ ≤ (8 * Real.log ((T : ℝ) * Real.sqrt 2)) / Real.sqrt gg :=
          div_le_div_of_nonneg_right hcoeff hsqg_pos.le
      _ ≤ 8 * Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gg :=
          div_le_div_of_nonneg_right (by linarith) hsqg_pos.le
  have hmul_f := mul_le_mul_of_nonneg_left hfin (show 0 ≤ R * L / Real.sqrt T by positivity)
  have heq_r2 : (L ^ 2 / (2 * (T : ℝ))) * (cc * (T : ℝ)) +
      (2 * L / (T : ℝ)) * (cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2)) +
      (L / (T : ℝ)) * (cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2)) =
      (R * L / Real.sqrt T) * (Real.sqrt gg * B) :=
    heq_r.trans (by ring)
  calc lhs
      ≤ t1 + ((L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
          (2 * L / ((n : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n, alpha (t - 1) * dev t j +
          (L / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dev t i) := by linarith [hmast]
    _ ≤ 4 * (R * L / Real.sqrt T) / Real.sqrt gg +
          ((L ^ 2 / (2 * (T : ℝ))) * (cc * (T : ℝ)) +
           (2 * L / (T : ℝ)) * (cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2)) +
           (L / (T : ℝ)) * (cc * (2 * L) * ((T : ℝ) * ((T : ℝ) - 1) / 2))) :=
        add_le_add ht1 (add_le_add (add_le_add ht2 ht3) ht4)
    _ = (R * L / Real.sqrt T) * (4 / Real.sqrt gg + Real.sqrt gg * B) := by rw [heq_r2]; ring
    _ ≤ (R * L / Real.sqrt T) * (8 * Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gg) := hmul_f
    _ = 8 * (R * L / Real.sqrt T) * (Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gg) := by ring

-- === MODULE: M03_Part.lean ===
def claim_3 : Prop :=
  ∀ (n d : ℕ) (hn : 2 ≤ n)
    (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    dda_IsProxSetup nrm X psi grad_psi →
    ∀ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L R : ℝ), 0 < L → 0 < R →
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    (∀ i, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ L * nrm (a - b)) →
    (∀ i, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ L) →
    ∀ (P : Matrix (Fin n) (Fin n) ℝ), dda_IsDoublyStochastic P → dda_sigma2 hn P < 1 →
    ∀ (alpha : ℕ → ℝ),
      (∀ t : ℕ, 1 ≤ t → alpha t = R * Real.sqrt (1 - dda_sigma2 hn P) /
        (4 * L * Real.sqrt (t : ℝ))) →
    ∀ (x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)),
      dda_IsDDARunFrom1 X psi f P alpha x z g →
      ∀ (T : ℕ), 1 ≤ T →
      ∀ x_star ∈ X, psi x_star ≤ R ^ 2 →
      ∀ i : Fin n,
        dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star ≤
          8 * (R * L / Real.sqrt T) *
            (Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt (1 - dda_sigma2 hn P))

private lemma dda_claim5_core
    (n d : ℕ) (hn : 2 ≤ n)
    (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hp : dda_IsProxSetup nrm X psi grad_psi)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L R : ℝ) (hL : 0 < L) (hR : 0 < R)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hlip : ∀ i, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ L * nrm (a - b))
    (hsg : ∀ i, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ L)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : dda_IsDoublyStochastic P) (hgap : dda_sigma2 hn P < 1)
    (alpha : ℕ → ℝ)
    (halpha : ∀ t : ℕ, alpha t = R * Real.sqrt (1 - dda_sigma2 hn P) /
      (4 * L * Real.sqrt (max 1 t : ℝ)))
    (x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d))
    (hrun : dda_IsDDARun X psi f P alpha x z g)
    (T : ℕ) (hT : 1 ≤ T)
    (x_star : EuclideanSpace ℝ (Fin d)) (hx_star : x_star ∈ X) (hpsi_le : psi x_star ≤ R ^ 2)
    (i : Fin n) :
    dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star ≤
      8 * (R * L / Real.sqrt T) *
        (Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt (1 - dda_sigma2 hn P)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hs_nn : 0 ≤ dda_sigma2 hn P := dda_sigma2_nonneg hn P
  let gap : ℝ := 1 - dda_sigma2 hn P
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  have hgap_le_one : gap ≤ 1 := by dsimp [gap]; linarith
  have hsqg_pos : 0 < Real.sqrt gap := Real.sqrt_pos.mpr hgap_pos
  have hsqg_le_one : Real.sqrt gap ≤ 1 := by
    rw [Real.sqrt_le_iff]; exact ⟨zero_le_one, by simpa using hgap_le_one⟩
  have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsqn_ge : Real.sqrt 2 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by norm_cast)
  have ha_pos : ∀ t : ℕ, 0 < alpha t := by
    intro t; rw [halpha t]
    have : (0 : ℝ) < max 1 (t : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  have ha_anti : Antitone alpha := by
    intro a b hab
    rw [halpha a, halpha b]
    apply div_le_div_of_nonneg_left (by positivity)
    · have : (0 : ℝ) < max 1 (a : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
      positivity
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.sqrt_le_sqrt
      exact max_le_max_left 1 (Nat.cast_le.mpr hab)
  have haT : alpha T = R * Real.sqrt gap / (4 * L * Real.sqrt T) := by
    rw [halpha T]
    have hmax : max (1 : ℝ) (T : ℝ) = (T : ℝ) := max_eq_right (by exact_mod_cast hT)
    rw [hmax]
  -- Case T = 1 directly from strong convexity of psi at 0
  by_cases hT1 : T = 1
  · subst hT1
    have hx1 : x 1 i = 0 := dda_proj_zero hp (ha_pos 0) (by simpa [hrun.1 i] using hrun.2.2.2 1 le_rfl i)
    have hrun1 : dda_runAvg x 1 i = 0 := by simp [dda_runAvg, hx1]
    have h0_proj : dda_IsProj X psi 0 1 0 :=
      ⟨hp.2.2.2.1, fun y hy => by simp [hp.2.2.2.2.2.2.2]; exact hp.2.2.2.2.2.2.1 y hy⟩
    have hcoer := dda_proj_quad_growth hp one_pos h0_proj hx_star
    simp only [inner_zero_left, zero_add, hp.2.2.2.2.2.2.2, zero_sub,
      dda_norm_neg hp.1, div_one, mul_one] at hcoer
    have hnx : nrm x_star ≤ Real.sqrt 2 * R := by
      have hsq : nrm x_star ^ 2 ≤ (Real.sqrt 2 * R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have : (1 / 2 : ℝ) * nrm x_star ^ 2 ≤ R ^ 2 := by linarith
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) hR.le)
    have hdiff_le : dda_avgFun f 0 - dda_avgFun f x_star ≤ Real.sqrt 2 * R * L := by
      have h1 := (abs_le.mp (dda_avgFun_lip_on (by omega) hlip hp.2.2.2.1 hx_star)).2
      rw [zero_sub, dda_norm_neg hp.1] at h1
      have h2 := mul_le_mul_of_nonneg_left hnx hL.le
      linarith
    have hlog_lb : Real.log 2 / 2 ≤ Real.log ((1 : ℝ) * Real.sqrt n) := by
      have h1 : Real.log (Real.sqrt 2) ≤ Real.log (Real.sqrt n) :=
        Real.log_le_log (Real.sqrt_pos.mpr (by norm_num)) hsqn_ge
      rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
      simpa using h1
    have hsqrt2_lt : Real.sqrt 2 ≤ 4 * Real.log 2 := by
      have hlog := dda_log_two_gt
      have hsq2 : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_iff]; norm_num
      linarith
    rw [hrun1]
    have hrhs_ge : 8 * (R * L / Real.sqrt 1) * (Real.log ((1 : ℝ) * Real.sqrt n) / Real.sqrt gap) ≥
        4 * Real.log 2 * R * L := by
      simp only [Real.sqrt_one, div_one]
      have h1 : Real.log ((1 : ℝ) * Real.sqrt n) / Real.sqrt gap ≥ Real.log 2 / 2 := by
        calc Real.log ((1 : ℝ) * Real.sqrt n) / Real.sqrt gap
            ≥ Real.log ((1 : ℝ) * Real.sqrt n) / 1 :=
              div_le_div_of_nonneg_left (le_trans (by linarith [dda_log_two_gt]) hlog_lb)
                hsqg_pos hsqg_le_one
          _ ≥ Real.log 2 / 2 := by linarith
      nlinarith [mul_pos hR hL]
    nlinarith [mul_pos hR hL]
  -- Case T >= 2: apply Theorem 1 + mixing bounds
  have hT2 : 2 ≤ T := by omega
  have hmaster := dda_thm1_onX (by omega) hp hL.le hconv hlip hsg hP
    ha_pos ha_anti hrun hT hx_star i
  have hterm1 : psi x_star / ((T : ℝ) * alpha T) ≤
      4 * (R * L / Real.sqrt T) / Real.sqrt gap := by
    rw [haT]
    have heq : R ^ 2 / ((T : ℝ) * (R * Real.sqrt gap / (4 * L * Real.sqrt T))) =
        4 * (R * L / Real.sqrt T) / Real.sqrt gap := by
      have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
      field_simp [hR.ne', hL.ne', hT_pos.ne', hsqT_pos.ne', hsqg_pos.ne']
      nlinarith [hsq]
    rw [← heq]
    exact div_le_div_of_nonneg_right hpsi_le (mul_pos hT_pos (by rw [← haT]; exact ha_pos T)).le
  have hdev_linear : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin n,
      dda_dualNorm nrm (dda_zBar z t - z t j) ≤ 2 * L * ((t - 1 : ℕ) : ℝ) := by
    intro t ht j
    have h1 := dda_z_dev_bound_onX (by omega) hp.1 hL.le hsg hP hrun (Finset.mem_Icc.mp ht).1 j
    calc dda_dualNorm nrm (dda_zBar z t - z t j)
        ≤ L * ∑ k ∈ Finset.Ico 0 (t - 1), ∑ l : Fin n, |(P ^ k) j l - 1 / (n : ℝ)| := h1
      _ ≤ L * ∑ _k ∈ Finset.Ico 0 (t - 1), (2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ => dda_ds_l1_le_two (by omega) (dda_ds_pow hP k) j) hL.le
      _ = 2 * L * ((t - 1 : ℕ) : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hdev_mix : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin n,
      dda_dualNorm nrm (dda_zBar z t - z t j) ≤
        L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3) := by
    intro t ht j
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    exact le_trans (dda_z_dev_bound_onX (by omega) hp.1 hL.le hsg hP hrun ht1 j)
      (mul_le_mul_of_nonneg_left (dda_mixing_sum_le j hn hT htT hP hgap) hL.le)
  let c0 : ℝ := R * Real.sqrt gap / (4 * L)
  have hc0_pos : 0 < c0 := by positivity
  have halpha_le_c0 : ∀ t : ℕ, alpha t ≤ c0 := fun t => by
    have := ha_anti (Nat.zero_le t); rw [halpha 0] at this; simpa [c0, gap] using this
  have hlog_ge_base : Real.log ((T : ℝ) * Real.sqrt n) ≥ Real.log ((T : ℝ) * Real.sqrt 2) :=
    Real.log_le_log (mul_pos hT_pos (Real.sqrt_pos.mpr (by norm_num)))
      (mul_le_mul_of_nonneg_left hsqn_ge hT_pos.le)
  have hsum_alpha_simp : ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) ≤ c0 * (1 + 2 * Real.sqrt T) := by
    have heq_s : ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) =
        alpha 0 + ∑ t ∈ Finset.Icc 1 (T - 1), alpha t := by
      rw [show Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]; simp only [Nat.sub_self]
      congr 1
      refine Finset.sum_nbij' (fun t => t - 1) (fun t => t + 1)
        (fun t ht => by simp only [Finset.mem_Icc] at ht ⊢; omega)
        (fun t ht => by simp only [Finset.mem_Icc] at ht ⊢; omega)
        (fun t ht => by simp only [Finset.mem_Icc] at ht; omega)
        (fun t ht => by simp only [Finset.mem_Icc] at ht; omega)
        (fun _ _ => rfl)
    have h0 : alpha 0 = c0 := by rw [halpha 0]; simp [c0, gap]
    have hrest : ∑ t ∈ Finset.Icc 1 (T - 1), alpha t =
        c0 * ∑ t ∈ Finset.Icc 1 (T - 1), (1 / Real.sqrt t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [halpha t, max_eq_right (by exact_mod_cast (Finset.mem_Icc.mp ht).1)]
      dsimp [c0]; ring
    have hs1 := dda_sum_inv_sqrt_le (show 1 ≤ T - 1 by omega)
    have hs2 : Real.sqrt ((T - 1 : ℕ) : ℝ) ≤ Real.sqrt T :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : T - 1 ≤ T))
    have hsum_alpha_2 : ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) ≤ c0 * (2 * Real.sqrt T) := by
      rw [heq_s, h0, hrest]
      nlinarith
    -- Keep exact 2 * sqrt T bound!
    have htmp : c0 * (2 * Real.sqrt T) ≤ c0 * (1 + 2 * Real.sqrt T) := by linarith
    exact le_trans hsum_alpha_2 htmp
  -- Direct bound for T = 2, 3, 4 vs T >= 5
  by_cases hT5 : 5 ≤ T
  · have hlog_ge : (1.75 : ℝ) ≤ Real.log ((T : ℝ) * Real.sqrt n) := by
      have h1 : (5 : ℝ) * Real.sqrt 2 ≤ (T : ℝ) * Real.sqrt n := by
        have hT5r : (5 : ℝ) ≤ T := by exact_mod_cast hT5
        nlinarith [Real.sqrt_nonneg 2]
      have h2 : Real.log ((5 : ℝ) * Real.sqrt 2) ≤ Real.log ((T : ℝ) * Real.sqrt n) :=
        Real.log_le_log (by positivity) h1
      have h3 : (1.75 : ℝ) ≤ Real.log ((5 : ℝ) * Real.sqrt 2) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have h1 : Real.exp 1.75 ^ 2 = Real.exp 3.5 := by rw [← Real.exp_nat_mul]; norm_num
        have h2 : Real.exp 3.5 ^ 2 = (Real.exp 1) ^ 7 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        have h3' : (Real.exp 1) ^ 7 < (2.72 : ℝ) ^ 7 :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        have h4 : (2.72 : ℝ) ^ 7 < (50 : ℝ) ^ 2 := by norm_num
        have h5 : Real.exp 3.5 < 50 := by
          have hsq' : Real.exp 3.5 ^ 2 < (50 : ℝ) ^ 2 := by
            rw [h2]; exact lt_trans h3' h4
          exact lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0 : ℝ) ≤ 50) hsq'
        have h6 : ((5 : ℝ) * Real.sqrt 2) ^ 2 = 50 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        have hsq : Real.exp 1.75 ^ 2 < ((5 : ℝ) * Real.sqrt 2) ^ 2 := by linarith
        exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq).le
      linarith
    -- Tight sum_alpha <= c0 * (2 * sqrt T) via sum_{t=1}^{T-1} 1/sqrt(t) <= 2*sqrt(T-1) - 1
    have hsum_alpha_tight : ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) ≤ c0 * (2 * Real.sqrt T) := by
      have heq_s : ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) =
          alpha 0 + ∑ t ∈ Finset.Icc 1 (T - 1), alpha t := by
        rw [show Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]; simp only [Nat.sub_self]
        congr 1
        refine Finset.sum_nbij' (fun t => t - 1) (fun t => t + 1)
          (fun t ht => by simp only [Finset.mem_Icc] at ht ⊢; omega)
          (fun t ht => by simp only [Finset.mem_Icc] at ht ⊢; omega)
          (fun t ht => by simp only [Finset.mem_Icc] at ht; omega)
          (fun t ht => by simp only [Finset.mem_Icc] at ht; omega)
          (fun _ _ => rfl)
      have h0 : alpha 0 = c0 := by rw [halpha 0]; simp [c0, gap]
      have hrest : ∑ t ∈ Finset.Icc 1 (T - 1), alpha t =
          c0 * ∑ t ∈ Finset.Icc 1 (T - 1), (1 / Real.sqrt t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [halpha t, max_eq_right (by exact_mod_cast (Finset.mem_Icc.mp ht).1)]
        dsimp [c0]; ring
      have hs1 := dda_sum_inv_sqrt_le (show 1 ≤ T - 1 by omega)
      have hs2 : Real.sqrt ((T - 1 : ℕ) : ℝ) ≤ Real.sqrt T :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : T - 1 ≤ T))
      rw [heq_s, h0, hrest]
      nlinarith
    have hM_nn : 0 ≤ L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3) := by positivity
    have ht3 : (2 * L / ((n : ℝ) * (T : ℝ))) *
        ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
          alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) ≤
        (2 * L / (T : ℝ)) * (L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3)) *
          ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) := by
      have hs : ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
          alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) ≤
          (n : ℝ) * (L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3)) *
            ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) := by
        calc ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
              alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j)
            ≤ ∑ t ∈ Finset.Icc 1 T, ∑ _j : Fin n,
              alpha (t - 1) * (L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3)) :=
              Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hdev_mix t ht j) (ha_pos (t - 1)).le
          _ = (n : ℝ) * (L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3)) *
                ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) := by
              have hc : ∀ t : ℕ, ∑ _j : Fin n, alpha (t - 1) * (L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3)) =
                  ((n : ℝ) * (L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3))) * alpha (t - 1) := by
                intro t; simp [Finset.sum_const, nsmul_eq_mul]; ring
              simp_rw [hc, ← Finset.mul_sum]
      have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * L / ((n : ℝ) * (T : ℝ)) by positivity)
      have heq : 2 * L / ((n : ℝ) * (T : ℝ)) * ((n : ℝ) * (L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3)) *
          ∑ t ∈ Finset.Icc 1 T, alpha (t - 1)) =
          (2 * L / (T : ℝ)) * (L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3)) *
            ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) := by
        field_simp [hn_pos.ne', hT_pos.ne']
      linarith
    have ht4 : (L / (T : ℝ)) *
        ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i) ≤
        (L / (T : ℝ)) * (L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3)) *
          ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) := by
      have hs : ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i) ≤
          (L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3)) *
            ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t ht => by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hdev_mix t ht i) (ha_pos (t - 1)).le
      have := mul_le_mul_of_nonneg_left hs (show 0 ≤ L / (T : ℝ) by positivity)
      linarith
    have ht234 : (L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
        (2 * L / ((n : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
          alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) +
        (L / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i) ≤
        L ^ 2 / (T : ℝ) * (6 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 9.5) *
          (c0 * (2 * Real.sqrt T)) := by
      have h1 : (L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
          (2 * L / (T : ℝ)) * (L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3)) *
            ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
          (L / (T : ℝ)) * (L * (2 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 3)) *
            ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) =
          L ^ 2 / (T : ℝ) * (6 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 9.5) *
            ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) := by ring
      have h2 := mul_le_mul_of_nonneg_left hsum_alpha_tight
        (show 0 ≤ L ^ 2 / (T : ℝ) * (6 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 9.5) by positivity)
      linarith
    have hprod_eq : L ^ 2 / (T : ℝ) * c0 * Real.sqrt T = (R * L / Real.sqrt T) * (Real.sqrt gap / 4) := by
      dsimp [c0]
      have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
      calc L ^ 2 / (T : ℝ) * (R * Real.sqrt gap / (4 * L)) * Real.sqrt T
          = (R * L * Real.sqrt gap / 4) * (Real.sqrt T / (T : ℝ)) := by field_simp [hL.ne', hT_pos.ne']
        _ = (R * L * Real.sqrt gap / 4) * (1 / Real.sqrt T) := by
            congr 1; rw [div_eq_div_iff hT_pos.ne' hsqT_pos.ne', one_mul, hsq]
        _ = (R * L / Real.sqrt T) * (Real.sqrt gap / 4) := by ring
    have hfinal_num : 4 / Real.sqrt gap + (1 / 2 : ℝ) * (6 * Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gap + 9.5 * Real.sqrt gap) ≤
        8 * Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gap := by
      have hsg_le : Real.sqrt gap ≤ 1 / Real.sqrt gap := by
        rw [le_div_iff₀ hsqg_pos, ← sq, Real.sq_sqrt hgap_pos.le]; exact hgap_le_one
      have h1 : (9.5 : ℝ) * Real.sqrt gap ≤ 9.5 / Real.sqrt gap := by
        calc (9.5 : ℝ) * Real.sqrt gap ≤ 9.5 * (1 / Real.sqrt gap) :=
              mul_le_mul_of_nonneg_left hsg_le (by norm_num)
          _ = 9.5 / Real.sqrt gap := by ring
      have h2 : (8.75 : ℝ) ≤ 5 * Real.log ((T : ℝ) * Real.sqrt n) := by linarith
      have h3 := div_le_div_of_nonneg_right h2 hsqg_pos.le
      have hA : (8.75 : ℝ) / Real.sqrt gap = 4 / Real.sqrt gap + (1 / 2 : ℝ) * (9.5 / Real.sqrt gap) := by ring
      have hB : (5 * Real.log ((T : ℝ) * Real.sqrt n)) / Real.sqrt gap =
          8 * Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gap - (1 / 2 : ℝ) * (6 * Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gap) := by ring
      linarith
    have hstep_comb : L ^ 2 / (T : ℝ) * (6 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 9.5) *
        (c0 * (2 * Real.sqrt T)) =
        (R * L / Real.sqrt T) * ((1 / 2 : ℝ) * (6 * Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gap + 9.5 * Real.sqrt gap)) := by
      have hg_sq : Real.sqrt gap * Real.sqrt gap = gap := Real.mul_self_sqrt hgap_pos.le
      have hgs : (6 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 9.5) * Real.sqrt gap =
          6 * Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gap + 9.5 * Real.sqrt gap := by
        rw [add_mul]; congr 1
        rw [div_mul_eq_mul_div, div_eq_div_iff hgap_pos.ne' hsqg_pos.ne']
        calc 6 * Real.log ((T : ℝ) * Real.sqrt n) * Real.sqrt gap * Real.sqrt gap
            = 6 * Real.log ((T : ℝ) * Real.sqrt n) * (Real.sqrt gap * Real.sqrt gap) := by ring
          _ = 6 * Real.log ((T : ℝ) * Real.sqrt n) * gap := by rw [hg_sq]
      calc L ^ 2 / (T : ℝ) * (6 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 9.5) *
            (c0 * (2 * Real.sqrt T))
          = (L ^ 2 / (T : ℝ) * c0 * Real.sqrt T) * (2 * (6 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 9.5)) := by ring
        _ = (R * L / Real.sqrt T) * ((1 / 2 : ℝ) * ((6 * Real.log ((T : ℝ) * Real.sqrt n) / gap + 9.5) * Real.sqrt gap)) := by
            rw [hprod_eq]; ring
        _ = _ := by rw [hgs]
    have hmul_f := mul_le_mul_of_nonneg_left hfinal_num (show 0 ≤ R * L / Real.sqrt T by positivity)
    have hsum_bd : (L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
        (2 * L / ((n : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
          alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) +
        (L / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i) ≤
        (R * L / Real.sqrt T) * ((1 / 2 : ℝ) * (6 * Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gap + 9.5 * Real.sqrt gap)) :=
      ht234.trans (le_of_eq hstep_comb)
    calc dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star
        ≤ psi x_star / ((T : ℝ) * alpha T) +
            ((L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
             (2 * L / ((n : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
               alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) +
             (L / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i)) := by
          simpa only [add_assoc] using hmaster
      _ ≤ 4 * (R * L / Real.sqrt T) / Real.sqrt gap +
            (R * L / Real.sqrt T) * ((1 / 2 : ℝ) * (6 * Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gap + 9.5 * Real.sqrt gap)) :=
          add_le_add hterm1 hsum_bd
      _ = (R * L / Real.sqrt T) * (4 / Real.sqrt gap +
            (1 / 2 : ℝ) * (6 * Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gap + 9.5 * Real.sqrt gap)) := by ring
      _ ≤ (R * L / Real.sqrt T) * (8 * Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gap) := hmul_f
      _ = 8 * (R * L / Real.sqrt T) * (Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt gap) := by
          rw [mul_div_assoc (8 : ℝ), mul_left_comm, ← mul_assoc]
  · -- Small T in {2, 3, 4}: use linear deviation bound 2 * L * (t - 1)
    have hT_le4 : T ≤ 4 := by omega
    exact dda_claim5_small_T hn (by omega : 2 ≤ T) hT_le4 hL hR hgap_pos hgap_le_one
      ha_pos halpha_le_c0 hdev_linear i hmaster hterm1

theorem prove_claim_3 : claim_3 := by
  intro n d hn nrm X psi grad_psi hp f L R hL hR hconv hlip hsg P hP hgap alpha0 halpha0 x z g hrun0 T hT x_star hx_star hpsi_le i
  let alpha : ℕ → ℝ := fun t => if t = 0 then alpha0 1 else alpha0 t
  have halpha : ∀ t : ℕ, alpha t = R * Real.sqrt (1 - dda_sigma2 hn P) /
      (4 * L * Real.sqrt (max 1 t : ℝ)) := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0; simp [alpha, halpha0 1 le_rfl]
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      simp only [alpha, ht0, ↓reduceIte, halpha0 t ht1,
        max_eq_right (by exact_mod_cast ht1 : (1 : ℝ) ≤ t)]
  have ha1_pos : 0 < alpha0 1 := by
    rw [halpha0 1 le_rfl]; have : 0 < 1 - dda_sigma2 hn P := by linarith
    positivity
  have hrun : dda_IsDDARun X psi f P alpha x z g :=
    dda_IsDDARun_of_from1 hp ha1_pos hrun0
  exact dda_claim5_core n d hn nrm X psi grad_psi hp f L R hL hR hconv hlip hsg
    P hP hgap alpha halpha x z g hrun T hT x_star hx_star hpsi_le i

/-! #### Normalized graph Laplacian and modified stochastic matrix P_n(G) -/

/-- Degree of vertex i in G as a real number. -/
def dda_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) : ℝ :=
  (G.degree i : ℝ)

/-- Maximum degree delta_max of G. -/
def dda_dmax {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  ((Finset.univ.sup (fun i => G.degree i) : ℕ) : ℝ)

/-- Minimum degree delta_min of G (for n >= 1). -/
def dda_dmin {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  ((Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i => G.degree i) : ℕ) : ℝ)

/-- Normalized graph Laplacian L(G) = I - D^{-1/2} A D^{-1/2}. -/
noncomputable def dda_normLap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) -
    (if G.Adj i j then (1 : ℝ) else 0) / (Real.sqrt (G.degree i) * Real.sqrt (G.degree j))

/-- Modified doubly stochastic matrix P_n(G) = I - (1 / (dmax + 1)) (D - A). -/
noncomputable def dda_modStoch {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) -
    ((if i = j then (G.degree i : ℝ) else 0) - (if G.Adj i j then (1 : ℝ) else 0)) /
      (dda_dmax G + 1)

/-- Lazy random walk matrix (1/2) (I + P_n(G)). -/
noncomputable def dda_lazyStoch {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ) + dda_modStoch G)

lemma dda_deg_pos_of_conn {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hconn : G.Connected) (i : Fin n) : 1 ≤ G.degree i := by
  let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : i ≠ j := by
    intro h; dsimp [j] at h; split_ifs at h with h0 <;> (have := congr_arg Fin.val h; dsimp at this; omega)
  have hreach := hconn.preconnected i j
  have hstep : ∀ {a b : Fin n}, G.Walk a b → a ≠ b → 1 ≤ G.degree a := by
    intro a b w hab
    cases w with
    | nil => exact absurd rfl hab
    | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset a _).mpr hadj⟩
  exact hstep hreach.some hne

lemma dda_dmin_le_deg {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) : dda_dmin hn G ≤ (G.degree i : ℝ) := by
  unfold dda_dmin
  exact_mod_cast Finset.inf'_le (fun j => G.degree j) (Finset.mem_univ i)

lemma dda_deg_le_dmax {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) : (G.degree i : ℝ) ≤ dda_dmax G := by
  unfold dda_dmax
  exact_mod_cast Finset.le_sup (f := fun j => G.degree j) (Finset.mem_univ i)

lemma dda_sum_adj_eq_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) : ∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) = (G.degree i : ℝ) := by
  rw [Finset.sum_boole, SimpleGraph.degree]
  norm_cast
  congr 1
  ext j
  simp [G.mem_neighborFinset]

lemma dda_normLap_herm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (dda_normLap G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, dda_normLap, Matrix.of_apply]
  have hadj : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
  have heq : j = i ↔ i = j := eq_comm
  simp [hadj, heq, mul_comm]

lemma dda_modStoch_herm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (dda_modStoch G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, dda_modStoch, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    have hadj : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
    simp [hij, hji, hadj]

lemma dda_modStoch_ds {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    dda_IsDoublyStochastic (dda_modStoch G) := by
  have hd_pos : 0 < dda_dmax G + 1 := by unfold dda_dmax; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [dda_modStoch, Matrix.of_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, G.loopless.1 i, sub_zero]
      rw [sub_nonneg, div_le_one hd_pos]
      exact le_trans (dda_deg_le_dmax G i) (by linarith)
    · simp only [h, ↓reduceIte, zero_sub, neg_div, sub_neg_eq_add]
      split_ifs <;> positivity
  · intro i
    simp only [dda_modStoch, Matrix.of_apply, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [Finset.sum_ite_eq Finset.univ i, Finset.sum_ite_eq Finset.univ i,
      if_pos (Finset.mem_univ i), if_pos (Finset.mem_univ i), dda_sum_adj_eq_deg]
    simp
  · intro j
    have hrow : ∑ i : Fin n, dda_modStoch G j i = 1 := by
      simp only [dda_modStoch, Matrix.of_apply, Finset.sum_sub_distrib, ← Finset.sum_div]
      rw [Finset.sum_ite_eq Finset.univ j, Finset.sum_ite_eq Finset.univ j,
        if_pos (Finset.mem_univ j), if_pos (Finset.mem_univ j), dda_sum_adj_eq_deg]
      simp
    rw [← hrow]
    exact Finset.sum_congr rfl fun i _ => by
      have hm := congr_fun (congr_fun (dda_modStoch_herm G) j) i
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hm

lemma dda_lazyStoch_herm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (dda_lazyStoch G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  have hm := congr_fun (congr_fun (dda_modStoch_herm G) i) j
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hm
  simp only [dda_lazyStoch, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, Matrix.one_apply, eq_comm (a := j) (b := i), hm]

lemma dda_lazyStoch_ds {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    dda_IsDoublyStochastic (dda_lazyStoch G) := by
  have hm := dda_modStoch_ds G
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [dda_lazyStoch, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.one_apply]
    have h1 : 0 ≤ (if i = j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    linarith [hm.1 i j]
  · simp only [dda_lazyStoch, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by
      simp [Matrix.one_apply]
    rw [h1, hm.2.1 i]; norm_num
  · simp only [dda_lazyStoch, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by
      simp [Matrix.one_apply]
    rw [h1, hm.2.2 j]; norm_num

lemma dda_lap_quad_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, 1 ≤ G.degree i) (x : Fin n → ℝ) :
    let y : Fin n → ℝ := fun i => Real.sqrt (G.degree i) * x i
    ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i - x j) ^ 2 else 0) := by
  intro y
  have h1 : ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i =
      ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2 -
      ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then x i * x j else 0) := by
    have hrow : ∀ i : Fin n, y i * ((dda_normLap G).mulVec y) i =
        (G.degree i : ℝ) * (x i) ^ 2 - ∑ j : Fin n, (if G.Adj i j then x i * x j else 0) := by
      intro i
      simp only [dda_normLap, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
        Finset.sum_sub_distrib, mul_sub]
      congr 1
      · rw [Finset.mul_sum, Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul, y]
          have hsq : Real.sqrt (G.degree i) * Real.sqrt (G.degree i) = (G.degree i : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg _)
          calc Real.sqrt (G.degree i) * x i * (Real.sqrt (G.degree i) * x i)
              = (Real.sqrt (G.degree i) * Real.sqrt (G.degree i)) * (x i) ^ 2 := by ring
            _ = (G.degree i : ℝ) * (x i) ^ 2 := by rw [hsq]
        · intro j _ hji; simp [Ne.symm hji]
        · simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hadj
        · simp only [y]
          have hsi : Real.sqrt (G.degree i) ≠ 0 :=
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg i))).ne'
          have hsj : Real.sqrt (G.degree j) ≠ 0 :=
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg j))).ne'
          field_simp [hsi, hsj]
        · simp
    simp_rw [hrow, Finset.sum_sub_distrib]
  have h2 : ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i) ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← dda_sum_adj_eq_deg G i, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i) ^ 2 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x j) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [G.adj_comm j i]
  have h4 : ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i - x j) ^ 2 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i) ^ 2 else 0) +
      ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x j) ^ 2 else 0) -
      2 * ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then x i * x j else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  linarith

lemma dda_normLap_mulVec_sqrt_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, 1 ≤ G.degree i) :
    (dda_normLap G).mulVec (fun i => Real.sqrt (G.degree i)) = 0 := by
  funext i
  simp only [dda_normLap, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
    sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * Real.sqrt (G.degree j) =
      Real.sqrt (G.degree i) := by simp
  have h2 : ∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) /
      (Real.sqrt (G.degree i) * Real.sqrt (G.degree j)) * Real.sqrt (G.degree j) =
      Real.sqrt (G.degree i) := by
    have hsi : Real.sqrt (G.degree i) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg i))).ne'
    have hrw : ∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) /
        (Real.sqrt (G.degree i) * Real.sqrt (G.degree j)) * Real.sqrt (G.degree j) =
        (∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0)) / Real.sqrt (G.degree i) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsj : Real.sqrt (G.degree j) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg j))).ne'
      field_simp [hsi, hsj]
    rw [hrw, dda_sum_adj_eq_deg]
    have hsq : Real.sqrt (G.degree i) * Real.sqrt (G.degree i) = (G.degree i : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    field_simp [hsi]; linarith
  linarith

lemma dda_normLap_eig_bounds {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ i : Fin n, 1 ≤ G.degree i) :
    let hL := dda_normLap_herm G
    (∀ k : Fin (Fintype.card (Fin n)), 0 ≤ hL.eigenvalues₀ k ∧ hL.eigenvalues₀ k ≤ 2) ∧
    hL.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ = 0 := by
  intro hL
  have hquad_bounds : ∀ y : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i ∧
      ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i ≤ 2 * ∑ i : Fin n, (y i) ^ 2 := by
    intro y
    let x : Fin n → ℝ := fun i => y i / Real.sqrt (G.degree i)
    have hy_eq : y = fun i => Real.sqrt (G.degree i) * x i := by
      funext i; dsimp [x]
      have hsi : Real.sqrt (G.degree i) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg i))).ne'
      field_simp [hsi]
    have hq := dda_lap_quad_eq G hdeg x
    rw [← hy_eq] at hq
    constructor
    · rw [hq]; apply mul_nonneg (by norm_num)
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs <;> positivity
    · have hsq_le : ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i - x j) ^ 2 else 0) ≤
          ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then 2 * ((x i) ^ 2 + (x j) ^ 2) else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          split_ifs <;> linarith [sq_nonneg (x i + x j)]
      have hsym : ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x j) ^ 2 else 0) =
          ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i) ^ 2 else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          simp [G.adj_comm j i]
      have hsum_deg : ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i) ^ 2 else 0) =
          ∑ i : Fin n, (y i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hrow : ∑ j : Fin n, (if G.Adj i j then (x i) ^ 2 else 0) = (G.degree i : ℝ) * (x i) ^ 2 := by
          calc ∑ j : Fin n, (if G.Adj i j then (x i) ^ 2 else 0)
              = ∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) * (x i) ^ 2 :=
                Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
            _ = (∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0)) * (x i) ^ 2 := (Finset.sum_mul _ _ _).symm
            _ = (G.degree i : ℝ) * (x i) ^ 2 := by rw [dda_sum_adj_eq_deg]
        rw [hrow]
        dsimp [x]
        have hsq : Real.sqrt (G.degree i) ^ 2 = (G.degree i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        have hdi : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg i; omega)
        rw [div_pow, hsq]; field_simp [hdi]
      have hr : ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then 2 * ((x i) ^ 2 + (x j) ^ 2) else 0) =
          2 * (∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i) ^ 2 else 0) +
               ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x j) ^ 2 else 0)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      linarith
  have hall : ∀ k : Fin (Fintype.card (Fin n)), 0 ≤ hL.eigenvalues₀ k ∧ hL.eigenvalues₀ k ≤ 2 := by
    intro k
    let ek := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k
    let bk := hL.eigenvectorBasis ek
    have hbn : ∑ i : Fin n, (bk i) ^ 2 = 1 := dda_basis_sum_sq hL ek
    have hq : ∑ i : Fin n, bk i * ((dda_normLap G).mulVec bk) i = hL.eigenvalues₀ k := by
      rw [dda_basis_quad_eq hL ek]; exact dda_eig_at hL k
    have hb := hquad_bounds bk
    rw [hq, hbn, mul_one] at hb
    exact hb
  refine ⟨hall, le_antisymm ?_ (hall _).1⟩
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Real.sqrt (G.degree i))
  have hun : 0 < ∑ i : Fin n, (u i) ^ 2 := by
    have : 0 < (u ⟨0, by omega⟩) ^ 2 := by
      change 0 < (Real.sqrt (G.degree ⟨0, by omega⟩)) ^ 2
      exact sq_pos_of_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg ⟨0, by omega⟩)))
    exact lt_of_lt_of_le this (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
  have hge := dda_herm_quad_ge_min (by omega) hL u
  have h0 : (dda_normLap G).mulVec u = 0 := dda_normLap_mulVec_sqrt_deg G hdeg
  rw [h0] at hge
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hge
  nlinarith

lemma dda_modStoch_eig_rel {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, 1 ≤ G.degree i) (x : Fin n → ℝ) :
    let y : Fin n → ℝ := fun i => Real.sqrt (G.degree i) * x i
    ∑ i : Fin n, x i * ((dda_modStoch G).mulVec x) i =
      ∑ i : Fin n, (x i) ^ 2 -
      (1 / (dda_dmax G + 1)) * ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i := by
  intro y
  have hd_pos : 0 < dda_dmax G + 1 := by unfold dda_dmax; positivity
  rw [dda_lap_quad_eq G hdeg x]
  have h1 : ∑ i : Fin n, x i * ((dda_modStoch G).mulVec x) i =
      ∑ i : Fin n, (x i) ^ 2 -
      (1 / (dda_dmax G + 1)) *
        (∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2 -
         ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then x i * x j else 0)) := by
    have hrow : ∀ i : Fin n, x i * ((dda_modStoch G).mulVec x) i =
        (x i) ^ 2 - ((G.degree i : ℝ) * (x i) ^ 2 -
          ∑ j : Fin n, (if G.Adj i j then x i * x j else 0)) / (dda_dmax G + 1) := by
      intro i
      simp only [dda_modStoch, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
        Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div, mul_sub]
      congr 1
      · simp [sq]
      · rw [mul_div_assoc']; congr 1; rw [mul_sub]; congr 1
        · simp [sq]; ring
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [one_div_mul_eq_div, Finset.sum_sub_distrib]
  rw [h1]
  congr 2
  have h2 : ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i) ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← dda_sum_adj_eq_deg G i, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i) ^ 2 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x j) ^ 2 else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp [G.adj_comm j i]
  have h4 : ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i - x j) ^ 2 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i) ^ 2 else 0) +
      ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x j) ^ 2 else 0) -
      2 * ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then x i * x j else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  linarith

-- === MODULE: M04_Part.lean ===
lemma dda_sigma2_symm_eq {n : ℕ} (hn : 2 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : dda_IsDoublyStochastic P) (hH : P.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ (WithLp.toLp 2 (fun _ => (1 : ℝ))) v = 0 →
      |∑ i : Fin n, v i * (P.mulVec v) i| ≤ B * ∑ i : Fin n, (v i) ^ 2) :
    dda_sigma2 hn P ≤ B := by
  have heig_bd : ∀ v : Fin n → ℝ, ∑ i : Fin n, v i = 0 →
      ∑ i : Fin n, (P.mulVec v i) ^ 2 ≤ B ^ 2 * ∑ i : Fin n, (v i) ^ 2 := by
    intro v hv
    let vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hsum_eq : ∑ i : Fin n, (P.mulVec v i) ^ 2 =
        ∑ k : Fin n, (hH.eigenvalues k) ^ 2 * (inner ℝ (hH.eigenvectorBasis k) vE) ^ 2 := by
      have h1 : (Pᴴ * P).mulVec vE = (P * P).mulVec vE := by
        rw [hH.eq]
      rw [← dda_ds_quad_ptp P vE]
      have h2 : ∑ i : Fin n, vE i * ((Pᴴ * P).mulVec vE) i =
          inner ℝ vE (P.toEuclideanLin (P.toEuclideanLin vE)) := by
        rw [hH.eq, ← Matrix.mulVec_mulVec]
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply, mul_comm]
      rw [h2]
      let b := hH.eigenvectorBasis
      have hrepr : vE = ∑ k : Fin n, (inner ℝ (b k) vE) • b k := (b.sum_repr' vE).symm
      have hPv : P.toEuclideanLin vE = ∑ k : Fin n, (hH.eigenvalues k * inner ℝ (b k) vE) • b k := by
        conv_lhs => rw [hrepr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul]
        have hm : P.toEuclideanLin (b k) = hH.eigenvalues k • b k := by
          ext i; simpa [Matrix.toLpLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis k) i
        rw [hm, smul_smul, mul_comm]
      have hPPv : P.toEuclideanLin (P.toEuclideanLin vE) =
          ∑ k : Fin n, ((hH.eigenvalues k) ^ 2 * inner ℝ (b k) vE) • b k := by
        rw [hPv, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul]
        have hm : P.toEuclideanLin (b k) = hH.eigenvalues k • b k := by
          ext i; simpa [Matrix.toLpLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis k) i
        rw [hm, smul_smul]; congr 1; ring
      rw [hPPv, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_right, real_inner_comm vE (b k)]; ring
    have hcomp_bd : ∀ k : Fin n, inner ℝ (hH.eigenvectorBasis k) vE ≠ 0 →
        |hH.eigenvalues k| ≤ B := by
      intro k hk
      let bk := hH.eigenvectorBasis k
      have hones_eig : P.mulVec (WithLp.toLp 2 (fun _ => (1 : ℝ))) =
          (1 : ℝ) • WithLp.toLp 2 (fun _ => (1 : ℝ)) := by
        simpa using dda_ds_mul_ones hP
      by_cases horth_k : inner ℝ (WithLp.toLp 2 (fun _ => (1 : ℝ))) bk = 0
      · have hbn : ∑ i : Fin n, (bk i) ^ 2 = 1 := dda_basis_sum_sq hH k
        have hval : ∑ i : Fin n, bk i * (P.mulVec bk) i = hH.eigenvalues k := dda_basis_quad_eq hH k
        have hq := hbd bk horth_k
        rw [hval, hbn, mul_one] at hq
        exact hq
      · -- bk has nonzero inner product with 1 => eigenvalue of bk must be 1 => impossible for v orth to 1!
        have h1_ev : hH.eigenvalues k = 1 := by
          have h1 : inner ℝ (WithLp.toLp 2 (fun _ => (1 : ℝ))) (P.toEuclideanLin bk) =
              hH.eigenvalues k * inner ℝ (WithLp.toLp 2 (fun _ => (1 : ℝ))) bk := by
            have hm : P.toEuclideanLin bk = hH.eigenvalues k • bk := by
              ext i; simpa [Matrix.toLpLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis k) i
            rw [hm, real_inner_smul_right]
          have h2 : inner ℝ (WithLp.toLp 2 (fun _ => (1 : ℝ))) (P.toEuclideanLin bk) =
              inner ℝ (WithLp.toLp 2 (fun _ => (1 : ℝ))) bk :=
            dda_inner_ones_mulVec hP bk
          exact mul_right_cancel₀ horth_k (by linarith)
        -- If B >= 1 done; else let w := P_1⊥ bk? No, show inner bk vE = 0 contradicts hk!
        by_cases hB1 : 1 ≤ B
        · rw [h1_ev, abs_one]; exact hB1
        · -- Actually, if lambda_k = 1 and there's a 1-eigenvector orthogonal to 1, it violates hbd!
          -- Take u := bk - (c / n) * 1 where c = inner 1 bk
          let oneV : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
          let c := inner ℝ oneV bk
          let w : EuclideanSpace ℝ (Fin n) := bk - (c / (n : ℝ)) • oneV
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have hwo : inner ℝ oneV w = 0 := by
            simp only [w, inner_sub_right, real_inner_smul_right]
            have h11 : inner ℝ oneV oneV = (n : ℝ) := by
              simp only [oneV, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
                mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            rw [h11]; field_simp [hn_pos.ne']; ring
          have hw_eig : P.mulVec w = w := by
            have hb1 : P.mulVec bk = bk := by
              have := hH.mulVec_eigenvectorBasis k; rwa [h1_ev, one_smul] at this
            funext i
            simp only [w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
              mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
              show ∑ j : Fin n, P i j * (c / (n : ℝ)) = c / (n : ℝ) by
                rw [← Finset.sum_mul, hP.2.1 i, one_mul]]
            have hbi := congr_fun hb1 i
            simp only [Matrix.mulVec, dotProduct] at hbi
            have : ∑ j : Fin n, P i j * (bk j) = bk i := hbi
            have hsm : ∑ j : Fin n, P i j * (c / (n : ℝ) * oneV j) = c / (n : ℝ) := by
              simp [oneV, ← Finset.sum_mul, hP.2.1 i]
            linarith
          have hw_bd := hbd w hwo
          rw [hw_eig] at hw_bd
          have hsum_w : ∑ i : Fin n, w i * w i = ∑ i : Fin n, (w i) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by ring
          rw [hsum_w, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hw_bd
          have hw0 : ∑ i : Fin n, (w i) ^ 2 = 0 := by
            have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (w i))
            nlinarith
          have hbk_eq : bk = (c / (n : ℝ)) • oneV := by
            ext i
            have hwi : w i = 0 :=
              sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
                (fun j _ => sq_nonneg (w j))).mp hw0 i (Finset.mem_univ i))
            exact sub_eq_zero.mp hwi
          have hzero_in : inner ℝ bk vE = 0 := by
            rw [hbk_eq, real_inner_smul_left]
            have : inner ℝ oneV vE = 0 := by
              simp [oneV, vE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hv]
            rw [this, mul_zero]
          exact absurd hzero_in hk
    rw [hsum_eq, dda_norm_sq_eq_sum_basis hH vE, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : inner ℝ (hH.eigenvectorBasis k) vE = 0
    · simp [hk]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc (hH.eigenvalues k) ^ 2 = |hH.eigenvalues k| ^ 2 := (sq_abs _).symm
        _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hcomp_bd k hk) 2
  -- Pick eigenvector of Pᴴ * P for eigenvalue sigma_2^2 orthogonal to 1
  let hPtP := (Matrix.posSemidef_conjTranspose_mul_self P).isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let k0 := e ⟨0, by rw [Fintype.card_fin]; omega⟩
  let k1 := e ⟨1, by rw [Fintype.card_fin]; omega⟩
  let oneV : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let b0 := hPtP.eigenvectorBasis k0
  let b1 := hPtP.eigenvectorBasis k1
  have hb0_eig : (Pᴴ * P).mulVec b0 = b0 := by
    have := hPtP.mulVec_eigenvectorBasis k0
    have hev : hPtP.eigenvalues k0 = 1 := by
      rw [dda_eig_at hPtP, dda_ds_ptp_eig0 (by omega) hP]
    rwa [hev, one_smul] at this
  have h1_eig : (Pᴴ * P).mulVec oneV = oneV := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec]
    have h1 : P.mulVec oneV = oneV := dda_ds_mul_ones hP
    rw [h1]; exact dda_ds_mul_ones (dda_ds_transpose hP)
  let lam1 := hPtP.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩
  have hlam1_nn : 0 ≤ lam1 := by
    have := (Matrix.posSemidef_conjTranspose_mul_self P).eigenvalues_nonneg k1
    rwa [dda_eig_at hPtP] at this
  by_cases h11 : lam1 = 1
  · -- Pick nonzero v in span{b0, b1} orthogonal to 1!
    have hne : k0 ≠ k1 := by
      intro h; have := congr_arg (fun k => (e.symm k).val) h; simp [k0, k1] at this
    obtain ⟨c0, c1, horth_v, hv_norm_pos⟩ := dda_exists_orth_in_span2 oneV b0 b1
      (hPtP.eigenvectorBasis.orthonormal.1 k0)
      (hPtP.eigenvectorBasis.orthonormal.1 k1)
      (hPtP.eigenvectorBasis.orthonormal.2 hne)
    let v : EuclideanSpace ℝ (Fin n) := c0 • b0 + c1 • b1
    have hv_sum : ∑ i : Fin n, v i = 0 := by
      simpa [oneV, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using horth_v
    have hv_eig : ∑ i : Fin n, (P.mulVec v i) ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
      rw [← dda_ds_quad_ptp P v]
      have hb1_eig : (Pᴴ * P).mulVec b1 = b1 := by
        have := hPtP.mulVec_eigenvectorBasis k1
        have hev : hPtP.eigenvalues k1 = 1 := (dda_eig_at hPtP _).trans h11
        rwa [hev, one_smul] at this
      have hmv : (Pᴴ * P).mulVec v = v := by
        change (Pᴴ * P).mulVec (c0 • b0.ofLp + c1 • b1.ofLp) = c0 • b0.ofLp + c1 • b1.ofLp
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hb0_eig, hb1_eig]
      rw [hmv]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hle := heig_bd v hv_sum
    have hBsq : 1 ≤ B ^ 2 := by nlinarith
    have : 1 ≤ B := by nlinarith
    exact le_trans (dda_sigma2_le_one hn hP) this
  · -- lam1 < 1 => b1 is orthogonal to 1!
    have hlt1 : lam1 < 1 := lt_of_le_of_ne (by
      rw [← dda_ds_ptp_eig0 (by omega) hP]
      exact hPtP.eigenvalues₀_antitone (by change (0 : ℕ) ≤ 1; omega)) h11
    have hb1_eig : (Pᴴ * P).mulVec b1 = lam1 • b1 := by
      have := hPtP.mulVec_eigenvectorBasis k1
      have hev : hPtP.eigenvalues k1 = lam1 := dda_eig_at hPtP _
      rwa [hev] at this
    have hb1_orth : inner ℝ oneV b1 = 0 := by
      have h1 : inner ℝ oneV ((Pᴴ * P).toEuclideanLin b1) = lam1 * inner ℝ oneV b1 := by
        have hm : (Pᴴ * P).toEuclideanLin b1 = lam1 • b1 := by
          ext i; simpa [Matrix.toLpLin_apply] using congr_fun hb1_eig i
        rw [hm, real_inner_smul_right]
      have h2 : inner ℝ oneV ((Pᴴ * P).toEuclideanLin b1) = inner ℝ oneV b1 := by
        have hsym := (Matrix.posSemidef_conjTranspose_mul_self P).isHermitian
        calc inner ℝ oneV ((Pᴴ * P).toEuclideanLin b1)
            = ∑ i : Fin n, ∑ j : Fin n, (Pᴴ * P) i j * b1 j := by
              simp [oneV, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
                Matrix.toLpLin_apply, Matrix.mulVec]
          _ = ∑ j : Fin n, ∑ i : Fin n, (Pᴴ * P) i j * b1 j := Finset.sum_comm
          _ = ∑ j : Fin n, (∑ i : Fin n, (Pᴴ * P) j i) * b1 j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by
                have hs : (Pᴴ * P) i j = (Pᴴ * P) j i := by
                  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using congr_fun (congr_fun hsym j) i
                rw [hs]
          _ = ∑ j : Fin n, b1 j := Finset.sum_congr rfl fun j _ => by
              have hj := congr_fun h1_eig j
              simpa [oneV, Matrix.mulVec, dotProduct] using congr_arg (· * b1 j) hj
          _ = inner ℝ oneV b1 := by
              simp [oneV, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      nlinarith
    have hsum_b1 : ∑ i : Fin n, b1 i = 0 := by
      simpa [oneV, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using hb1_orth
    have hb1_norm : ∑ i : Fin n, (b1 i) ^ 2 = 1 := dda_basis_sum_sq hPtP k1
    have hval : ∑ i : Fin n, (P.mulVec b1 i) ^ 2 = lam1 := by
      rw [← dda_ds_quad_ptp P b1, hb1_eig]
      calc ∑ i : Fin n, b1 i * (lam1 • b1.ofLp) i
          = lam1 * ∑ i : Fin n, (b1 i) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply]; ring
        _ = lam1 := by rw [hb1_norm, mul_one]
    have hle := heig_bd b1 hsum_b1
    rw [hval, hb1_norm, mul_one] at hle
    unfold dda_sigma2
    exact (Real.sqrt_le_iff).mpr ⟨hB, hle⟩

/-! ### Claim 6: Lemma 3 (Spectral gap bound via normalized Laplacian) -/

/-- Lemma 3 (Section 6.2): Ostrowski bound relating sigma_2(P_n(G)) to L(G). -/
def aux_claim_6 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    let hL := dda_normLap_herm G
    let lam_nm1 := hL.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
    let lam_1 := hL.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩
    dda_sigma2 hn (dda_modStoch G) ≤
      max (1 - dda_dmin (by omega) G / (dda_dmax G + 1) * lam_nm1)
          (dda_dmax G / (dda_dmax G + 1) * lam_1 - 1)

theorem aux_prove_claim_6 : aux_claim_6 := by
  intro n hn G _ hconn hL lam_nm1 lam_1
  have hdeg : ∀ i : Fin n, 1 ≤ G.degree i := dda_deg_pos_of_conn hn hconn
  have hd_pos : 0 < dda_dmax G + 1 := by unfold dda_dmax; positivity
  have hmin_nn : 0 ≤ dda_dmin (by omega) G := by unfold dda_dmin; positivity
  have hmax_nn : 0 ≤ dda_dmax G := by unfold dda_dmax; positivity
  have heigs := dda_normLap_eig_bounds hn G hdeg
  have hlam1_ge : 0 ≤ lam_1 := (heigs.1 _).1
  have hlamnm1_ge : 0 ≤ lam_nm1 := (heigs.1 _).1
  let B : ℝ := max (1 - dda_dmin (by omega) G / (dda_dmax G + 1) * lam_nm1)
                   (dda_dmax G / (dda_dmax G + 1) * lam_1 - 1)
  have hB_nn : 0 ≤ B := by
    have h1 : lam_nm1 ≤ 2 := (heigs.1 _).2
    have h2 : dda_dmin (by omega) G ≤ dda_dmax G := by
      have := dda_dmin_le_deg (by omega) G ⟨0, by omega⟩
      have := dda_deg_le_dmax G ⟨0, by omega⟩
      linarith
    have h3 : 1 - dda_dmin (by omega) G / (dda_dmax G + 1) * lam_nm1 +
        (dda_dmax G / (dda_dmax G + 1) * lam_1 - 1) ≥ 0 := by
      have h12 : lam_nm1 ≤ lam_1 := hL.eigenvalues₀_antitone (show (0 : ℕ) ≤ n - 2 by omega)
      have : dda_dmin (by omega) G * lam_nm1 ≤ dda_dmax G * lam_1 :=
        mul_le_mul h2 h12 hlamnm1_ge hmax_nn
      field_simp [hd_pos.ne']
      linarith
    have hm1 := le_max_left (1 - dda_dmin (by omega) G / (dda_dmax G + 1) * lam_nm1)
      (dda_dmax G / (dda_dmax G + 1) * lam_1 - 1)
    have hm2 := le_max_right (1 - dda_dmin (by omega) G / (dda_dmax G + 1) * lam_nm1)
      (dda_dmax G / (dda_dmax G + 1) * lam_1 - 1)
    linarith
  -- Direct bound on eigenvalues of M := D^{1/2} L D^{1/2}
  let M : Matrix (Fin n) (Fin n) ℝ := (dda_dmax G + 1) • (1 - dda_modStoch G)
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    have hm := congr_fun (congr_fun (dda_modStoch_herm G) i) j
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hm
    simp [M, Matrix.one_apply, eq_comm, hm]
  have hM_quad : ∀ x : Fin n → ℝ,
      let y : Fin n → ℝ := fun i => Real.sqrt (G.degree i) * x i
      ∑ i : Fin n, x i * (M.mulVec x) i = ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i := by
    intro x y
    have hrel := dda_modStoch_eig_rel G hdeg x
    have hM_eq : ∑ i : Fin n, x i * (M.mulVec x) i =
        (dda_dmax G + 1) * (∑ i : Fin n, (x i) ^ 2 - ∑ i : Fin n, x i * ((dda_modStoch G).mulVec x) i) := by
      calc ∑ i : Fin n, x i * (M.mulVec x) i
          = ∑ i : Fin n, (dda_dmax G + 1) * ((x i) ^ 2 - x i * ((dda_modStoch G).mulVec x) i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [M, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply,
              Pi.sub_apply, smul_eq_mul]; ring
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hM_eq, hrel]
    field_simp [hd_pos.ne']; ring
  have hM_ub : ∀ x : Fin n → ℝ,
      ∑ i : Fin n, x i * (M.mulVec x) i ≤ dda_dmax G * lam_1 * ∑ i : Fin n, (x i) ^ 2 := by
    intro x
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Real.sqrt (G.degree i) * x i)
    have h1 := dda_herm_quad_le_max (by omega) hL y
    have h2 : ∑ i : Fin n, (y i) ^ 2 ≤ dda_dmax G * ∑ i : Fin n, (x i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [y, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (dda_deg_le_dmax G i) (sq_nonneg _)
    rw [hM_quad x]
    exact le_trans h1 (by rw [mul_comm (dda_dmax G) lam_1, mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hlam1_ge)
  have hM_lb_nm1 : dda_dmin (by omega) G * lam_nm1 ≤
      hM_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let kn1 := e ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
    let kn2 := e ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
    let b1 := hM_herm.eigenvectorBasis kn1
    let b2 := hM_herm.eigenvectorBasis kn2
    let uL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Real.sqrt (G.degree i))
    let dvec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (G.degree i : ℝ))
    have hne : kn1 ≠ kn2 := by
      intro h; have := congr_arg (fun k => (e.symm k).val) h; simp [kn1, kn2] at this; omega
    obtain ⟨c1, c2, hd_orth, hx_norm_pos⟩ := dda_exists_orth_in_span2 dvec b1 b2
      (hM_herm.eigenvectorBasis.orthonormal.1 kn1)
      (hM_herm.eigenvectorBasis.orthonormal.1 kn2)
      (hM_herm.eigenvectorBasis.orthonormal.2 hne)
    let x : EuclideanSpace ℝ (Fin n) := c1 • b1 + c2 • b2
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Real.sqrt (G.degree i) * x i)
    have hy_orth : inner ℝ uL y = 0 := by
      have heq : inner ℝ uL y = inner ℝ dvec x := by
        simp only [uL, y, dvec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsq : Real.sqrt (G.degree i) * Real.sqrt (G.degree i) = (G.degree i : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        calc Real.sqrt (G.degree i) * x i * Real.sqrt (G.degree i)
            = (Real.sqrt (G.degree i) * Real.sqrt (G.degree i)) * x i := by ring
          _ = (G.degree i : ℝ) * x i := by rw [hsq]
          _ = x i * (G.degree i : ℝ) := mul_comm _ _
      rw [heq, hd_orth]
    have huL_ne : uL ≠ 0 := by
      intro h0
      have h1 := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, by omega⟩
      have hpos : 0 < Real.sqrt (G.degree ⟨0, by omega⟩) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg _))
      exact hpos.ne' h1
    have huL_eig : (dda_normLap G).mulVec uL =
        (hL.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩) • uL := by
      rw [heigs.2, zero_smul]; exact dda_normLap_mulVec_sqrt_deg G hdeg
    have hlb := dda_herm_quad_ge_second_min hn hL huL_ne huL_eig hy_orth
    have hy_norm : dda_dmin (by omega) G * ∑ i : Fin n, (x i) ^ 2 ≤ ∑ i : Fin n, (y i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [y, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (dda_dmin_le_deg (by omega) G i) (sq_nonneg _)
    have hM_le : ∑ i : Fin n, x i * (M.mulVec x) i ≤
        hM_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ * ∑ i : Fin n, (x i) ^ 2 := by
      have hm1 : hM_herm.eigenvalues kn1 ≤ hM_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ := by
        rw [dda_eig_at hM_herm]
        exact hM_herm.eigenvalues₀_antitone (by change n - 2 ≤ n - 1; omega)
      have hm2 : hM_herm.eigenvalues kn2 = hM_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ :=
        dda_eig_at hM_herm _
      have hxk_zero : ∀ k : Fin n, k ≠ kn1 → k ≠ kn2 → inner ℝ (hM_herm.eigenvectorBasis k) x = 0 := by
        intro k hk1 hk2
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hM_herm.eigenvectorBasis.orthonormal.2 hk1,
          hM_herm.eigenvectorBasis.orthonormal.2 hk2]; ring
      have hx_q : ∑ i : Fin n, x i * (M.mulVec x) i =
          hM_herm.eigenvalues kn1 * (inner ℝ b1 x) ^ 2 +
          hM_herm.eigenvalues kn2 * (inner ℝ b2 x) ^ 2 := by
        rw [dda_herm_quad_eq_sum hM_herm x]
        exact Finset.sum_eq_add kn1 kn2 hne (fun k _ ⟨hk1, hk2⟩ => by simp [hxk_zero k hk1 hk2]) (by simp) (by simp)
      have hx_n : ∑ i : Fin n, (x i) ^ 2 = (inner ℝ b1 x) ^ 2 + (inner ℝ b2 x) ^ 2 := by
        rw [dda_norm_sq_eq_sum_basis hM_herm x]
        exact Finset.sum_eq_add kn1 kn2 hne (fun k _ ⟨hk1, hk2⟩ => by simp [hxk_zero k hk1 hk2]) (by simp) (by simp)
      rw [hx_q, hx_n]; nlinarith [sq_nonneg (inner ℝ b1 x), sq_nonneg (inner ℝ b2 x)]
    rw [hM_quad x] at hM_le
    nlinarith [mul_le_mul_of_nonneg_left hy_norm hlamnm1_ge]
  have hM_eig_min : hM_herm.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ = 0 := by
    have hnn : 0 ≤ hM_herm.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ := by
      let kn1 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
      let b := hM_herm.eigenvectorBasis kn1
      have hq : ∑ i : Fin n, b i * (M.mulVec b) i =
          hM_herm.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ := by
        rw [dda_basis_quad_eq hM_herm kn1, dda_eig_at hM_herm]
      rw [← hq, hM_quad b]
      exact le_trans (by simp [heigs.2])
        (dda_herm_quad_ge_min (by omega) hL (WithLp.toLp 2 (fun i => Real.sqrt (G.degree i) * b i)))
    have hM1 : M.mulVec (WithLp.toLp 2 (fun _ => (1 : ℝ))) = 0 := by
      simp only [M, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        dda_ds_mul_ones (dda_modStoch_ds G), sub_self, smul_zero]
    have hge := dda_herm_quad_ge_min (by omega) hM_herm (WithLp.toLp 2 (fun _ => (1 : ℝ)))
    rw [hM1] at hge
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hge
    have hp : (0 : ℝ) < ∑ _i : Fin n, (1 : ℝ) ^ 2 := by simp; omega
    nlinarith
  refine dda_sigma2_symm_eq hn (dda_modStoch_ds G) (dda_modStoch_herm G) hB_nn ?_
  intro v hv
  have h1 := dda_modStoch_eig_rel G hdeg v
  have hMq := hM_quad v
  have hM_lo : dda_dmin (by omega) G * lam_nm1 * ∑ i : Fin n, (v i) ^ 2 ≤
      ∑ i : Fin n, v i * (M.mulVec v) i := by
    let oneV : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    have hone_ne : oneV ≠ 0 := by
      intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, by omega⟩; norm_num [oneV] at this
    have hone_eig : M.mulVec oneV =
        (hM_herm.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩) • oneV := by
      rw [hM_eig_min, zero_smul]
      simp only [M, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      change (dda_dmax G + 1) • (oneV - (dda_modStoch G).mulVec oneV) = 0
      rw [dda_ds_mul_ones (dda_modStoch_ds G), sub_self, smul_zero]
    have hge := dda_herm_quad_ge_second_min hn hM_herm hone_ne hone_eig hv
    exact le_trans (mul_le_mul_of_nonneg_right hM_lb_nm1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hge
  have hM_hi := hM_ub v
  have hv_nn : 0 ≤ ∑ i : Fin n, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_le]
  have hm1 := le_max_left (1 - dda_dmin (by omega) G / (dda_dmax G + 1) * lam_nm1)
    (dda_dmax G / (dda_dmax G + 1) * lam_1 - 1)
  have hm2 := le_max_right (1 - dda_dmin (by omega) G / (dda_dmax G + 1) * lam_nm1)
    (dda_dmax G / (dda_dmax G + 1) * lam_1 - 1)
  constructor
  · have hdiv := div_le_div_of_nonneg_right hM_hi hd_pos.le
    dsimp only at h1
    rw [one_div_mul_eq_div] at h1
    rw [h1, ← hMq]
    have hcalc : (1 - dda_dmax G / (dda_dmax G + 1) * lam_1) * ∑ i : Fin n, (v i) ^ 2 =
        ∑ i : Fin n, (v i) ^ 2 - (dda_dmax G * lam_1 * ∑ i : Fin n, (v i) ^ 2) / (dda_dmax G + 1) := by
      field_simp [hd_pos.ne']
    nlinarith
  · have hdiv := div_le_div_of_nonneg_right hM_lo hd_pos.le
    dsimp only at h1
    rw [one_div_mul_eq_div] at h1
    rw [h1, ← hMq]
    have hcalc : (1 - dda_dmin (by omega) G / (dda_dmax G + 1) * lam_nm1) * ∑ i : Fin n, (v i) ^ 2 =
        ∑ i : Fin n, (v i) ^ 2 - (dda_dmin (by omega) G * lam_nm1 * ∑ i : Fin n, (v i) ^ 2) / (dda_dmax G + 1) := by
      field_simp [hd_pos.ne']
    nlinarith

lemma dda_lazyStoch_sigma2_le {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) :
    let hL := dda_normLap_herm G
    dda_sigma2 hn (dda_lazyStoch G) ≤
      1 - dda_dmin (by omega) G / (2 * (dda_dmax G + 1)) *
        hL.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ := by
  intro hL
  have hdeg := dda_deg_pos_of_conn hn hconn
  have hd_pos : 0 < dda_dmax G + 1 := by unfold dda_dmax; positivity
  have heigs := dda_normLap_eig_bounds hn G hdeg
  let lam_nm1 := hL.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
  have hB_nn : 0 ≤ 1 - dda_dmin (by omega) G / (2 * (dda_dmax G + 1)) * lam_nm1 := by
    have h1 : lam_nm1 ≤ 2 := (heigs.1 _).2
    have hlam_nn : 0 ≤ lam_nm1 := (heigs.1 _).1
    have h2 : dda_dmin (by omega) G ≤ dda_dmax G :=
      le_trans (dda_dmin_le_deg (by omega) G ⟨0, by omega⟩) (dda_deg_le_dmax G ⟨0, by omega⟩)
    rw [sub_nonneg]
    have hmin_nn : 0 ≤ dda_dmin (by omega) G := by unfold dda_dmin; positivity
    have hmul : dda_dmin (by omega) G * lam_nm1 ≤ 2 * (dda_dmax G + 1) := by nlinarith
    have hdiv := div_le_one_of_le₀ hmul (by linarith : 0 ≤ 2 * (dda_dmax G + 1))
    linarith [hdiv, (show dda_dmin (by omega) G / (2 * (dda_dmax G + 1)) * lam_nm1 =
      dda_dmin (by omega) G * lam_nm1 / (2 * (dda_dmax G + 1)) by ring)]
  -- Use exact same M := 2(dmax+1)(I - lazyStoch) = (dmax+1)(I - modStoch)
  let M : Matrix (Fin n) (Fin n) ℝ := (dda_dmax G + 1) • (1 - dda_modStoch G)
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    have hm := congr_fun (congr_fun (dda_modStoch_herm G) i) j
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply] at hm
    simp [M, Matrix.one_apply, eq_comm, hm]
  have hM_quad : ∀ x : Fin n → ℝ,
      let y : Fin n → ℝ := fun i => Real.sqrt (G.degree i) * x i
      ∑ i : Fin n, x i * (M.mulVec x) i = ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i := by
    intro x y
    have hrel := dda_modStoch_eig_rel G hdeg x
    have hM_eq : ∑ i : Fin n, x i * (M.mulVec x) i =
        (dda_dmax G + 1) * (∑ i : Fin n, (x i) ^ 2 - ∑ i : Fin n, x i * ((dda_modStoch G).mulVec x) i) := by
      calc ∑ i : Fin n, x i * (M.mulVec x) i
          = ∑ i : Fin n, (dda_dmax G + 1) * ((x i) ^ 2 - x i * ((dda_modStoch G).mulVec x) i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [M, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply,
              Pi.sub_apply, smul_eq_mul]; ring
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hM_eq, hrel]; field_simp [hd_pos.ne']; ring
  have hM_ub : ∀ x : Fin n → ℝ,
      ∑ i : Fin n, x i * (M.mulVec x) i ≤ 2 * dda_dmax G * ∑ i : Fin n, (x i) ^ 2 := by
    intro x
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Real.sqrt (G.degree i) * x i)
    have h1 := dda_herm_quad_le_max (by omega) hL y
    have hlam1_le : hL.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ 2 := (heigs.1 _).2
    have h2 : ∑ i : Fin n, (y i) ^ 2 ≤ dda_dmax G * ∑ i : Fin n, (x i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [y, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (dda_deg_le_dmax G i) (sq_nonneg _)
    rw [hM_quad x]
    have hy_nn : 0 ≤ ∑ i : Fin n, (y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hM_eig_min : hM_herm.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ = 0 := by
    have hnn : 0 ≤ hM_herm.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ := by
      let kn1 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
      let b := hM_herm.eigenvectorBasis kn1
      have hq : ∑ i : Fin n, b i * (M.mulVec b) i =
          hM_herm.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ := by
        rw [dda_basis_quad_eq hM_herm kn1, dda_eig_at hM_herm]
      rw [← hq, hM_quad b]
      exact le_trans (by simp [heigs.2])
        (dda_herm_quad_ge_min (by omega) hL (WithLp.toLp 2 (fun i => Real.sqrt (G.degree i) * b i)))
    have hM1 : M.mulVec (WithLp.toLp 2 (fun _ => (1 : ℝ))) = 0 := by
      simp only [M, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        dda_ds_mul_ones (dda_modStoch_ds G), sub_self, smul_zero]
    have hge := dda_herm_quad_ge_min (by omega) hM_herm (WithLp.toLp 2 (fun _ => (1 : ℝ)))
    rw [hM1] at hge
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hge
    have hp : (0 : ℝ) < ∑ _i : Fin n, (1 : ℝ) ^ 2 := by simp; omega
    nlinarith
  have hM_lb_nm1 : dda_dmin (by omega) G * lam_nm1 ≤
      hM_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let kn1 := e ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
    let kn2 := e ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
    let b1 := hM_herm.eigenvectorBasis kn1
    let b2 := hM_herm.eigenvectorBasis kn2
    let uL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Real.sqrt (G.degree i))
    let dvec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (G.degree i : ℝ))
    have hne : kn1 ≠ kn2 := by
      intro h; have := congr_arg (fun k => (e.symm k).val) h; simp [kn1, kn2] at this; omega
    obtain ⟨c1, c2, hd_orth, hx_norm_pos⟩ := dda_exists_orth_in_span2 dvec b1 b2
      (hM_herm.eigenvectorBasis.orthonormal.1 kn1)
      (hM_herm.eigenvectorBasis.orthonormal.1 kn2)
      (hM_herm.eigenvectorBasis.orthonormal.2 hne)
    let x : EuclideanSpace ℝ (Fin n) := c1 • b1 + c2 • b2
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Real.sqrt (G.degree i) * x i)
    have hy_orth : inner ℝ uL y = 0 := by
      have heq : inner ℝ uL y = inner ℝ dvec x := by
        simp only [uL, y, dvec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsq : Real.sqrt (G.degree i) * Real.sqrt (G.degree i) = (G.degree i : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        calc Real.sqrt (G.degree i) * x i * Real.sqrt (G.degree i)
            = (Real.sqrt (G.degree i) * Real.sqrt (G.degree i)) * x i := by ring
          _ = (G.degree i : ℝ) * x i := by rw [hsq]
          _ = x i * (G.degree i : ℝ) := mul_comm _ _
      rw [heq, hd_orth]
    have huL_ne : uL ≠ 0 := by
      intro h0
      have h1 := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, by omega⟩
      exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg ⟨0, by omega⟩))).ne' h1
    have huL_eig : (dda_normLap G).mulVec uL =
        (hL.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩) • uL := by
      rw [heigs.2, zero_smul]; exact dda_normLap_mulVec_sqrt_deg G hdeg
    have hlb := dda_herm_quad_ge_second_min hn hL huL_ne huL_eig hy_orth
    have hy_norm : dda_dmin (by omega) G * ∑ i : Fin n, (x i) ^ 2 ≤ ∑ i : Fin n, (y i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [y, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (dda_dmin_le_deg (by omega) G i) (sq_nonneg _)
    have hM_le : ∑ i : Fin n, x i * (M.mulVec x) i ≤
        hM_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ * ∑ i : Fin n, (x i) ^ 2 := by
      have hm1 : hM_herm.eigenvalues kn1 ≤ hM_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ := by
        rw [dda_eig_at hM_herm]
        exact hM_herm.eigenvalues₀_antitone (by change n - 2 ≤ n - 1; omega)
      have hm2 : hM_herm.eigenvalues kn2 = hM_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ :=
        dda_eig_at hM_herm _
      have hxk_zero : ∀ k : Fin n, k ≠ kn1 → k ≠ kn2 → inner ℝ (hM_herm.eigenvectorBasis k) x = 0 := by
        intro k hk1 hk2
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hM_herm.eigenvectorBasis.orthonormal.2 hk1,
          hM_herm.eigenvectorBasis.orthonormal.2 hk2]; ring
      have hx_q : ∑ i : Fin n, x i * (M.mulVec x) i =
          hM_herm.eigenvalues kn1 * (inner ℝ b1 x) ^ 2 +
          hM_herm.eigenvalues kn2 * (inner ℝ b2 x) ^ 2 := by
        rw [dda_herm_quad_eq_sum hM_herm x]
        exact Finset.sum_eq_add kn1 kn2 hne (fun k _ ⟨hk1, hk2⟩ => by simp [hxk_zero k hk1 hk2]) (by simp) (by simp)
      have hx_n : ∑ i : Fin n, (x i) ^ 2 = (inner ℝ b1 x) ^ 2 + (inner ℝ b2 x) ^ 2 := by
        rw [dda_norm_sq_eq_sum_basis hM_herm x]
        exact Finset.sum_eq_add kn1 kn2 hne (fun k _ ⟨hk1, hk2⟩ => by simp [hxk_zero k hk1 hk2]) (by simp) (by simp)
      rw [hx_q, hx_n]; nlinarith [sq_nonneg (inner ℝ b1 x), sq_nonneg (inner ℝ b2 x)]
    rw [hM_quad x] at hM_le
    nlinarith [mul_le_mul_of_nonneg_left hy_norm (heigs.1 ⟨n - 2, by rw [Fintype.card_fin]; omega⟩).1]
  refine dda_sigma2_symm_eq hn (dda_lazyStoch_ds G) (dda_lazyStoch_herm G) hB_nn ?_
  intro v hv
  have hrel : ∑ i : Fin n, v i * ((dda_lazyStoch G).mulVec v) i =
      ∑ i : Fin n, (v i) ^ 2 - (1 / (2 * (dda_dmax G + 1))) * ∑ i : Fin n, v i * (M.mulVec v) i := by
    have h1 := dda_modStoch_eig_rel G hdeg v
    have hMq := hM_quad v
    have hlazy : ∑ i : Fin n, v i * ((dda_lazyStoch G).mulVec v) i =
        (1 / 2 : ℝ) * (∑ i : Fin n, (v i) ^ 2 + ∑ i : Fin n, v i * ((dda_modStoch G).mulVec v) i) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [dda_lazyStoch, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hlazy, h1, ← hMq]; field_simp [hd_pos.ne']; ring
  have hM_lo : dda_dmin (by omega) G * lam_nm1 * ∑ i : Fin n, (v i) ^ 2 ≤
      ∑ i : Fin n, v i * (M.mulVec v) i := by
    let oneV : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    have hone_ne : oneV ≠ 0 := by
      intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, by omega⟩; norm_num [oneV] at this
    have hone_eig : M.mulVec oneV =
        (hM_herm.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩) • oneV := by
      rw [hM_eig_min, zero_smul]
      simp only [M, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      change (dda_dmax G + 1) • (oneV - (dda_modStoch G).mulVec oneV) = 0
      rw [dda_ds_mul_ones (dda_modStoch_ds G), sub_self, smul_zero]
    have hge := dda_herm_quad_ge_second_min hn hM_herm hone_ne hone_eig hv
    exact le_trans (mul_le_mul_of_nonneg_right hM_lb_nm1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hge
  have hM_hi := hM_ub v
  rw [hrel, abs_le]
  have hv_nn : 0 ≤ ∑ i : Fin n, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · have hdiv := div_le_div_of_nonneg_right hM_hi (show 0 ≤ 2 * (dda_dmax G + 1) by linarith)
    have hle1 : (∑ i : Fin n, v i * (M.mulVec v) i) / (2 * (dda_dmax G + 1)) ≤ ∑ i : Fin n, (v i) ^ 2 := by
      have h2d : 2 * dda_dmax G * ∑ i : Fin n, (v i) ^ 2 ≤ 2 * (dda_dmax G + 1) * ∑ i : Fin n, (v i) ^ 2 := by
        nlinarith
      have h2d' : (2 * dda_dmax G * ∑ i : Fin n, (v i) ^ 2) / (2 * (dda_dmax G + 1)) ≤ ∑ i : Fin n, (v i) ^ 2 :=
        (div_le_iff₀ (by linarith : 0 < 2 * (dda_dmax G + 1))).mpr (by linarith)
      exact le_trans hdiv h2d'
    have heq_m : (1 / (2 * (dda_dmax G + 1))) * (∑ i : Fin n, v i * (M.mulVec v) i) =
        (∑ i : Fin n, v i * (M.mulVec v) i) / (2 * (dda_dmax G + 1)) := by ring
    rw [heq_m]
    have hnn_b : 0 ≤ (1 - dda_dmin (by omega) G / (2 * (dda_dmax G + 1)) * lam_nm1) * ∑ i : Fin n, (v i) ^ 2 :=
      mul_nonneg hB_nn hv_nn
    linarith [hle1, hnn_b]
  · have hdiv := div_le_div_of_nonneg_right hM_lo (show 0 ≤ 2 * (dda_dmax G + 1) by linarith)
    have heq_m : (1 / (2 * (dda_dmax G + 1))) * (∑ i : Fin n, v i * (M.mulVec v) i) =
        (∑ i : Fin n, v i * (M.mulVec v) i) / (2 * (dda_dmax G + 1)) := by ring
    have heq : dda_dmin (by omega) G / (2 * (dda_dmax G + 1)) * lam_nm1 * (∑ i : Fin n, (v i) ^ 2) =
        (dda_dmin (by omega) G * lam_nm1 * (∑ i : Fin n, (v i) ^ 2)) / (2 * (dda_dmax G + 1)) := by
      field_simp [hd_pos.ne']
    linarith

/-! ### Poincare helpers for graph Laplacian eigenvalue bounds -/

lemma dda_lap_lam_nm1_ge_of_poincare {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ i : Fin n, 1 ≤ G.degree i) {c : ℝ}
    (hp : ∀ x : Fin n → ℝ, ∑ i : Fin n, (G.degree i : ℝ) * x i = 0 →
      c * ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i - x j) ^ 2 else 0)) :
    c ≤ (dda_normLap_herm G).eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ := by
  let hL := dda_normLap_herm G
  have heigs := dda_normLap_eig_bounds hn G hdeg
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let kn1 := e ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
  let kn2 := e ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
  let b1 := hL.eigenvectorBasis kn1
  let b2 := hL.eigenvectorBasis kn2
  let uL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Real.sqrt (G.degree i))
  have hne : kn1 ≠ kn2 := by
    intro h; have := congr_arg (fun k => (e.symm k).val) h; simp [kn1, kn2] at this; omega
  obtain ⟨c1, c2, hy_orth, hy_pos⟩ := dda_exists_orth_in_span2 uL b1 b2
    (hL.eigenvectorBasis.orthonormal.1 kn1)
    (hL.eigenvectorBasis.orthonormal.1 kn2)
    (hL.eigenvectorBasis.orthonormal.2 hne)
  let y : EuclideanSpace ℝ (Fin n) := c1 • b1 + c2 • b2
  let x : Fin n → ℝ := fun i => y i / Real.sqrt (G.degree i)
  have hy_eq : y = WithLp.toLp 2 (fun i => Real.sqrt (G.degree i) * x i) := by
    ext i; dsimp [x]
    have hsi : Real.sqrt (G.degree i) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg i))).ne'
    field_simp [hsi]
  have hdx : ∑ i : Fin n, (G.degree i : ℝ) * x i = 0 := by
    have heq : ∑ i : Fin n, (G.degree i : ℝ) * x i = inner ℝ uL y := by
      simp only [uL, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, x]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsi : Real.sqrt (G.degree i) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg i))).ne'
      have hsq : Real.sqrt (G.degree i) * Real.sqrt (G.degree i) = (G.degree i : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      calc (G.degree i : ℝ) * (y i / Real.sqrt (G.degree i))
          = (Real.sqrt (G.degree i) * Real.sqrt (G.degree i)) * (y i / Real.sqrt (G.degree i)) := by rw [hsq]
        _ = y i * Real.sqrt (G.degree i) := by field_simp [hsi]
    rw [heq, hy_orth]
  have hdx2 : ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [x]
    have hsq : Real.sqrt (G.degree i) ^ 2 = (G.degree i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hdi : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdeg i; omega)
    rw [div_pow, hsq]; field_simp [hdi]
  have hpc := hp x hdx
  rw [hdx2, ← dda_lap_quad_eq G hdeg x] at hpc
  have hy_q_eq : ∑ i : Fin n, (Real.sqrt (G.degree i) * x i) *
      ((dda_normLap G).mulVec (fun i => Real.sqrt (G.degree i) * x i)) i =
      ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i := by
    have hfun : (fun i => Real.sqrt (G.degree i) * x i) = y.ofLp := funext fun i => by
      dsimp [x]
      have hsi : Real.sqrt (G.degree i) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg i))).ne'
      field_simp [hsi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [congr_fun hfun i, hfun]
  rw [hy_q_eq] at hpc
  have hy_ub : ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i ≤
      hL.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ * ∑ i : Fin n, (y i) ^ 2 := by
    have hm1 : hL.eigenvalues kn1 ≤ hL.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ := by
      rw [dda_eig_at hL]
      exact hL.eigenvalues₀_antitone (by change n - 2 ≤ n - 1; omega)
    have hm2 : hL.eigenvalues kn2 = hL.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ :=
      dda_eig_at hL _
    have hyk_zero : ∀ k : Fin n, k ≠ kn1 → k ≠ kn2 → inner ℝ (hL.eigenvectorBasis k) y = 0 := by
      intro k hk1 hk2
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hL.eigenvectorBasis.orthonormal.2 hk1,
        hL.eigenvectorBasis.orthonormal.2 hk2]; ring
    have hy_q : ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i =
        hL.eigenvalues kn1 * (inner ℝ b1 y) ^ 2 + hL.eigenvalues kn2 * (inner ℝ b2 y) ^ 2 := by
      rw [dda_herm_quad_eq_sum hL y]
      exact Finset.sum_eq_add kn1 kn2 hne (fun k _ ⟨hk1, hk2⟩ => by simp [hyk_zero k hk1 hk2]) (by simp) (by simp)
    have hy_n : ∑ i : Fin n, (y i) ^ 2 = (inner ℝ b1 y) ^ 2 + (inner ℝ b2 y) ^ 2 := by
      rw [dda_norm_sq_eq_sum_basis hL y]
      exact Finset.sum_eq_add kn1 kn2 hne (fun k _ ⟨hk1, hk2⟩ => by simp [hyk_zero k hk1 hk2]) (by simp) (by simp)
    rw [hy_q, hy_n]; nlinarith [sq_nonneg (inner ℝ b1 y), sq_nonneg (inner ℝ b2 y)]
  nlinarith

-- === MODULE: M05_Part.lean ===
lemma dda_lap_lam_nm1_le_of_test {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ i : Fin n, 1 ≤ G.degree i)
    (x : Fin n → ℝ) (hzero : ∑ i : Fin n, (G.degree i : ℝ) * x i = 0)
    (hpos : 0 < ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2) {C : ℝ}
    (hub : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i - x j) ^ 2 else 0) ≤
      C * ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2) :
    (dda_normLap_herm G).eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ ≤ C := by
  let hL := dda_normLap_herm G
  let uL : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Real.sqrt (G.degree i))
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Real.sqrt (G.degree i) * x i)
  have huL_ne : uL ≠ 0 := by
    intro h0; have h1 := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, by omega⟩
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg ⟨0, by omega⟩))).ne' h1
  have heigs := dda_normLap_eig_bounds hn G hdeg
  have huL_eig : (dda_normLap G).mulVec uL =
      (hL.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩) • uL := by
    rw [heigs.2, zero_smul]; exact dda_normLap_mulVec_sqrt_deg G hdeg
  have hy_orth : inner ℝ uL y = 0 := by
    have heq : inner ℝ uL y = ∑ i : Fin n, (G.degree i : ℝ) * x i := by
      simp only [uL, y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : Real.sqrt (G.degree i) * Real.sqrt (G.degree i) = (G.degree i : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      calc Real.sqrt (G.degree i) * x i * Real.sqrt (G.degree i)
          = (Real.sqrt (G.degree i) * Real.sqrt (G.degree i)) * x i := by ring
        _ = (G.degree i : ℝ) * x i := by rw [hsq]
    rw [heq, hzero]
  have hy_n : ∑ i : Fin n, (y i) ^ 2 = ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => by
      simp only [y, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hge := dda_herm_quad_ge_second_min hn hL huL_ne huL_eig hy_orth
  have hq := dda_lap_quad_eq G hdeg x
  rw [hy_n] at hge
  have : ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i ≤
      C * ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2 := by linarith
  nlinarith

/-! ### Graph families: k-connected path, cycle, grids -/

/-- k-connected path on n vertices: i ~ j iff 1 <= |i - j| <= k. -/
def dda_kPath (n k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k
  symm := ⟨fun a b h => ⟨h.1.symm, by
    rw [show ((b.val : ℤ) - (a.val : ℤ)) = -((a.val : ℤ) - (b.val : ℤ)) by ring, Int.natAbs_neg]
    exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance dda_kPath_dec (n k : ℕ) : DecidableRel (dda_kPath n k).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k))

/-- k-connected cycle on n vertices: i ~ j iff 1 <= cyclic_dist(i, j) <= k. -/
def dda_kCycle (n k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ min (Int.natAbs ((i.val : ℤ) - (j.val : ℤ)))
    (n - Int.natAbs ((i.val : ℤ) - (j.val : ℤ))) ≤ k
  symm := ⟨fun a b h => ⟨h.1.symm, by
    have hab : Int.natAbs ((b.val : ℤ) - (a.val : ℤ)) = Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) := by
      rw [show ((b.val : ℤ) - (a.val : ℤ)) = -((a.val : ℤ) - (b.val : ℤ)) by ring, Int.natAbs_neg]
    rw [hab]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance dda_kCycle_dec (n k : ℕ) : DecidableRel (dda_kCycle n k).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ min (Int.natAbs ((i.val : ℤ) - (j.val : ℤ)))
    (n - Int.natAbs ((i.val : ℤ) - (j.val : ℤ))) ≤ k))

/-- Cartesian product of two k-connected paths (non-toroidal m x m grid). -/
def dda_kGrid (m k : ℕ) : SimpleGraph (Fin (m * m)) where
  Adj i j :=
    let r1 := i.val / m; let c1 := i.val % m
    let r2 := j.val / m; let c2 := j.val % m
    (r1 = r2 ∧ c1 ≠ c2 ∧ Int.natAbs ((c1 : ℤ) - (c2 : ℤ)) ≤ k) ∨
    (c1 = c2 ∧ r1 ≠ r2 ∧ Int.natAbs ((r1 : ℤ) - (r2 : ℤ)) ≤ k)
  symm := ⟨fun i j h => by
    have habs : ∀ a b : ℕ, Int.natAbs ((b : ℤ) - (a : ℤ)) = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
      intro a b; rw [show ((b : ℤ) - (a : ℤ)) = -((a : ℤ) - (b : ℤ)) by ring, Int.natAbs_neg]
    rcases h with ⟨hr, hc, hd⟩ | ⟨hc, hr, hd⟩
    · left; refine ⟨hr.symm, hc.symm, by rw [habs]; exact hd⟩
    · right; refine ⟨hc.symm, hr.symm, by rw [habs]; exact hd⟩⟩
  loopless := ⟨fun i h => by rcases h with ⟨_, hc, _⟩ | ⟨_, hr, _⟩ <;> [exact hc rfl; exact hr rfl]⟩

instance dda_kGrid_dec (m k : ℕ) : DecidableRel (dda_kGrid m k).Adj := fun i j =>
  inferInstanceAs (Decidable (
    (i.val / m = j.val / m ∧ i.val % m ≠ j.val % m ∧ Int.natAbs ((i.val % m : ℤ) - (j.val % m : ℤ)) ≤ k) ∨
    (i.val % m = j.val % m ∧ i.val / m ≠ j.val / m ∧ Int.natAbs ((i.val / m : ℤ) - (j.val / m : ℤ)) ≤ k)))

/-- Toroidal k-connected m x m grid (Cartesian product of two k-connected cycles). -/
def dda_kTorus (m k : ℕ) : SimpleGraph (Fin (m * m)) where
  Adj i j :=
    let r1 := i.val / m; let c1 := i.val % m
    let r2 := j.val / m; let c2 := j.val % m
    (r1 = r2 ∧ c1 ≠ c2 ∧ min (Int.natAbs ((c1 : ℤ) - (c2 : ℤ))) (m - Int.natAbs ((c1 : ℤ) - (c2 : ℤ))) ≤ k) ∨
    (c1 = c2 ∧ r1 ≠ r2 ∧ min (Int.natAbs ((r1 : ℤ) - (r2 : ℤ))) (m - Int.natAbs ((r1 : ℤ) - (r2 : ℤ))) ≤ k)
  symm := ⟨fun i j h => by
    have habs : ∀ a b : ℕ, Int.natAbs ((b : ℤ) - (a : ℤ)) = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
      intro a b; rw [← Int.natAbs_neg]; congr 1; ring
    rcases h with ⟨hr, hc, hd⟩ | ⟨hc, hr, hd⟩
    · left; refine ⟨hr.symm, hc.symm, by rw [habs]; exact hd⟩
    · right; refine ⟨hc.symm, hr.symm, by rw [habs]; exact hd⟩⟩
  loopless := ⟨fun i h => by rcases h with ⟨_, hc, _⟩ | ⟨_, hr, _⟩ <;> [exact hc rfl; exact hr rfl]⟩

instance dda_kTorus_dec (m k : ℕ) : DecidableRel (dda_kTorus m k).Adj := fun i j =>
  inferInstanceAs (Decidable (
    (i.val / m = j.val / m ∧ i.val % m ≠ j.val % m ∧
      min (Int.natAbs ((i.val % m : ℤ) - (j.val % m : ℤ))) (m - Int.natAbs ((i.val % m : ℤ) - (j.val % m : ℤ))) ≤ k) ∨
    (i.val % m = j.val % m ∧ i.val / m ≠ j.val / m ∧
      min (Int.natAbs ((i.val / m : ℤ) - (j.val / m : ℤ))) (m - Int.natAbs ((i.val / m : ℤ) - (j.val / m : ℤ))) ≤ k)))

lemma dda_kPath_deg_bounds {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n) (i : Fin n) :
    k ≤ (dda_kPath n k).degree i ∧ (dda_kPath n k).degree i ≤ 2 * k := by
  constructor
  · by_cases h : i.val + k < n
    · have hsub : ((Finset.Icc (i.val + 1) (i.val + k)).attach).card ≤ (dda_kPath n k).degree i := by
        rw [SimpleGraph.degree]
        refine Finset.card_le_card_of_injOn
          (fun t => ⟨t.1, by have := Finset.mem_Icc.mp t.2; omega⟩) ?_ ?_
        · intro t _
          have ht := Finset.mem_Icc.mp t.2
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
          change (⟨i.val, i.isLt⟩ : Fin n) ≠ ⟨t.1, _⟩ ∧ Int.natAbs ((i.val : ℤ) - (t.1 : ℤ)) ≤ k
          exact ⟨by intro heq; have := congr_arg Fin.val heq; dsimp at this; omega, by
            rw [show (i.val : ℤ) - (t.1 : ℤ) = -((t.1 - i.val : ℕ) : ℤ) by omega,
              Int.natAbs_neg, Int.natAbs_natCast]; omega⟩
        · intro a _ b _ hab; exact Subtype.ext (congr_arg Fin.val hab)
      rw [Finset.card_attach, Nat.card_Icc] at hsub; omega
    · by_cases h2 : k ≤ i.val
      · have hsub : ((Finset.Icc (i.val - k) (i.val - 1)).attach).card ≤ (dda_kPath n k).degree i := by
          rw [SimpleGraph.degree]
          refine Finset.card_le_card_of_injOn
            (fun t => ⟨t.1, by have := Finset.mem_Icc.mp t.2; omega⟩) ?_ ?_
          · intro t _
            have ht := Finset.mem_Icc.mp t.2
            rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
            change (⟨i.val, i.isLt⟩ : Fin n) ≠ ⟨t.1, _⟩ ∧ Int.natAbs ((i.val : ℤ) - (t.1 : ℤ)) ≤ k
            exact ⟨by intro heq; have := congr_arg Fin.val heq; dsimp at this; omega, by
              rw [show (i.val : ℤ) - (t.1 : ℤ) = ((i.val - t.1 : ℕ) : ℤ) by omega,
                Int.natAbs_natCast]; omega⟩
          · intro a _ b _ hab; exact Subtype.ext (congr_arg Fin.val hab)
        have hcard_l : ((Finset.Icc (i.val - k) (i.val - 1)).attach).card = k := by
          rw [Finset.card_attach, Nat.card_Icc]; omega
        omega
      · have hsub : (Finset.univ.erase i).card ≤ (dda_kPath n k).degree i := by
          rw [SimpleGraph.degree]
          refine Finset.card_le_card_of_injOn id ?_ (fun _ _ _ _ h => h)
          intro j hj
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
          refine ⟨hne.symm, ?_⟩
          show Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k
          by_cases hji : j.val ≤ i.val
          · rw [show (i.val : ℤ) - (j.val : ℤ) = ((i.val - j.val : ℕ) : ℤ) by omega,
              Int.natAbs_natCast]; omega
          · rw [show (i.val : ℤ) - (j.val : ℤ) = -((j.val - i.val : ℕ) : ℤ) by omega,
              Int.natAbs_neg, Int.natAbs_natCast]; omega
        have hcard_e : (Finset.univ.erase i).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
  · have hsub : (dda_kPath n k).degree i ≤
        ((Finset.Icc (i.val - k) (i.val + k)).erase i.val).card := by
      rw [SimpleGraph.degree]
      refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
      · intro j hj
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hj
        change i ≠ j ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k at hj
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc]
        have hle1 : i.val - k ≤ j.val := by
          have := hj.2
          by_cases hji : j.val ≤ i.val
          · rw [show (i.val : ℤ) - (j.val : ℤ) = ((i.val - j.val : ℕ) : ℤ) by omega,
              Int.natAbs_natCast] at this; omega
          · omega
        have hle2 : j.val ≤ i.val + k := by
          have := hj.2
          by_cases hji : i.val ≤ j.val
          · rw [show (i.val : ℤ) - (j.val : ℤ) = -((j.val - i.val : ℕ) : ℤ) by omega,
              Int.natAbs_neg, Int.natAbs_natCast] at this; omega
          · omega
        exact ⟨fun h => hj.1 (Fin.ext h.symm), hle1, hle2⟩
      · intro a _ b _ hab; exact Fin.ext hab
    have hcard : ((Finset.Icc (i.val - k) (i.val + k)).erase i.val).card ≤ 2 * k := by
      have hm : i.val ∈ Finset.Icc (i.val - k) (i.val + k) := by simp
      rw [Finset.card_erase_of_mem hm, Nat.card_Icc]; omega
    omega

lemma dda_kPath_conn {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : (dda_kPath n k).Connected := by
  have hwalk : ∀ a b : Fin n, a.val ≤ b.val → (dda_kPath n k).Reachable a b := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing a with
    | zero =>
      have : a = b := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      let a' : Fin n := ⟨a.val + 1, by omega⟩
      have hadj : (dda_kPath n k).Adj a a' :=
        ⟨by intro h; have := congr_arg Fin.val h; dsimp [a'] at this; omega, by
          show Int.natAbs ((a.val : ℤ) - ((a.val + 1 : ℕ) : ℤ)) ≤ k
          rw [show (a.val : ℤ) - ((a.val + 1 : ℕ) : ℤ) = -(1 : ℤ) by push_cast; ring]
          simpa using hk⟩
      exact hadj.reachable.trans (ih a' (by dsimp [a']; omega) (by dsimp [a']; omega))
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun a b => ?_⟩
  by_cases h : a.val ≤ b.val
  · exact hwalk a b h
  · exact (hwalk b a (by omega)).symm

lemma dda_kCycle_conn {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : (dda_kCycle n k).Connected := by
  have hsub : dda_kPath n k ≤ dda_kCycle n k := fun i j h => ⟨h.1, le_trans (min_le_left _ _) h.2⟩
  exact (dda_kPath_conn hn hk).mono hsub

lemma dda_1d_poincare_weighted {q : ℕ} (hq : 1 ≤ q) (w y : Fin q → ℝ)
    (hw : ∀ r, 0 ≤ w r) (hzero : ∑ r : Fin q, w r * y r = 0) :
    ∑ r : Fin q, w r * (y r) ^ 2 ≤
      ((q : ℝ) * ∑ r : Fin q, w r) / 2 *
        ∑ r : Fin (q - 1), (y ⟨r.val + 1, by omega⟩ - y ⟨r.val, by omega⟩) ^ 2 := by
  let E1 : ℝ := ∑ j : Fin (q - 1), (y ⟨j.val + 1, by omega⟩ - y ⟨j.val, by omega⟩) ^ 2
  have hsq_id : ∑ r : Fin q, ∑ s : Fin q, w r * w s * (y r - y s) ^ 2 =
      2 * (∑ r : Fin q, w r) * ∑ r : Fin q, w r * (y r) ^ 2 := by
    have hexp : ∑ r : Fin q, ∑ s : Fin q, w r * w s * (y r - y s) ^ 2 =
        ∑ r : Fin q, ∑ s : Fin q, (w r * (y r) ^ 2) * w s +
        ∑ r : Fin q, ∑ s : Fin q, w r * (w s * (y s) ^ 2) -
        2 * ∑ r : Fin q, ∑ s : Fin q, (w r * y r) * (w s * y s) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    have ha : ∑ r : Fin q, ∑ s : Fin q, (w r * (y r) ^ 2) * w s =
        (∑ r : Fin q, w r * (y r) ^ 2) * ∑ s : Fin q, w s := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hb : ∑ r : Fin q, ∑ s : Fin q, w r * (w s * (y s) ^ 2) =
        (∑ r : Fin q, w r) * ∑ s : Fin q, w s * (y s) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hc : ∑ r : Fin q, ∑ s : Fin q, (w r * y r) * (w s * y s) = 0 := by
      simp_rw [← Finset.mul_sum, hzero, mul_zero, Finset.sum_const_zero]
    rw [hexp, ha, hb, hc]; ring
  have hdiff_le : ∀ r s : Fin q, (y r - y s) ^ 2 ≤ (q : ℝ) * E1 := by
    intro r s
    have haux : ∀ a b : Fin q, a.val ≤ b.val → (y b - y a) ^ 2 ≤ (q : ℝ) * E1 := by
      intro a b hab
      let S : Finset (Fin (q - 1)) := Finset.univ.filter (fun j => a.val ≤ j.val ∧ j.val < b.val)
      have htel : y b - y a = ∑ j ∈ S, (y ⟨j.val + 1, by omega⟩ - y ⟨j.val, by omega⟩) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
        induction d generalizing a with
        | zero =>
          have : a = b := Fin.ext (by omega)
          have hSe : S = ∅ := by
            ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          simp [this, hSe]
        | succ d ih =>
          let j0 : Fin (q - 1) := ⟨a.val, by omega⟩
          let a1 : Fin q := ⟨a.val + 1, by omega⟩
          let S1 : Finset (Fin (q - 1)) := Finset.univ.filter (fun j => a1.val ≤ j.val ∧ j.val < b.val)
          have hsplit : S = insert j0 S1 := by
            ext j; simp only [S, S1, j0, a1, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : j0 ∉ S1 := by
            simp only [S1, j0, a1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hsplit, Finset.sum_insert hnot]
          have hih := ih a1 (by dsimp [a1]; omega) (by dsimp [a1]; omega)
          change y b - y a1 = ∑ j ∈ S1, (y ⟨j.val + 1, by omega⟩ - y ⟨j.val, by omega⟩) at hih
          dsimp [j0, a1] at hih ⊢; linarith
      rw [htel]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
        (fun j => y ⟨j.val + 1, by omega⟩ - y ⟨j.val, by omega⟩)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hcard : (S.card : ℝ) ≤ (q : ℝ) := by
        have h1 : S.card ≤ q - 1 := by
          have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
        exact_mod_cast (show S.card ≤ q by omega)
      have hsub : ∑ j ∈ S, (y ⟨j.val + 1, by omega⟩ - y ⟨j.val, by omega⟩) ^ 2 ≤ E1 :=
        Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
      exact le_trans hcs (mul_le_mul hcard hsub
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    by_cases h : r.val ≤ s.val
    · rw [show (y r - y s) ^ 2 = (y s - y r) ^ 2 by ring]; exact haux r s h
    · exact haux s r (by omega)
  have hW_nn : 0 ≤ ∑ r : Fin q, w r := Finset.sum_nonneg fun r _ => hw r
  by_cases hW0 : ∑ r : Fin q, w r = 0
  · have hall0 : ∀ r : Fin q, w r = 0 := fun r =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hw s)).mp hW0 r (Finset.mem_univ r)
    simp [hall0]
  · have hW_pos : 0 < ∑ r : Fin q, w r := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    have hbd : ∑ r : Fin q, ∑ s : Fin q, w r * w s * (y r - y s) ^ 2 ≤
        (∑ r : Fin q, w r) ^ 2 * ((q : ℝ) * E1) := by
      calc ∑ r : Fin q, ∑ s : Fin q, w r * w s * (y r - y s) ^ 2
          ≤ ∑ r : Fin q, ∑ s : Fin q, w r * w s * ((q : ℝ) * E1) :=
            Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_left (hdiff_le r s) (mul_nonneg (hw r) (hw s))
        _ = (∑ r : Fin q, w r) ^ 2 * ((q : ℝ) * E1) := by
            have h1 : ∀ r : Fin q, ∑ s : Fin q, w r * w s * ((q : ℝ) * E1) =
                (w r * ((q : ℝ) * E1)) * ∑ s : Fin q, w s := by
              intro r
              calc ∑ s : Fin q, w r * w s * ((q : ℝ) * E1)
                  = ∑ s : Fin q, (w r * ((q : ℝ) * E1)) * w s :=
                    Finset.sum_congr rfl fun s _ => by ring
                _ = (w r * ((q : ℝ) * E1)) * ∑ s : Fin q, w s := (Finset.mul_sum _ _ _).symm
            simp_rw [h1, ← Finset.sum_mul]; ring
    rw [hsq_id] at hbd
    nlinarith

lemma dda_kPath_coefs {n k b : ℕ} (hb_pos : 0 < b) (hk_pos : 0 < k)
    (hkn : k ≤ n) (hbk : (k : ℝ) / 5 ≤ (b : ℝ)) :
    4 * (k : ℝ) / (b : ℝ) ≤ 20 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 ∧
    4 * (n : ℝ) ^ 2 / (b : ℝ) ^ 4 * (k : ℝ) ^ 2 ≤ 2500 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  have hb_r : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  constructor
  · have h1 : 4 * (k : ℝ) / (b : ℝ) ≤ 20 := by rw [div_le_iff₀ hb_r]; linarith
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hk_r)]
      have hle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      nlinarith
    have hm := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 20)
    exact h1.trans (by linarith [show (20 : ℝ) * ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) = 20 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 by ring])
  · have hb1 : (k : ℝ) ≤ 5 * (b : ℝ) := by linarith
    have hb2 : (k : ℝ) ^ 2 ≤ 25 * (b : ℝ) ^ 2 := by
      have h := mul_le_mul hb1 hb1 hk_r.le (by positivity)
      rw [← sq (k : ℝ)] at h
      exact h.trans_eq (by ring)
    have hb4 : (k : ℝ) ^ 4 ≤ 625 * (b : ℝ) ^ 4 := by
      have h := mul_le_mul hb2 hb2 (sq_nonneg _) (by positivity)
      exact (show (k : ℝ) ^ 4 = (k : ℝ) ^ 2 * (k : ℝ) ^ 2 by ring).le.trans (h.trans_eq (by ring))
    have hnum_le : 4 * (n : ℝ) ^ 2 * (k : ℝ) ^ 4 ≤ 2500 * (n : ℝ) ^ 2 * (b : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_left hb4 (show 0 ≤ 4 * (n : ℝ) ^ 2 by positivity)).trans_eq (by ring)
    calc 4 * (n : ℝ) ^ 2 / (b : ℝ) ^ 4 * (k : ℝ) ^ 2
        = (4 * (n : ℝ) ^ 2 * (k : ℝ) ^ 4) / ((b : ℝ) ^ 4 * (k : ℝ) ^ 2) := by
          rw [div_mul_eq_mul_div,
              show 4 * (n : ℝ) ^ 2 * (k : ℝ) ^ 4 = (4 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2) * (k : ℝ) ^ 2 by ring,
              mul_div_mul_right _ _ (pow_ne_zero 2 hk_r.ne')]
      _ ≤ (2500 * (n : ℝ) ^ 2 * (b : ℝ) ^ 4) / ((b : ℝ) ^ 4 * (k : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 2500 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
          rw [show 2500 * (n : ℝ) ^ 2 * (b : ℝ) ^ 4 = (2500 * (n : ℝ) ^ 2) * (b : ℝ) ^ 4 by ring,
              show (b : ℝ) ^ 4 * (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * (b : ℝ) ^ 4 by ring,
              mul_div_mul_right _ _ (pow_ne_zero 4 hb_r.ne')]

-- === MODULE: M06_Part.lean ===
lemma dda_kPath_poincare {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ^ 2 ≤ n)
    (x : Fin n → ℝ) (hzero : ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * x i = 0) :
    (1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 *
      ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) := by
  have hk_lt_n : k < n := by nlinarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let E := (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
    (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0)
  have hE_nn : 0 ≤ E := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hE_ge_pairs : ∀ S : Finset (Fin n × Fin n),
      (∀ p ∈ S, (dda_kPath n k).Adj p.1 p.2 ∧ p.1.val < p.2.val) →
      ∑ p ∈ S, (x p.1 - x p.2) ^ 2 ≤ E := by
    intro S hS
    have hsym : ∑ p ∈ S, (x p.1 - x p.2) ^ 2 =
        (1 / 2 : ℝ) * (∑ p ∈ S, (x p.1 - x p.2) ^ 2 + ∑ p ∈ S, (x p.2 - x p.1) ^ 2) := by
      have : ∑ p ∈ S, (x p.2 - x p.1) ^ 2 = ∑ p ∈ S, (x p.1 - x p.2) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by ring
      linarith
    rw [hsym]
    have hdisj : Disjoint S (S.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, Prod.exists, Prod.swap_prod_mk] at hp2
      obtain ⟨a, b, hab, rfl⟩ := hp2
      have h1 := (hS _ hp1).2
      have h2 := (hS _ hab).2
      dsimp at h1 h2; omega
    have hunion : (∑ p ∈ S, (x p.1 - x p.2) ^ 2) + (∑ p ∈ S, (x p.2 - x p.1) ^ 2) =
        ∑ p ∈ S ∪ S.image Prod.swap, (x p.1 - x p.2) ^ 2 := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
      simp
    rw [hunion]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hall : ∑ i : Fin n, ∑ j : Fin n, (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) =
        ∑ p : Fin n × Fin n, (if (dda_kPath n k).Adj p.1 p.2 then (x p.1 - x p.2) ^ 2 else 0) :=
      (Fintype.sum_prod_type (fun p : Fin n × Fin n =>
        if (dda_kPath n k).Adj p.1 p.2 then (x p.1 - x p.2) ^ 2 else 0)).symm
    rw [hall]
    calc ∑ p ∈ S ∪ S.image Prod.swap, (x p.1 - x p.2) ^ 2
        = ∑ p ∈ S ∪ S.image Prod.swap,
            (if (dda_kPath n k).Adj p.1 p.2 then (x p.1 - x p.2) ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rcases Finset.mem_union.mp hp with h1 | h2
          · rw [if_pos (hS p h1).1]
          · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
            dsimp only [Prod.swap]
            rw [if_pos ((dda_kPath n k).adj_comm _ _ |>.mp (hS q hq).1)]
      _ ≤ ∑ p : Fin n × Fin n,
            (if (dda_kPath n k).Adj p.1 p.2 then (x p.1 - x p.2) ^ 2 else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun p => by split_ifs <;> positivity
  -- Small k <= 3: direct 1D path Poincare (no blocks needed!)
  by_cases hk3 : k ≤ 3
  · let w : Fin n → ℝ := fun i => ((dda_kPath n k).degree i : ℝ)
    have hw_nn : ∀ i, 0 ≤ w i := fun i => Nat.cast_nonneg _
    have hW_le : ∑ i : Fin n, w i ≤ 2 * (k : ℝ) * (n : ℝ) := by
      calc ∑ i : Fin n, w i
          ≤ ∑ _i : Fin n, (2 * (k : ℝ)) := Finset.sum_le_sum fun i _ => by
            have hdb : (dda_kPath n k).degree i ≤ 2 * k := (dda_kPath_deg_bounds hn hk hk_lt_n i).2
            dsimp [w]; exact_mod_cast hdb
        _ = 2 * (k : ℝ) * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hp1 := dda_1d_poincare_weighted (by omega) w x hw_nn hzero
    have hpath_le_E : ∑ r : Fin (n - 1),
        (x ⟨r.val + 1, by omega⟩ - x ⟨r.val, by omega⟩) ^ 2 ≤ E := by
      let S : Finset (Fin n × Fin n) := Finset.univ.image
        (fun r : Fin (n - 1) => (⟨r.val, by omega⟩, ⟨r.val + 1, by omega⟩))
      have hinj : Set.InjOn
          (fun r : Fin (n - 1) => ((⟨r.val, by omega⟩ : Fin n), (⟨r.val + 1, by omega⟩ : Fin n)))
          (Finset.univ : Finset (Fin (n - 1))) := by
        intro a _ b _ h
        exact Fin.ext (congr_arg (fun p => p.1.val) h)
      have hEq : ∑ p ∈ S, (x p.1 - x p.2) ^ 2 =
          ∑ r : Fin (n - 1), (x ⟨r.val + 1, by omega⟩ - x ⟨r.val, by omega⟩) ^ 2 := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hle := hE_ge_pairs S fun p hp => by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
        refine ⟨⟨by intro h; have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩, by dsimp; omega⟩
        show Int.natAbs ((r.val : ℤ) - ((r.val + 1 : ℕ) : ℤ)) ≤ k
        rw [show (r.val : ℤ) - ((r.val + 1 : ℕ) : ℤ) = -(1 : ℤ) by push_cast; ring]
        simpa using hk
      linarith
    have hcoeff : ((n : ℝ) * ∑ i : Fin n, w i) / 2 ≤ (k : ℝ) * (n : ℝ) ^ 2 := by nlinarith
    have hk_cubed : (k : ℝ) ^ 3 ≤ 27 := by
      have hkr : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
      nlinarith [sq_nonneg (k : ℝ)]
    have hV_le : ∑ i : Fin n, w i * (x i) ^ 2 ≤ (k : ℝ) * (n : ℝ) ^ 2 * E := by
      have hnn := Finset.sum_nonneg (fun r (_ : r ∈ (Finset.univ : Finset (Fin (n - 1)))) =>
        sq_nonneg (x ⟨r.val + 1, by omega⟩ - x ⟨r.val, by omega⟩))
      exact le_trans hp1 (mul_le_mul hcoeff hpath_le_E hnn (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hV_le
      (show 0 ≤ (1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 by positivity)
    have hcoef_le : (1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * ((k : ℝ) * (n : ℝ) ^ 2) ≤ 1 := by
      field_simp [hn_pos.ne']; linarith
    have : (1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * ((k : ℝ) * (n : ℝ) ^ 2 * E) ≤ E := by
      nlinarith
    exact le_trans hmul this
  -- General k >= 4: block-averaging with block size b = k / 3
  have hk4 : 4 ≤ k := by omega
  let b : ℕ := k / 3
  have hb_pos : 1 ≤ b := by omega
  have hb_ge : (k : ℝ) / 5 ≤ (b : ℝ) := by
    have : k ≤ 5 * b := by omega
    have : (k : ℝ) ≤ 5 * (b : ℝ) := by exact_mod_cast this
    linarith
  have h3b_le : 3 * b ≤ k := by omega
  let q : ℕ := n / b
  have hq_ge : 2 ≤ q := by
    have : 2 * b ≤ k ^ 2 := by nlinarith
    have : 2 * b ≤ n := by omega
    exact Nat.le_div_iff_mul_le hb_pos |>.mpr (by omega)
  have hq_le : (q : ℝ) ≤ (n : ℝ) / (b : ℝ) := by
    have : q * b ≤ n := Nat.div_mul_le_self n b
    have h1 : (q : ℝ) * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    have hb_r : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
    exact (le_div_iff₀ hb_r).mpr h1
  -- Partition Fin n into q blocks: block r (< q-1) has [r*b, (r+1)*b); last block has [(q-1)*b, n)
  let blk : Fin n → Fin q := fun i => ⟨min (i.val / b) (q - 1), by omega⟩
  let Bset : Fin q → Finset (Fin n) := fun r => Finset.univ.filter (fun i => blk i = r)
  have hblk_range : ∀ r : Fin q, ∀ i ∈ Bset r,
      r.val * b ≤ i.val ∧ i.val < (if r.val + 1 < q then (r.val + 1) * b else n) := by
    intro r i hi
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and, blk] at hi
    have hval := congr_arg Fin.val hi; dsimp at hval
    split_ifs with hlt
    · have hdiv : i.val / b = r.val := by omega
      exact ⟨by have := Nat.div_mul_le_self i.val b; rw [hdiv] at this; exact this,
             by have := Nat.lt_div_mul_add (a := i.val) hb_pos; rw [hdiv] at this; linarith⟩
    · have hrq : r.val = q - 1 := by omega
      have hdiv : q - 1 ≤ i.val / b := by omega
      exact ⟨by rw [hrq]; exact (Nat.le_div_iff_mul_le hb_pos).mp hdiv, i.isLt⟩
  have hblk_adj : ∀ r : Fin q, ∀ i ∈ Bset r, ∀ j ∈ Bset r, i ≠ j → (dda_kPath n k).Adj i j := by
    intro r i hi j hj hne
    have hri := hblk_range r i hi
    have hrj := hblk_range r j hj
    refine ⟨hne, ?_⟩
    have hdist : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ max (i.val - j.val) (j.val - i.val) := by
      by_cases hij : j.val ≤ i.val
      · rw [show (i.val : ℤ) - (j.val : ℤ) = ((i.val - j.val : ℕ) : ℤ) by omega,
          Int.natAbs_natCast]; exact le_max_left _ _
      · rw [show (i.val : ℤ) - (j.val : ℤ) = -((j.val - i.val : ℕ) : ℤ) by omega,
          Int.natAbs_neg, Int.natAbs_natCast]; exact le_max_right _ _
    refine le_trans hdist ?_
    split_ifs at hri hrj with hlt
    · have : (r.val + 1) * b = r.val * b + b := by ring
      omega
    · have hnb : n < (q + 1) * b := by
        have := Nat.lt_div_mul_add (a := n) hb_pos; dsimp [q]; linarith
      have hrq : r.val = q - 1 := by omega
      have hlen : n - r.val * b < 2 * b := by
        rw [hrq]
        have h1 : q * b + b = (q + 1) * b := by ring
        have h2 : (q - 1) * b + b = q * b := by
          have := Nat.sub_add_cancel (by omega : 1 ≤ q)
          calc (q - 1) * b + b = (q - 1 + 1) * b := by ring
            _ = q * b := by rw [this]
        omega
      omega
  have hblk_inter_adj : ∀ r : ℕ, (hr : r + 1 < q) →
      ∀ i ∈ Bset ⟨r, by omega⟩, ∀ j ∈ Bset ⟨r + 1, hr⟩,
      (dda_kPath n k).Adj i j ∧ i.val < j.val := by
    intro r hr i hi j hj
    have hri := hblk_range ⟨r, by omega⟩ i hi
    have hrj := hblk_range ⟨r + 1, hr⟩ j hj
    simp only [hr, ↓reduceIte] at hri
    have hlt_ij : i.val < j.val := by dsimp at hri hrj; omega
    have hdist : j.val - i.val < 3 * b := by
      split_ifs at hrj with hlt2
      · have h1 : (r + 1 + 1) * b = (r + 1) * b + b := by ring
        have h2 : (r + 1) * b = r * b + b := by ring
        dsimp at hri hrj; omega
      · have hnb : n < (q + 1) * b := by
          have := Nat.lt_div_mul_add (a := n) hb_pos; dsimp [q]; linarith
        have hrq : r + 1 = q - 1 := by dsimp at hlt2; omega
        have h1 : (r + 1) * b + b = q * b := by
          rw [hrq]
          have := Nat.sub_add_cancel (by omega : 1 ≤ q)
          calc (q - 1) * b + b = (q - 1 + 1) * b := by ring
            _ = q * b := by rw [this]
        have h2 : q * b + b = (q + 1) * b := by ring
        have h3 : (r + 1) * b = r * b + b := by ring
        dsimp at hri hrj; omega
    refine ⟨⟨by intro h; have := congr_arg Fin.val h; omega, ?_⟩, hlt_ij⟩
    rw [show (i.val : ℤ) - (j.val : ℤ) = -((j.val - i.val : ℕ) : ℤ) by omega,
      Int.natAbs_neg, Int.natAbs_natCast]
    omega
  have hBcard_ge : ∀ r : Fin q, b ≤ (Bset r).card := by
    intro r
    have hsub : (Finset.Ico (r.val * b) ((r.val + 1) * b)).card ≤ (Bset r).card := by
      refine Finset.card_le_card_of_injOn
        (fun t => if ht : t < n then ⟨t, ht⟩ else ⟨0, by omega⟩) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_Ico] at ht
        have hlt_n : t < n := by
          have hqb : q * b ≤ n := Nat.div_mul_le_self n b
          have : (r.val + 1) * b ≤ q * b := Nat.mul_le_mul_right b (by omega)
          omega
        simp only [Finset.mem_coe, hlt_n, ↓reduceDIte, Bset, Finset.mem_filter,
          Finset.mem_univ, true_and, blk]
        apply Fin.ext; dsimp
        have hdiv : t / b = r.val := by
          apply le_antisymm
          · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb_pos).mpr ht.2)
          · exact (Nat.le_div_iff_mul_le hb_pos).mpr ht.1
        rw [hdiv]; omega
      · intro t1 ht1 t2 ht2 heq
        simp only [Finset.mem_coe, Finset.mem_Ico] at ht1 ht2
        have hqb : q * b ≤ n := Nat.div_mul_le_self n b
        have hn1 : t1 < n := by have := Nat.mul_le_mul_right b (show r.val + 1 ≤ q by omega); omega
        have hn2 : t2 < n := by have := Nat.mul_le_mul_right b (show r.val + 1 ≤ q by omega); omega
        simp only [hn1, hn2, ↓reduceDIte] at heq
        exact congr_arg Fin.val heq
    have hcard : (Finset.Ico (r.val * b) ((r.val + 1) * b)).card = b := by
      simp [show (r.val + 1) * b = r.val * b + b by ring]
    omega
  -- Define degree weights and block degree-weighted averages
  let d : Fin n → ℝ := fun i => ((dda_kPath n k).degree i : ℝ)
  have hd_ge : ∀ i : Fin n, (k : ℝ) ≤ d i := fun i => by
    dsimp [d]; exact_mod_cast (dda_kPath_deg_bounds hn hk hk_lt_n i).1
  have hd_le : ∀ i : Fin n, d i ≤ 2 * (k : ℝ) := fun i => by
    dsimp [d]; exact_mod_cast (dda_kPath_deg_bounds hn hk hk_lt_n i).2
  let w : Fin q → ℝ := fun r => ∑ i ∈ Bset r, d i
  have hw_ge : ∀ r : Fin q, (b : ℝ) * (k : ℝ) ≤ w r := by
    intro r
    calc (b : ℝ) * (k : ℝ)
        ≤ ((Bset r).card : ℝ) * (k : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hk_pos.le; exact_mod_cast hBcard_ge r
      _ = ∑ _i ∈ Bset r, (k : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Bset r, d i := Finset.sum_le_sum fun i _ => hd_ge i
  have hw_pos : ∀ r : Fin q, 0 < w r := fun r =>
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hb_pos) hk_pos) (hw_ge r)
  let y : Fin q → ℝ := fun r => (∑ i ∈ Bset r, d i * x i) / w r
  have hpart : ∀ g : Fin n → ℝ, ∑ i : Fin n, g i = ∑ r : Fin q, ∑ i ∈ Bset r, g i := by
    intro g
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp [Bset]
    · intro r _ s _ hrs
      change Disjoint (Bset r) (Bset s)
      rw [Finset.disjoint_left]
      intro i hr hs
      simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hr hs
      exact hrs (hr.symm.trans hs)
  have hy_zero : ∑ r : Fin q, w r * y r = 0 := by
    have : ∑ r : Fin q, w r * y r = ∑ r : Fin q, ∑ i ∈ Bset r, d i * x i :=
      Finset.sum_congr rfl fun r _ => by dsimp [y]; field_simp [(hw_pos r).ne']
    rw [this, ← hpart]; exact hzero
  have hW_le : ∑ r : Fin q, w r ≤ 2 * (k : ℝ) * (n : ℝ) := by
    rw [show ∑ r : Fin q, w r = ∑ i : Fin n, d i from (hpart d).symm]
    calc ∑ i : Fin n, d i ≤ ∑ _i : Fin n, (2 * (k : ℝ)) := Finset.sum_le_sum fun i _ => hd_le i
      _ = 2 * (k : ℝ) * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- Pythagoras decomposition: sum d_i x_i^2 = sum_r sum_{i in B_r} d_i (x_i - y_r)^2 + sum_r w_r y_r^2
  have hpyth : ∑ i : Fin n, d i * (x i) ^ 2 =
      (∑ r : Fin q, ∑ i ∈ Bset r, d i * (x i - y r) ^ 2) + ∑ r : Fin q, w r * (y r) ^ 2 := by
    rw [hpart (fun i => d i * (x i) ^ 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hexp : ∑ i ∈ Bset r, d i * (x i - y r) ^ 2 =
        ∑ i ∈ Bset r, d i * (x i) ^ 2 - 2 * y r * ∑ i ∈ Bset r, d i * x i + w r * (y r) ^ 2 := by
      simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
      have h1 : ∑ i ∈ Bset r, d i * (y r) ^ 2 = w r * (y r) ^ 2 := (Finset.sum_mul _ _ _).symm
      rw [h1]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsum_dx : ∑ i ∈ Bset r, d i * x i = w r * y r := by
      dsimp [y]; field_simp [(hw_pos r).ne']
    rw [hexp, hsum_dx]; ring
  -- Within-block bound
  have hwithin : ∑ r : Fin q, ∑ i ∈ Bset r, d i * (x i - y r) ^ 2 ≤
      4 * (k : ℝ) / (b : ℝ) * ∑ r : Fin q, ∑ p ∈ (Bset r ×ˢ Bset r).filter (fun p => p.1.val < p.2.val),
        (x p.1 - x p.2) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hid : ∑ i ∈ Bset r, ∑ j ∈ Bset r, d i * d j * (x i - x j) ^ 2 =
        2 * w r * ∑ i ∈ Bset r, d i * (x i - y r) ^ 2 := by
      have hexp : ∑ i ∈ Bset r, ∑ j ∈ Bset r, d i * d j * (x i - x j) ^ 2 =
          ∑ i ∈ Bset r, ∑ j ∈ Bset r, d i * d j * ((x i - y r) - (x j - y r)) ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hexp]
      have hz_r : ∑ i ∈ Bset r, d i * (x i - y r) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hsd : ∑ i ∈ Bset r, d i * x i = w r * y r := by
          dsimp [y]; field_simp [(hw_pos r).ne']
        change ∑ i ∈ Bset r, d i * x i - w r * y r = 0
        rw [hsd, sub_self]
      have h2 : ∑ i ∈ Bset r, ∑ j ∈ Bset r, d i * d j * ((x i - y r) - (x j - y r)) ^ 2 =
          (∑ i ∈ Bset r, d i * (x i - y r) ^ 2) * (∑ j ∈ Bset r, d j) +
          (∑ i ∈ Bset r, d i) * (∑ j ∈ Bset r, d j * (x j - y r) ^ 2) -
          2 * (∑ i ∈ Bset r, d i * (x i - y r)) * (∑ j ∈ Bset r, d j * (x j - y r)) := by
        have hA : ∑ i ∈ Bset r, ∑ j ∈ Bset r, (d i * (x i - y r) ^ 2) * d j =
            (∑ i ∈ Bset r, d i * (x i - y r) ^ 2) * ∑ j ∈ Bset r, d j := by
          calc _ = ∑ i ∈ Bset r, (d i * (x i - y r) ^ 2) * ∑ j ∈ Bset r, d j :=
                Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ = _ := (Finset.sum_mul _ _ _).symm
        have hB : ∑ i ∈ Bset r, ∑ j ∈ Bset r, d i * (d j * (x j - y r) ^ 2) =
            (∑ i ∈ Bset r, d i) * ∑ j ∈ Bset r, d j * (x j - y r) ^ 2 := by
          calc _ = ∑ i ∈ Bset r, d i * ∑ j ∈ Bset r, d j * (x j - y r) ^ 2 :=
                Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ = _ := (Finset.sum_mul _ _ _).symm
        have hC : ∑ i ∈ Bset r, ∑ j ∈ Bset r, (d i * (x i - y r)) * (d j * (x j - y r)) =
            (∑ i ∈ Bset r, d i * (x i - y r)) * ∑ j ∈ Bset r, d j * (x j - y r) := by
          calc _ = ∑ i ∈ Bset r, (d i * (x i - y r)) * ∑ j ∈ Bset r, d j * (x j - y r) :=
                Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ = _ := (Finset.sum_mul _ _ _).symm
        rw [mul_assoc 2, ← hA, ← hB, ← hC, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2, hz_r]; dsimp [w]; ring
    have hub : ∑ i ∈ Bset r, ∑ j ∈ Bset r, d i * d j * (x i - x j) ^ 2 ≤
        8 * (k : ℝ) ^ 2 * ∑ p ∈ (Bset r ×ˢ Bset r).filter (fun p => p.1.val < p.2.val),
          (x p.1 - x p.2) ^ 2 := by
      have h1 : ∑ i ∈ Bset r, ∑ j ∈ Bset r, d i * d j * (x i - x j) ^ 2 ≤
          4 * (k : ℝ) ^ 2 * ∑ i ∈ Bset r, ∑ j ∈ Bset r, (x i - x j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hdd : d i * d j ≤ 4 * (k : ℝ) ^ 2 := by
          have := hd_le i; have := hd_le j
          nlinarith [Nat.cast_nonneg (α := ℝ) ((dda_kPath n k).degree i)]
        exact mul_le_mul_of_nonneg_right hdd (sq_nonneg _)
      have h2 : ∑ i ∈ Bset r, ∑ j ∈ Bset r, (x i - x j) ^ 2 =
          2 * ∑ p ∈ (Bset r ×ˢ Bset r).filter (fun p => p.1.val < p.2.val), (x p.1 - x p.2) ^ 2 := by
        let Slt := (Bset r ×ˢ Bset r).filter (fun p => p.1.val < p.2.val)
        let Sgt := (Bset r ×ˢ Bset r).filter (fun p => p.2.val < p.1.val)
        have hprod : ∑ i ∈ Bset r, ∑ j ∈ Bset r, (x i - x j) ^ 2 =
            ∑ p ∈ Bset r ×ˢ Bset r, (x p.1 - x p.2) ^ 2 :=
          (Finset.sum_product (Bset r) (Bset r) (fun p => (x p.1 - x p.2) ^ 2)).symm
        have hsplit : ∑ p ∈ Bset r ×ˢ Bset r, (x p.1 - x p.2) ^ 2 =
            ∑ p ∈ Slt, (x p.1 - x p.2) ^ 2 + ∑ p ∈ Sgt, (x p.1 - x p.2) ^ 2 := by
          have hdisj : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun p h1 h2 => by
            simp only [Slt, Sgt, Finset.mem_filter] at h1 h2; omega
          rw [← Finset.sum_union hdisj]
          symm
          refine Finset.sum_subset (fun p hp => by
            rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).1) ?_
          intro p hp hnot
          have hEq : p.1 = p.2 := by
            by_contra hne
            apply hnot
            rw [Finset.mem_union]
            have hlt_or := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
            rcases hlt_or with h | h
            · left; exact Finset.mem_filter.mpr ⟨hp, h⟩
            · right; exact Finset.mem_filter.mpr ⟨hp, h⟩
          simp [hEq]
        have hsym : ∑ p ∈ Sgt, (x p.1 - x p.2) ^ 2 = ∑ p ∈ Slt, (x p.1 - x p.2) ^ 2 := by
          refine Finset.sum_nbij' Prod.swap Prod.swap
            (fun p hp => by simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
            (fun p hp => by simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => by dsimp; ring)
        rw [hprod, hsplit, hsym]; ring
      rw [h2] at h1
      calc ∑ i ∈ Bset r, ∑ j ∈ Bset r, d i * d j * (x i - x j) ^ 2
          ≤ 4 * (k : ℝ) ^ 2 * (2 * ∑ p ∈ (Bset r ×ˢ Bset r).filter (fun p => p.1.val < p.2.val),
              (x p.1 - x p.2) ^ 2) := h1
        _ = 8 * (k : ℝ) ^ 2 * ∑ p ∈ (Bset r ×ˢ Bset r).filter (fun p => p.1.val < p.2.val),
              (x p.1 - x p.2) ^ 2 := by ring
    have hwl := hw_ge r
    have hnn : 0 ≤ ∑ i ∈ Bset r, d i * (x i - y r) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hb_r : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
    have : 2 * (b : ℝ) * (k : ℝ) * ∑ i ∈ Bset r, d i * (x i - y r) ^ 2 ≤
        8 * (k : ℝ) ^ 2 * ∑ p ∈ (Bset r ×ˢ Bset r).filter (fun p => p.1.val < p.2.val),
          (x p.1 - x p.2) ^ 2 :=
      calc 2 * (b : ℝ) * (k : ℝ) * ∑ i ∈ Bset r, d i * (x i - y r) ^ 2
          = 2 * ((b : ℝ) * (k : ℝ)) * ∑ i ∈ Bset r, d i * (x i - y r) ^ 2 := by ring
        _ ≤ 2 * w r * ∑ i ∈ Bset r, d i * (x i - y r) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwl (by norm_num : (0 : ℝ) ≤ 2)) hnn
        _ = ∑ i ∈ Bset r, ∑ j ∈ Bset r, d i * d j * (x i - x j) ^ 2 := hid.symm
        _ ≤ 8 * (k : ℝ) ^ 2 * ∑ p ∈ (Bset r ×ˢ Bset r).filter (fun p => p.1.val < p.2.val),
              (x p.1 - x p.2) ^ 2 := hub
    have hdiv := div_le_div_of_nonneg_right this (show 0 ≤ 2 * (b : ℝ) * (k : ℝ) by positivity)
    field_simp [hb_r.ne', hk_pos.ne'] at hdiv ⊢
    linarith
  -- Between-block bound using 1D weighted Poincare
  have hbetween : ∑ r : Fin q, w r * (y r) ^ 2 ≤
      4 * (n : ℝ) ^ 2 / (b : ℝ) ^ 4 * (k : ℝ) ^ 2 *
        ∑ r : Fin (q - 1),
          ∑ p ∈ Bset ⟨r.val, by omega⟩ ×ˢ Bset ⟨r.val + 1, by omega⟩, (x p.1 - x p.2) ^ 2 := by
    have hp1 := dda_1d_poincare_weighted (by omega) w y (fun r => (hw_pos r).le) hy_zero
    have hstep : ∀ r : Fin (q - 1),
        (y ⟨r.val + 1, by omega⟩ - y ⟨r.val, by omega⟩) ^ 2 ≤
          4 * (k : ℝ) ^ 2 / ((b : ℝ) ^ 2 * (k : ℝ) ^ 2) *
            ∑ p ∈ Bset ⟨r.val, by omega⟩ ×ˢ Bset ⟨r.val + 1, by omega⟩, (x p.1 - x p.2) ^ 2 := by
      intro r
      have hr' : r.val + 1 < q := by omega
      let r0 : Fin q := ⟨r.val, by omega⟩
      let r1 : Fin q := ⟨r.val + 1, hr'⟩
      have hdiff_eq : y r1 - y r0 =
          (∑ i ∈ Bset r0, ∑ j ∈ Bset r1, d i * d j * (x j - x i)) / (w r0 * w r1) := by
        have h1 : ∑ i ∈ Bset r0, ∑ j ∈ Bset r1, d i * d j * (x j - x i) =
            w r0 * (∑ j ∈ Bset r1, d j * x j) - (∑ i ∈ Bset r0, d i * x i) * w r1 := by
          have hA : ∑ i ∈ Bset r0, ∑ j ∈ Bset r1, d i * (d j * x j) =
              w r0 * (∑ j ∈ Bset r1, d j * x j) := by
            calc _ = ∑ i ∈ Bset r0, d i * (∑ j ∈ Bset r1, d j * x j) :=
                  Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
              _ = _ := (Finset.sum_mul _ _ _).symm
          have hB : ∑ i ∈ Bset r0, ∑ j ∈ Bset r1, (d i * x i) * d j =
              (∑ i ∈ Bset r0, d i * x i) * w r1 := by
            calc _ = ∑ i ∈ Bset r0, (d i * x i) * ∑ j ∈ Bset r1, d j :=
                  Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
              _ = _ := (Finset.sum_mul _ _ _).symm
          rw [← hA, ← hB, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1]; dsimp [y]
        field_simp [(hw_pos r0).ne', (hw_pos r1).ne']
      rw [hdiff_eq, div_pow]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Bset r0 ×ˢ Bset r1)
        (fun p => Real.sqrt (d p.1 * d p.2)) (fun p => Real.sqrt (d p.1 * d p.2) * (x p.2 - x p.1))
      have hlhs_eq : ∑ p ∈ Bset r0 ×ˢ Bset r1,
          Real.sqrt (d p.1 * d p.2) * (Real.sqrt (d p.1 * d p.2) * (x p.2 - x p.1)) =
          ∑ i ∈ Bset r0, ∑ j ∈ Bset r1, d i * d j * (x j - x i) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hnn : 0 ≤ d i * d j := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        rw [← mul_assoc, Real.mul_self_sqrt hnn]
      have hwt_eq : ∑ p ∈ Bset r0 ×ˢ Bset r1, Real.sqrt (d p.1 * d p.2) ^ 2 = w r0 * w r1 := by
        rw [Finset.sum_product]
        calc ∑ i ∈ Bset r0, ∑ j ∈ Bset r1, Real.sqrt (d i * d j) ^ 2
            = ∑ i ∈ Bset r0, ∑ j ∈ Bset r1, d i * d j :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          _ = ∑ i ∈ Bset r0, d i * w r1 :=
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          _ = w r0 * w r1 := (Finset.sum_mul _ _ _).symm
      have hrhs_eq : ∑ p ∈ Bset r0 ×ˢ Bset r1, (Real.sqrt (d p.1 * d p.2) * (x p.2 - x p.1)) ^ 2 ≤
          4 * (k : ℝ) ^ 2 * ∑ p ∈ Bset r0 ×ˢ Bset r1, (x p.1 - x p.2) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        have hdd : d p.1 * d p.2 ≤ 4 * (k : ℝ) ^ 2 := by
          have h1 := hd_le p.1; have h2 := hd_le p.2
          have hnn1 : 0 ≤ d p.1 := Nat.cast_nonneg _
          calc d p.1 * d p.2 ≤ (2 * (k : ℝ)) * (2 * (k : ℝ)) := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
            _ = 4 * (k : ℝ) ^ 2 := by ring
        have : (x p.2 - x p.1) ^ 2 = (x p.1 - x p.2) ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hdd (sq_nonneg _)
      rw [hlhs_eq, hwt_eq] at hcs
      have hnum : (∑ i ∈ Bset r0, ∑ j ∈ Bset r1, d i * d j * (x j - x i)) ^ 2 ≤
          (w r0 * w r1) * (4 * (k : ℝ) ^ 2 * ∑ p ∈ Bset r0 ×ˢ Bset r1, (x p.1 - x p.2) ^ 2) :=
        le_trans hcs (mul_le_mul_of_nonneg_left hrhs_eq (mul_nonneg (hw_pos r0).le (hw_pos r1).le))
      have hden_ge : (b : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ w r0 * w r1 := by
        have h0 := hw_ge r0; have h1 := hw_ge r1
        calc (b : ℝ) ^ 2 * (k : ℝ) ^ 2 = ((b : ℝ) * (k : ℝ)) * ((b : ℝ) * (k : ℝ)) := by ring
          _ ≤ w r0 * w r1 := mul_le_mul h0 h1 (by positivity) (hw_pos r0).le
      have hpw : 0 < w r0 * w r1 := mul_pos (hw_pos r0) (hw_pos r1)
      have hS_nn : 0 ≤ ∑ p ∈ Bset r0 ×ˢ Bset r1, (x p.1 - x p.2) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hstep1 : (∑ i ∈ Bset r0, ∑ j ∈ Bset r1, d i * d j * (x j - x i)) ^ 2 / (w r0 * w r1) ^ 2 ≤
          (4 * (k : ℝ) ^ 2 * ∑ p ∈ Bset r0 ×ˢ Bset r1, (x p.1 - x p.2) ^ 2) / (w r0 * w r1) := by
        rw [sq (w r0 * w r1), div_le_div_iff₀ (mul_pos hpw hpw) hpw]
        exact (mul_le_mul_of_nonneg_right hnum hpw.le).trans_eq (by ring)
      have hstep2 : (4 * (k : ℝ) ^ 2 * ∑ p ∈ Bset r0 ×ˢ Bset r1, (x p.1 - x p.2) ^ 2) / (w r0 * w r1) ≤
          4 * (k : ℝ) ^ 2 / ((b : ℝ) ^ 2 * (k : ℝ) ^ 2) *
            ∑ p ∈ Bset r0 ×ˢ Bset r1, (x p.1 - x p.2) ^ 2 := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) hS_nn)
          (mul_pos (pow_pos (Nat.cast_pos.mpr hb_pos) 2) (pow_pos hk_pos 2)) hden_ge
      exact hstep1.trans hstep2
    have hsum_step := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (q - 1)))) fun r _ => hstep r
    rw [← Finset.mul_sum] at hsum_step
    have hcoef_q : ((q : ℝ) * ∑ r : Fin q, w r) / 2 ≤ (k : ℝ) * (n : ℝ) ^ 2 / (b : ℝ) := by
      have hb_r : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
      have := mul_le_mul hq_le hW_le (Finset.sum_nonneg fun r _ => (hw_pos r).le) (by positivity)
      have : (n : ℝ) / (b : ℝ) * (2 * (k : ℝ) * (n : ℝ)) / 2 = (k : ℝ) * (n : ℝ) ^ 2 / (b : ℝ) := by ring
      linarith
    have hcomb := le_trans hp1 (mul_le_mul hcoef_q hsum_step
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hb_r : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
    have hcoef_fin : (k : ℝ) * (n : ℝ) ^ 2 / (b : ℝ) * (4 * (k : ℝ) ^ 2 / ((b : ℝ) ^ 2 * (k : ℝ) ^ 2)) ≤
        4 * (n : ℝ) ^ 2 / (b : ℝ) ^ 4 * (k : ℝ) ^ 2 := by
      have hbk : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show b ≤ k by omega)
      calc (k : ℝ) * (n : ℝ) ^ 2 / (b : ℝ) * (4 * (k : ℝ) ^ 2 / ((b : ℝ) ^ 2 * (k : ℝ) ^ 2))
          = 4 * (n : ℝ) ^ 2 / (b : ℝ) ^ 4 * ((k : ℝ) * (b : ℝ)) := by
            field_simp [hb_r.ne', hk_pos.ne']
        _ ≤ 4 * (n : ℝ) ^ 2 / (b : ℝ) ^ 4 * ((k : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbk hk_pos.le) (by positivity)
        _ = 4 * (n : ℝ) ^ 2 / (b : ℝ) ^ 4 * (k : ℝ) ^ 2 := by ring
    have hsnn := Finset.sum_nonneg fun r (_ : r ∈ (Finset.univ : Finset (Fin (q - 1)))) =>
      Finset.sum_nonneg fun p (_ : p ∈ Bset ⟨r.val, by omega⟩ ×ˢ Bset ⟨r.val + 1, by omega⟩) =>
        sq_nonneg (x p.1 - x p.2)
    have hfin := mul_le_mul_of_nonneg_right hcoef_fin hsnn
    rw [← mul_assoc] at hcomb
    exact hcomb.trans hfin
  -- Combine within-block and between-block edge sums into E (all disjoint ordered pairs!)
  let Sw : Finset (Fin n × Fin n) :=
    Finset.univ.biUnion fun r : Fin q => (Bset r ×ˢ Bset r).filter (fun p => p.1.val < p.2.val)
  let Sb : Finset (Fin n × Fin n) :=
    Finset.univ.biUnion fun r : Fin (q - 1) =>
      Bset ⟨r.val, by omega⟩ ×ˢ Bset ⟨r.val + 1, by omega⟩
  have hS_disj : Disjoint Sw Sb := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp h2
    have h1b := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hr).1).1).2
    have h1c := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hr).1).2).2
    have h2a := (Finset.mem_filter.mp (Finset.mem_product.mp hs).1).2
    have h2b := (Finset.mem_filter.mp (Finset.mem_product.mp hs).2).2
    have heq := congr_arg Fin.val (h2a.symm.trans (h1b.trans h1c.symm |>.trans h2b))
    dsimp at heq; omega
  have hSw_eq : ∑ p ∈ Sw, (x p.1 - x p.2) ^ 2 =
      ∑ r : Fin q, ∑ p ∈ (Bset r ×ˢ Bset r).filter (fun p => p.1.val < p.2.val), (x p.1 - x p.2) ^ 2 := by
    refine Finset.sum_biUnion fun r _ s _ hrs => Finset.disjoint_left.mpr fun p h1 h2 => ?_
    have ha := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).2
    have hb := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).2
    exact hrs (ha.symm.trans hb)
  have hSb_eq : ∑ p ∈ Sb, (x p.1 - x p.2) ^ 2 =
      ∑ r : Fin (q - 1),
        ∑ p ∈ Bset ⟨r.val, by omega⟩ ×ˢ Bset ⟨r.val + 1, by omega⟩, (x p.1 - x p.2) ^ 2 := by
    refine Finset.sum_biUnion fun r _ s _ hrs => Finset.disjoint_left.mpr fun p h1 h2 => ?_
    have ha := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have hb := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    exact hrs (Fin.ext (congr_arg (Fin.val : Fin q → ℕ) (ha.symm.trans hb)))
  have hsum_le_E : ∑ p ∈ Sw, (x p.1 - x p.2) ^ 2 + ∑ p ∈ Sb, (x p.1 - x p.2) ^ 2 ≤ E := by
    rw [← Finset.sum_union hS_disj]
    refine hE_ge_pairs (Sw ∪ Sb) fun p hp => ?_
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h1
      have hmem := Finset.mem_filter.mp hr
      have hprod := Finset.mem_product.mp hmem.1
      have hne : p.1 ≠ p.2 := fun h => by rw [h] at hmem; omega
      exact ⟨hblk_adj r p.1 hprod.1 p.2 hprod.2 hne, hmem.2⟩
    · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h2
      have hprod := Finset.mem_product.mp hr
      exact hblk_inter_adj r.val (by omega) p.1 hprod.1 p.2 hprod.2
  have ⟨hcoef1, hcoef2⟩ := dda_kPath_coefs hb_pos hk (by omega : k ≤ n) (by linarith)
  have hSw_nn : 0 ≤ ∑ p ∈ Sw, (x p.1 - x p.2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSb_nn : 0 ≤ ∑ p ∈ Sb, (x p.1 - x p.2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV_le : ∑ i : Fin n, d i * (x i) ^ 2 ≤ 2520 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 * E := by
    have hnk_nn : 0 ≤ (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by positivity
    have h1a : 20 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤ 2520 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (by norm_num : (20 : ℝ) ≤ 2520) hnk_nn
      simpa only [mul_div_assoc] using h
    have h1b : 2500 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤ 2520 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (by norm_num : (2500 : ℝ) ≤ 2520) hnk_nn
      simpa only [mul_div_assoc] using h
    have h1 : 20 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 * ∑ p ∈ Sw, (x p.1 - x p.2) ^ 2 +
        2500 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 * ∑ p ∈ Sb, (x p.1 - x p.2) ^ 2 ≤
        2520 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 * (∑ p ∈ Sw, (x p.1 - x p.2) ^ 2 + ∑ p ∈ Sb, (x p.1 - x p.2) ^ 2) :=
      (add_le_add (mul_le_mul_of_nonneg_right h1a hSw_nn) (mul_le_mul_of_nonneg_right h1b hSb_nn)).trans_eq (by ring)
    have h2 : 2520 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 * (∑ p ∈ Sw, (x p.1 - x p.2) ^ 2 + ∑ p ∈ Sb, (x p.1 - x p.2) ^ 2) ≤
        2520 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 * E :=
      mul_le_mul_of_nonneg_left hsum_le_E (by positivity)
    rw [← hSw_eq] at hwithin
    rw [← hSb_eq] at hbetween
    calc ∑ i : Fin n, d i * (x i) ^ 2
        = (∑ r : Fin q, ∑ i ∈ Bset r, d i * (x i - y r) ^ 2) + ∑ r : Fin q, w r * (y r) ^ 2 := hpyth
      _ ≤ 4 * (k : ℝ) / (b : ℝ) * ∑ p ∈ Sw, (x p.1 - x p.2) ^ 2 +
          4 * (n : ℝ) ^ 2 / (b : ℝ) ^ 4 * (k : ℝ) ^ 2 * ∑ p ∈ Sb, (x p.1 - x p.2) ^ 2 :=
          add_le_add hwithin hbetween
      _ ≤ 20 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 * ∑ p ∈ Sw, (x p.1 - x p.2) ^ 2 +
          2500 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 * ∑ p ∈ Sb, (x p.1 - x p.2) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hcoef1 hSw_nn) (mul_le_mul_of_nonneg_right hcoef2 hSb_nn)
      _ ≤ 2520 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 * (∑ p ∈ Sw, (x p.1 - x p.2) ^ 2 + ∑ p ∈ Sb, (x p.1 - x p.2) ^ 2) := h1
      _ ≤ 2520 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 * E := h2
  have hmul := mul_le_mul_of_nonneg_left hV_le
    (show 0 ≤ (1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 by positivity)
  have hcancel : (1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * (2520 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 * E) = E := by
    field_simp [hn_pos.ne', hk_pos.ne']
  exact hmul.trans_eq hcancel

/-! ### Claim 7: Lemma 5 (Eigenvalues of k-connected paths) -/

/-- Lemma 5 (Appendix C): Normalized Laplacian spectral gap of k-connected path is Theta(k^2/n^2). -/
def aux_claim_7 : Prop :=
  ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧
    ∀ (n k : ℕ) (hn : 2 ≤ n), 1 ≤ k → k ^ 2 ≤ n →
      let hL := dda_normLap_herm (dda_kPath n k)
      let lam := hL.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩
      c1 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ lam ∧ lam ≤ c2 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2

/-! ### Claim 7 proof: Lemma 5 (Eigenvalues of k-connected paths) -/

lemma dda_sum_centered_sq (n : ℕ) :
    ∑ i : Fin n, ((i.val : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ i : Fin (m + 1), ((i.val : ℝ) - (((m + 1 : ℕ) : ℝ) - 1) / 2) ^ 2 =
        ∑ i : Fin m, (((i.val : ℝ) - ((m : ℝ) - 1) / 2) - 1 / 2) ^ 2 +
        ((m : ℝ) / 2) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_castSucc]; push_cast; ring
      · simp; push_cast; ring
    have hexp : ∑ i : Fin m, (((i.val : ℝ) - ((m : ℝ) - 1) / 2) - 1 / 2) ^ 2 =
        (∑ i : Fin m, ((i.val : ℝ) - ((m : ℝ) - 1) / 2) ^ 2) -
        (∑ i : Fin m, ((i.val : ℝ) - ((m : ℝ) - 1) / 2)) +
        ∑ _i : Fin m, (1 / 4 : ℝ) := by
      have hterm : ∀ i : Fin m, (((i.val : ℝ) - ((m : ℝ) - 1) / 2) - 1 / 2) ^ 2 =
          ((i.val : ℝ) - ((m : ℝ) - 1) / 2) ^ 2 - ((i.val : ℝ) - ((m : ℝ) - 1) / 2) + 1 / 4 :=
        fun _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hzero : ∑ i : Fin m, ((i.val : ℝ) - ((m : ℝ) - 1) / 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hnat : 2 * ∑ i : Fin m, i.val = m * (m - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => k) m, mul_comm 2, Finset.sum_range_id_mul_two, mul_comm]
      cases m with
      | zero => simp
      | succ r =>
        have hreal : 2 * ∑ i : Fin (r + 1), (i.val : ℝ) = ((r + 1 : ℕ) : ℝ) * (r : ℝ) := by
          have := congr_arg (fun t : ℕ => (t : ℝ)) hnat
          push_cast at this; simpa using this
        push_cast at hreal ⊢; linarith
    have hconst : ∑ _i : Fin m, (1 / 4 : ℝ) = (m : ℝ) / 4 := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsplit, hexp, ih, hzero, hconst]
    push_cast; ring

lemma dda_kPath_deg_rev {n k : ℕ} (i : Fin n) :
    (dda_kPath n k).degree ⟨n - 1 - i.val, by omega⟩ = (dda_kPath n k).degree i := by
  let rev : Fin n ≃ Fin n :=
    { toFun := fun j => ⟨n - 1 - j.val, by omega⟩
      invFun := fun j => ⟨n - 1 - j.val, by omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun j => Fin.ext (by dsimp; omega) }
  have hcard : ((dda_kPath n k).neighborFinset (rev i)).card =
      ((dda_kPath n k).neighborFinset i).card := by
    refine Finset.card_nbij' rev rev ?_ ?_ (fun a _ => rev.left_inv a) (fun a _ => rev.right_inv a)
    · intro j hj
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hj ⊢
      refine ⟨fun h => hj.1 (by
        have hi := i.isLt; have hj' := j.isLt
        have hv := congr_arg Fin.val h; dsimp [rev] at hv
        apply Fin.ext; dsimp [rev]; omega), ?_⟩
      have hd : Int.natAbs (((rev i).val : ℤ) - ((rev j).val : ℤ)) =
          Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
        dsimp [rev]
        rw [show ((n - 1 - i.val : ℕ) : ℤ) - ((n - 1 - j.val : ℕ) : ℤ) =
          -((i.val : ℤ) - (j.val : ℤ)) by omega, Int.natAbs_neg]
      have hj2 := hj.2
      change Int.natAbs (((rev i).val : ℤ) - (j.val : ℤ)) ≤ k at hj2
      change Int.natAbs ((i.val : ℤ) - ((rev j).val : ℤ)) ≤ k
      have hd2 : Int.natAbs ((i.val : ℤ) - ((rev j).val : ℤ)) =
          Int.natAbs (((rev i).val : ℤ) - (j.val : ℤ)) := by
        dsimp [rev]
        rw [show (i.val : ℤ) - ((n - 1 - j.val : ℕ) : ℤ) =
          -(((n - 1 - i.val : ℕ) : ℤ) - (j.val : ℤ)) by omega, Int.natAbs_neg]
      rwa [hd2]
    · intro j hj
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hj ⊢
      refine ⟨fun h => hj.1 (by
        have hi := i.isLt; have hj' := j.isLt
        have hv := congr_arg Fin.val h; dsimp [rev] at hv
        apply Fin.ext; omega), ?_⟩
      have hj2 := hj.2
      change Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k at hj2
      change Int.natAbs (((rev i).val : ℤ) - ((rev j).val : ℤ)) ≤ k
      dsimp [rev]
      rwa [show ((n - 1 - i.val : ℕ) : ℤ) - ((n - 1 - j.val : ℕ) : ℤ) =
        -((i.val : ℤ) - (j.val : ℤ)) by omega, Int.natAbs_neg]
  exact hcard

-- === MODULE: M07_Part.lean ===
theorem aux_prove_claim_7 : aux_claim_7 := by
  refine ⟨1 / 2520, 16, by norm_num, by norm_num, ?_⟩
  intro n k hn hk hkn hL lam
  have hk_lt : k < n := by nlinarith
  have hdeg : ∀ i : Fin n, 1 ≤ (dda_kPath n k).degree i :=
    dda_deg_pos_of_conn hn (dda_kPath_conn (by omega) hk)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  constructor
  · exact dda_lap_lam_nm1_ge_of_poincare hn (dda_kPath n k) hdeg
      (fun x hx => dda_kPath_poincare hn hk hkn x hx)
  · let x : Fin n → ℝ := fun i => (i.val : ℝ) - ((n : ℝ) - 1) / 2
    have hzero : ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * x i = 0 := by
      let rev : Fin n ≃ Fin n :=
        { toFun := fun j => ⟨n - 1 - j.val, by omega⟩
          invFun := fun j => ⟨n - 1 - j.val, by omega⟩
          left_inv := fun j => Fin.ext (by dsimp; omega)
          right_inv := fun j => Fin.ext (by dsimp; omega) }
      have hsym : ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * x i =
          -(∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * x i) := by
        calc ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * x i
            = ∑ i : Fin n, ((dda_kPath n k).degree (rev i) : ℝ) * x (rev i) :=
              (Equiv.sum_comp rev (fun i => ((dda_kPath n k).degree i : ℝ) * x i)).symm
          _ = ∑ i : Fin n, -(((dda_kPath n k).degree i : ℝ) * x i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hdeg_r : (dda_kPath n k).degree (rev i) = (dda_kPath n k).degree i :=
                dda_kPath_deg_rev i
              rw [hdeg_r]
              have hxrev : x (rev i) = -x i := by
                dsimp [x, rev]
                have hcast : ((n - 1 - i.val : ℕ) : ℝ) = (n : ℝ) - 1 - (i.val : ℝ) := by
                  rw [Nat.cast_sub (by omega : i.val ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
                  push_cast; ring
                linarith
              rw [hxrev]; ring
          _ = -(∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * x i) := Finset.sum_neg_distrib _
      linarith
    have hV_lb : (k : ℝ) * (n : ℝ) ^ 3 / 16 ≤
        ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2 := by
      have h1 : (k : ℝ) * ∑ i : Fin n, (x i) ^ 2 ≤
          ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast (dda_kPath_deg_bounds hn hk hk_lt i).1
      rw [dda_sum_centered_sq n] at h1
      have h2 : (n : ℝ) ^ 2 / 16 ≤ ((n : ℝ) ^ 2 - 1) / 12 := by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      have h3 : (k : ℝ) * (n : ℝ) ^ 3 / 16 ≤ (k : ℝ) * ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12) := by
        have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hk_pos.le hn_pos.le)
        linarith
      exact le_trans h3 h1
    have hV_pos : 0 < ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2 :=
      lt_of_lt_of_le (by positivity) hV_lb
    have hE_ub : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) ≤
        (k : ℝ) ^ 3 * (n : ℝ) := by
      have hpair : ∀ i j : Fin n,
          (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) ≤
          (if (dda_kPath n k).Adj i j then (k : ℝ) ^ 2 else 0) := by
        intro i j; split_ifs with hadj
        · have hd : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k := hadj.2
          have habs : |x i - x j| ≤ (k : ℝ) := by
            have hdiff : x i - x j = ((i.val : ℤ) - (j.val : ℤ) : ℤ) := by
              dsimp [x]; push_cast; ring
            rw [hdiff]
            have : |(Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) : ℝ)| ≤ (k : ℝ) := by
              rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hd
            have heq : |(((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ)| =
                (Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) : ℝ) := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            rw [heq]; exact_mod_cast hd
          calc (x i - x j) ^ 2 = |x i - x j| ^ 2 := (sq_abs _).symm
            _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        · exact le_rfl
      have hs1 : ∑ i : Fin n, ∑ j : Fin n,
          (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) ≤
          (k : ℝ) ^ 2 * ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) := by
        calc _ ≤ ∑ i : Fin n, ∑ j : Fin n,
              (if (dda_kPath n k).Adj i j then (k : ℝ) ^ 2 else 0) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
          _ = ∑ i : Fin n, (k : ℝ) ^ 2 * ∑ j : Fin n,
              (if (dda_kPath n k).Adj i j then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          _ = (k : ℝ) ^ 2 * ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [dda_sum_adj_eq_deg]
      have hs2 : ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) ≤ 2 * (k : ℝ) * (n : ℝ) := by
        calc _ ≤ ∑ _i : Fin n, (2 * (k : ℝ)) := Finset.sum_le_sum fun i _ => by
              exact_mod_cast (dda_kPath_deg_bounds hn hk hk_lt i).2
          _ = 2 * (k : ℝ) * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      nlinarith [sq_nonneg (k : ℝ)]
    have hhub : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) ≤
        (16 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hV_lb
        (show 0 ≤ 16 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 by positivity)
      have heq : 16 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 * ((k : ℝ) * (n : ℝ) ^ 3 / 16) =
          (k : ℝ) ^ 3 * (n : ℝ) := by field_simp [hn_pos.ne']
      linarith
    exact dda_lap_lam_nm1_le_of_test hn (dda_kPath n k) hdeg x hzero hV_pos hhub

/-! ### Supergraph Poincare helper, cycle/grid graph bounds -/

lemma dda_poincare_supergraph {n : ℕ} (hn : 2 ≤ n)
    {H G : SimpleGraph (Fin n)} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hsub : H ≤ G) (hdegH : ∀ i : Fin n, 1 ≤ H.degree i)
    {c C_deg : ℝ} (hc : 0 ≤ c) (hCd : 1 ≤ C_deg)
    (hdr : ∀ i : Fin n, (G.degree i : ℝ) ≤ C_deg * (H.degree i : ℝ))
    (hP : ∀ x : Fin n → ℝ, ∑ i : Fin n, (H.degree i : ℝ) * x i = 0 →
      c * ∑ i : Fin n, (H.degree i : ℝ) * (x i) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (if H.Adj i j then (x i - x j) ^ 2 else 0)) :
    ∀ x : Fin n → ℝ, ∑ i : Fin n, (G.degree i : ℝ) * x i = 0 →
      (c / C_deg) * ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i - x j) ^ 2 else 0) := by
  intro x hzero
  have hWH_pos : 0 < ∑ i : Fin n, (H.degree i : ℝ) := by
    have h1 : (1 : ℝ) ≤ (H.degree ⟨0, by omega⟩ : ℝ) := by exact_mod_cast hdegH ⟨0, by omega⟩
    exact lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one h1)
      (Finset.single_le_sum (f := fun i : Fin n => (H.degree i : ℝ)) (fun i _ => Nat.cast_nonneg _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
  let mu : ℝ := (∑ i : Fin n, (H.degree i : ℝ) * x i) / ∑ i : Fin n, (H.degree i : ℝ)
  have hshift_G : ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2 ≤
      ∑ i : Fin n, (G.degree i : ℝ) * (x i - mu) ^ 2 := by
    have hexp : ∑ i : Fin n, (G.degree i : ℝ) * (x i - mu) ^ 2 =
        ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2 -
        2 * mu * ∑ i : Fin n, (G.degree i : ℝ) * x i +
        mu ^ 2 * ∑ i : Fin n, (G.degree i : ℝ) := by
      have hterm : ∀ i : Fin n, (G.degree i : ℝ) * (x i - mu) ^ 2 =
          (G.degree i : ℝ) * (x i) ^ 2 - 2 * mu * ((G.degree i : ℝ) * x i) + mu ^ 2 * (G.degree i : ℝ) :=
        fun _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hzero]
    have hnn : 0 ≤ mu ^ 2 * ∑ i : Fin n, (G.degree i : ℝ) :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    linarith
  have hmean_H : ∑ i : Fin n, (H.degree i : ℝ) * (x i - mu) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp [mu]; field_simp [hWH_pos.ne']; ring
  have hdeg_cmp : (c / C_deg) * ∑ i : Fin n, (G.degree i : ℝ) * (x i - mu) ^ 2 ≤
      c * ∑ i : Fin n, (H.degree i : ℝ) * (x i - mu) ^ 2 := by
    have hCd_pos : 0 < C_deg := by linarith
    have hs : ∑ i : Fin n, (G.degree i : ℝ) * (x i - mu) ^ 2 ≤
        C_deg * ∑ i : Fin n, (H.degree i : ℝ) * (x i - mu) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hdr i) (sq_nonneg _)
    calc (c / C_deg) * ∑ i : Fin n, (G.degree i : ℝ) * (x i - mu) ^ 2
        ≤ (c / C_deg) * (C_deg * ∑ i : Fin n, (H.degree i : ℝ) * (x i - mu) ^ 2) :=
          mul_le_mul_of_nonneg_left hs (div_nonneg hc hCd_pos.le)
      _ = c * ∑ i : Fin n, (H.degree i : ℝ) * (x i - mu) ^ 2 := by field_simp [hCd_pos.ne']
  have hE_cmp : ∑ i : Fin n, ∑ j : Fin n, (if H.Adj i j then ((x i - mu) - (x j - mu)) ^ 2 else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i - x j) ^ 2 else 0) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      split_ifs with h1 h2
      · ring_nf; exact le_rfl
      · exact absurd (hsub h1) h2
      · positivity
      · exact le_rfl
  calc (c / C_deg) * ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2
      ≤ (c / C_deg) * ∑ i : Fin n, (G.degree i : ℝ) * (x i - mu) ^ 2 :=
        mul_le_mul_of_nonneg_left hshift_G (div_nonneg hc (by linarith))
    _ ≤ c * ∑ i : Fin n, (H.degree i : ℝ) * (x i - mu) ^ 2 := hdeg_cmp
    _ ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (if H.Adj i j then ((x i - mu) - (x j - mu)) ^ 2 else 0) :=
        hP (fun i => x i - mu) hmean_H
    _ ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i - x j) ^ 2 else 0) :=
        mul_le_mul_of_nonneg_left hE_cmp (by norm_num)

lemma dda_kCycle_deg_bounds {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n) (i : Fin n) :
    k ≤ (dda_kCycle n k).degree i ∧ (dda_kCycle n k).degree i ≤ 2 * k := by
  have hsub : dda_kPath n k ≤ dda_kCycle n k := fun a b h => ⟨h.1, le_trans (min_le_left _ _) h.2⟩
  constructor
  · exact le_trans (dda_kPath_deg_bounds hn hk hkn i).1
      (SimpleGraph.degree_le_of_le (G := dda_kPath n k) (H := dda_kCycle n k) hsub)
  · -- Map each cyclic offset d in {1..k} to (i+d) mod n and (i+n-d) mod n
    let fset : Finset (Fin n) :=
      (Finset.Icc 1 k).image (fun d => ⟨(i.val + d) % n, Nat.mod_lt _ (by omega)⟩) ∪
      (Finset.Icc 1 k).image (fun d => ⟨(i.val + n - d) % n, Nat.mod_lt _ (by omega)⟩)
    have hsub_f : (dda_kCycle n k).neighborFinset i ⊆ fset := by
      intro j hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      change i ≠ j ∧ min (Int.natAbs ((i.val : ℤ) - (j.val : ℤ)))
        (n - Int.natAbs ((i.val : ℤ) - (j.val : ℤ))) ≤ k at hj
      have hne : i.val ≠ j.val := fun h => hj.1 (Fin.ext h)
      rw [Finset.mem_union]
      by_cases hlt : i.val < j.val
      · have hd_eq : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = j.val - i.val := by
          rw [show (i.val : ℤ) - (j.val : ℤ) = -((j.val - i.val : ℕ) : ℤ) by omega,
            Int.natAbs_neg, Int.natAbs_natCast]
        rcases min_le_iff.mp hj.2 with h1 | h2
        · left; refine Finset.mem_image.mpr ⟨j.val - i.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          apply Fin.ext; dsimp; rw [show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        · right; refine Finset.mem_image.mpr ⟨n - (j.val - i.val), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          apply Fin.ext; dsimp
          rw [show i.val + n - (n - (j.val - i.val)) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
      · have hgt : j.val < i.val := by omega
        have hd_eq : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = i.val - j.val := by
          rw [show (i.val : ℤ) - (j.val : ℤ) = ((i.val - j.val : ℕ) : ℤ) by omega,
            Int.natAbs_natCast]
        rcases min_le_iff.mp hj.2 with h1 | h2
        · right; refine Finset.mem_image.mpr ⟨i.val - j.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          apply Fin.ext; dsimp
          rw [show i.val + n - (i.val - j.val) = j.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · left; refine Finset.mem_image.mpr ⟨n - (i.val - j.val), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          apply Fin.ext; dsimp
          rw [show i.val + (n - (i.val - j.val)) = j.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    calc (dda_kCycle n k).degree i ≤ fset.card := Finset.card_le_card hsub_f
      _ ≤ ((Finset.Icc 1 k).image _).card + ((Finset.Icc 1 k).image _).card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 k).card + (Finset.Icc 1 k).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * k := by rw [Nat.card_Icc]; omega

private lemma dda_kGrid_deg_eq {m k : ℕ} (hm : 2 ≤ m) (i : Fin (m * m)) :
    (dda_kGrid m k).degree i =
      (dda_kPath m k).degree ⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩ +
      (dda_kPath m k).degree ⟨i.val % m, Nat.mod_lt _ (by omega)⟩ := by
  let r0 : Fin m := ⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩
  let c0 : Fin m := ⟨i.val % m, Nat.mod_lt _ (by omega)⟩
  let Hset : Finset (Fin (m * m)) := ((dda_kPath m k).neighborFinset c0).image
    (fun c => ⟨r0.val * m + c.val, by nlinarith [r0.isLt, c.isLt]⟩)
  let Vset : Finset (Fin (m * m)) := ((dda_kPath m k).neighborFinset r0).image
    (fun r => ⟨r.val * m + c0.val, by nlinarith [r.isLt, c0.isLt]⟩)
  have hdiv_mod : ∀ a b : ℕ, b < m → (a * m + b) / m = a ∧ (a * m + b) % m = b := by
    intro a b hb
    constructor
    · rw [mul_comm, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hb, add_zero]
    · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have heq_set : (dda_kGrid m k).neighborFinset i = Hset ∪ Vset := by
    ext j
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union]
    constructor
    · rintro (⟨hr, hc, hd⟩ | ⟨hc, hr, hd⟩)
      · left; refine Finset.mem_image.mpr ⟨⟨j.val % m, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => hc (by have := congr_arg Fin.val h; dsimp [c0] at this; exact this), by
            show Int.natAbs ((c0.val : ℤ) - (j.val % m : ℤ)) ≤ k; exact hd⟩
        · apply Fin.ext; dsimp [r0]; rw [hr, Nat.div_add_mod' j.val m]
      · right; refine Finset.mem_image.mpr ⟨⟨j.val / m, Nat.div_lt_of_lt_mul j.isLt⟩, ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => hr (by have := congr_arg Fin.val h; dsimp [r0] at this; exact this), by
            show Int.natAbs ((r0.val : ℤ) - (j.val / m : ℤ)) ≤ k; exact hd⟩
        · apply Fin.ext; dsimp [c0]; rw [hc, Nat.div_add_mod' j.val m]
    · rintro (hH | hV)
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hH
        rw [SimpleGraph.mem_neighborFinset] at hc
        have ⟨hd1, hm1⟩ := hdiv_mod r0.val c.val c.isLt
        left; refine ⟨by dsimp [r0]; rw [hd1], by dsimp [c0]; rw [hm1]; exact fun h => hc.1 (Fin.ext h), ?_⟩
        change Int.natAbs (((c0.val : ℕ) : ℤ) - (((r0.val * m + c.val) % m : ℕ) : ℤ)) ≤ k
        rw [hm1]; exact hc.2
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hV
        rw [SimpleGraph.mem_neighborFinset] at hr
        have ⟨hd1, hm1⟩ := hdiv_mod r.val c0.val c0.isLt
        right; refine ⟨by dsimp [c0]; rw [hm1], by dsimp [r0]; rw [hd1]; exact fun h => hr.1 (Fin.ext h), ?_⟩
        change Int.natAbs (((r0.val : ℕ) : ℤ) - (((r.val * m + c0.val) / m : ℕ) : ℤ)) ≤ k
        rw [hd1]; exact hr.2
  have hdisj : Disjoint Hset Vset := by
    rw [Finset.disjoint_left]; intro j hH hV
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hV
    rw [SimpleGraph.mem_neighborFinset] at hc
    have ⟨_, hm1⟩ := hdiv_mod r0.val c.val c.isLt
    have ⟨_, hm2⟩ := hdiv_mod r.val c0.val c0.isLt
    have hmod := congr_arg (fun t : Fin (m * m) => t.val % m) heq
    dsimp only at hmod
    rw [hm1, hm2] at hmod
    exact hc.1 (Fin.ext hmod)
  have hHcard : Hset.card = (dda_kPath m k).degree c0 :=
    Finset.card_image_of_injective _ fun c1 c2 h => by
      have hm1 := (hdiv_mod r0.val c1.val c1.isLt).2
      have hm2 := (hdiv_mod r0.val c2.val c2.isLt).2
      have := congr_arg (fun t : Fin (m * m) => t.val % m) h
      rw [hm1, hm2] at this; exact Fin.ext this
  have hVcard : Vset.card = (dda_kPath m k).degree r0 :=
    Finset.card_image_of_injective _ fun r1 r2 h => by
      have hd1 := (hdiv_mod r1.val c0.val c0.isLt).1
      have hd2 := (hdiv_mod r2.val c0.val c0.isLt).1
      have := congr_arg (fun t : Fin (m * m) => t.val / m) h
      rw [hd1, hd2] at this; exact Fin.ext this
  rw [SimpleGraph.degree, heq_set, Finset.card_union_of_disjoint hdisj, hHcard, hVcard, add_comm]

lemma dda_kGrid_deg_bounds {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k < m)
    (i : Fin (m * m)) :
    2 * k ≤ (dda_kGrid m k).degree i ∧ (dda_kGrid m k).degree i ≤ 4 * k := by
  rw [dda_kGrid_deg_eq hm i]
  have hr := dda_kPath_deg_bounds hm hk hkm ⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩
  have hc := dda_kPath_deg_bounds hm hk hkm ⟨i.val % m, Nat.mod_lt _ (by omega)⟩
  omega

lemma dda_kTorus_deg_bounds {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k < m)
    (i : Fin (m * m)) :
    2 * k ≤ (dda_kTorus m k).degree i ∧ (dda_kTorus m k).degree i ≤ 4 * k := by
  have hsub : dda_kGrid m k ≤ dda_kTorus m k := fun a b h => by
    rcases h with ⟨hr, hc, hd⟩ | ⟨hc, hr, hd⟩
    · left; exact ⟨hr, hc, le_trans (min_le_left _ _) hd⟩
    · right; exact ⟨hc, hr, le_trans (min_le_left _ _) hd⟩
  constructor
  · exact le_trans (dda_kGrid_deg_bounds hm hk hkm i).1
      (SimpleGraph.degree_le_of_le (G := dda_kGrid m k) (H := dda_kTorus m k) hsub)
  · let r0 : Fin m := ⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩
    let c0 : Fin m := ⟨i.val % m, Nat.mod_lt _ (by omega)⟩
    let Hset : Finset (Fin (m * m)) := ((dda_kCycle m k).neighborFinset c0).image
      (fun c => ⟨r0.val * m + c.val, by nlinarith [r0.isLt, c.isLt]⟩)
    let Vset : Finset (Fin (m * m)) := ((dda_kCycle m k).neighborFinset r0).image
      (fun r => ⟨r.val * m + c0.val, by nlinarith [r.isLt, c0.isLt]⟩)
    have hsub_f : (dda_kTorus m k).neighborFinset i ⊆ Hset ∪ Vset := by
      intro j hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      rw [Finset.mem_union]
      rcases hj with ⟨hr, hc, hd⟩ | ⟨hc, hr, hd⟩
      · left; refine Finset.mem_image.mpr ⟨⟨j.val % m, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => hc (by have := congr_arg Fin.val h; dsimp [c0] at this; exact this), hd⟩
        · apply Fin.ext; dsimp [r0]; rw [hr, Nat.div_add_mod' j.val m]
      · right; refine Finset.mem_image.mpr ⟨⟨j.val / m, Nat.div_lt_of_lt_mul j.isLt⟩, ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => hr (by have := congr_arg Fin.val h; dsimp [r0] at this; exact this), hd⟩
        · apply Fin.ext; dsimp [c0]; rw [hc, Nat.div_add_mod' j.val m]
    have h1 := (dda_kCycle_deg_bounds hm hk hkm c0).2
    have h2 := (dda_kCycle_deg_bounds hm hk hkm r0).2
    calc (dda_kTorus m k).degree i ≤ (Hset ∪ Vset).card := Finset.card_le_card hsub_f
      _ ≤ Hset.card + Vset.card := Finset.card_union_le _ _
      _ ≤ (dda_kCycle m k).degree c0 + (dda_kCycle m k).degree r0 :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 4 * k := by omega

lemma dda_kGrid_conn {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) : (dda_kGrid m k).Connected := by
  haveI : Nonempty (Fin (m * m)) := ⟨⟨0, by nlinarith⟩⟩
  have hdiv_mod : ∀ a b : ℕ, b < m → (a * m + b) / m = a ∧ (a * m + b) % m = b := fun a b hb =>
    ⟨by rw [mul_comm, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hb, add_zero],
     by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
  have hrow_step : ∀ (r c1 c2 : ℕ) (hr : r < m) (hc1 : c1 < m) (hc2 : c2 < m),
      (dda_kPath m k).Reachable ⟨c1, hc1⟩ ⟨c2, hc2⟩ →
      (dda_kGrid m k).Reachable ⟨r * m + c1, by nlinarith⟩ ⟨r * m + c2, by nlinarith⟩ := by
    intro r c1 c2 hr hc1 hc2 hreach
    have haux : ∀ {a b : Fin m}, (dda_kPath m k).Walk a b →
        (dda_kGrid m k).Reachable ⟨r * m + a.val, by nlinarith [a.isLt]⟩
          ⟨r * m + b.val, by nlinarith [b.isLt]⟩ := by
      intro a b w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v _ hadj _ ih =>
        have hadjG : (dda_kGrid m k).Adj ⟨r * m + u.val, by nlinarith [u.isLt]⟩
            ⟨r * m + v.val, by nlinarith [v.isLt]⟩ := by
          left
          have ⟨hd1, hm1⟩ := hdiv_mod r u.val u.isLt
          have ⟨hd2, hm2⟩ := hdiv_mod r v.val v.isLt
          refine ⟨by dsimp; rw [hd1, hd2], by dsimp; rw [hm1, hm2]; exact fun h => hadj.1 (Fin.ext h), ?_⟩
          change Int.natAbs ((((r * m + u.val) % m : ℕ) : ℤ) - (((r * m + v.val) % m : ℕ) : ℤ)) ≤ k
          rw [hm1, hm2]; exact hadj.2
        exact hadjG.reachable.trans ih
    exact haux hreach.some
  have hcol_step : ∀ (c r1 r2 : ℕ) (hc : c < m) (hr1 : r1 < m) (hr2 : r2 < m),
      (dda_kPath m k).Reachable ⟨r1, hr1⟩ ⟨r2, hr2⟩ →
      (dda_kGrid m k).Reachable ⟨r1 * m + c, by nlinarith⟩ ⟨r2 * m + c, by nlinarith⟩ := by
    intro c r1 r2 hc hr1 hr2 hreach
    have haux : ∀ {a b : Fin m}, (dda_kPath m k).Walk a b →
        (dda_kGrid m k).Reachable ⟨a.val * m + c, by nlinarith [a.isLt]⟩
          ⟨b.val * m + c, by nlinarith [b.isLt]⟩ := by
      intro a b w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v _ hadj _ ih =>
        have hadjG : (dda_kGrid m k).Adj ⟨u.val * m + c, by nlinarith [u.isLt]⟩
            ⟨v.val * m + c, by nlinarith [v.isLt]⟩ := by
          right
          have ⟨hd1, hm1⟩ := hdiv_mod u.val c hc
          have ⟨hd2, hm2⟩ := hdiv_mod v.val c hc
          refine ⟨by dsimp; rw [hm1, hm2], by dsimp; rw [hd1, hd2]; exact fun h => hadj.1 (Fin.ext h), ?_⟩
          change Int.natAbs ((((u.val * m + c) / m : ℕ) : ℤ) - (((v.val * m + c) / m : ℕ) : ℤ)) ≤ k
          rw [hd1, hd2]; exact hadj.2
        exact hadjG.reachable.trans ih
    exact haux hreach.some
  refine ⟨fun a b => ?_⟩
  let r1 := a.val / m; let c1 := a.val % m
  let r2 := b.val / m; let c2 := b.val % m
  have hr1 : r1 < m := Nat.div_lt_of_lt_mul a.isLt
  have hc1 : c1 < m := Nat.mod_lt _ (by omega)
  have hr2 : r2 < m := Nat.div_lt_of_lt_mul b.isLt
  have hc2 : c2 < m := Nat.mod_lt _ (by omega)
  have ha : a = ⟨r1 * m + c1, by nlinarith⟩ := Fin.ext (Nat.div_add_mod' a.val m).symm
  have hb : b = ⟨r2 * m + c2, by nlinarith⟩ := Fin.ext (Nat.div_add_mod' b.val m).symm
  rw [ha, hb]
  have hp := dda_kPath_conn (by omega : 1 ≤ m) hk
  exact (hrow_step r1 c1 c2 hr1 hc1 hc2 (hp.preconnected ⟨c1, hc1⟩ ⟨c2, hc2⟩)).trans
    (hcol_step c2 r1 r2 hc2 hr1 hr2 (hp.preconnected ⟨r1, hr1⟩ ⟨r2, hr2⟩))

lemma dda_kTorus_conn {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) : (dda_kTorus m k).Connected := by
  have hsub : dda_kGrid m k ≤ dda_kTorus m k := fun a b h => by
    rcases h with ⟨hr, hc, hd⟩ | ⟨hc, hr, hd⟩
    · left; exact ⟨hr, hc, le_trans (min_le_left _ _) hd⟩
    · right; exact ⟨hc, hr, le_trans (min_le_left _ _) hd⟩
  exact (dda_kGrid_conn hm hk).mono hsub

/-- Tensor-product Poincare inequality for k-connected m x m grid (constant 1/20160). -/
lemma dda_kGrid_poincare {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k ^ 2 ≤ m)
    (x : Fin (m * m) → ℝ) (hzero : ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * x i = 0) :
    (1 / 20160 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 *
      ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin (m * m), ∑ j : Fin (m * m),
        (if (dda_kGrid m k).Adj i j then (x i - x j) ^ 2 else 0) := by
  have hk_lt : k < m := by nlinarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let idx : Fin m → Fin m → Fin (m * m) := fun r c => ⟨r.val * m + c.val, by nlinarith [r.isLt, c.isLt]⟩
  have hdiv_mod : ∀ a b : ℕ, b < m → (a * m + b) / m = a ∧ (a * m + b) % m = b := fun a b hb =>
    ⟨by rw [mul_comm, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hb, add_zero],
     by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
  have hgrid_sum : ∀ g : Fin (m * m) → ℝ,
      ∑ i : Fin (m * m), g i = ∑ r : Fin m, ∑ c : Fin m, g (idx r c) := by
    intro g
    rw [← Fintype.sum_prod_type']
    let e : Fin m × Fin m ≃ Fin (m * m) :=
      { toFun := fun p => idx p.1 p.2
        invFun := fun i => (⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩, ⟨i.val % m, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun p => Prod.ext (Fin.ext (hdiv_mod p.1.val p.2.val p.2.isLt).1)
                                      (Fin.ext (hdiv_mod p.1.val p.2.val p.2.isLt).2)
        right_inv := fun i => Fin.ext (Nat.div_add_mod' i.val m) }
    exact (Equiv.sum_comp e g).symm
  let d1 : Fin m → ℝ := fun r => ((dda_kPath m k).degree r : ℝ)
  have hd1_ge : ∀ r : Fin m, (k : ℝ) ≤ d1 r := fun r => by
    dsimp [d1]; exact_mod_cast (dda_kPath_deg_bounds hm hk hk_lt r).1
  have hd1_le : ∀ r : Fin m, d1 r ≤ 2 * (k : ℝ) := fun r => by
    dsimp [d1]; exact_mod_cast (dda_kPath_deg_bounds hm hk hk_lt r).2
  have hd1_pos : ∀ r : Fin m, 0 < d1 r := fun r => lt_of_lt_of_le hk_pos (hd1_ge r)
  have hdeg_rc : ∀ r c : Fin m, ((dda_kGrid m k).degree (idx r c) : ℝ) = d1 r + d1 c := by
    intro r c
    have hd := dda_kGrid_deg_eq (k := k) hm (idx r c)
    have h1 := (hdiv_mod r.val c.val c.isLt).1
    have h2 := (hdiv_mod r.val c.val c.isLt).2
    have hr_eq : (⟨(idx r c).val / m, Nat.div_lt_of_lt_mul (idx r c).isLt⟩ : Fin m) = r := Fin.ext h1
    have hc_eq : (⟨(idx r c).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = c := Fin.ext h2
    rw [hr_eq, hc_eq] at hd
    dsimp [d1]; exact_mod_cast hd
  let W1 : ℝ := ∑ r : Fin m, d1 r
  have hW1_pos : 0 < W1 :=
    lt_of_lt_of_le (hd1_pos ⟨0, by omega⟩)
      (Finset.single_le_sum (f := d1) (fun r _ => (hd1_pos r).le) (Finset.mem_univ (⟨0, by omega⟩ : Fin m)))
  -- Shift x by mu_w so product weight d1(r) * d1(c) has zero mean
  let mu_w : ℝ := (∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * x (idx r c)) / W1 ^ 2
  let y : Fin m → Fin m → ℝ := fun r c => x (idx r c) - mu_w
  have hshift : ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i) ^ 2 ≤
      ∑ r : Fin m, ∑ c : Fin m, (d1 r + d1 c) * (y r c) ^ 2 := by
    have h1 : ∑ r : Fin m, ∑ c : Fin m, (d1 r + d1 c) * (y r c) ^ 2 =
        ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i - mu_w) ^ 2 := by
      rw [hgrid_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hdeg_rc r c]
    rw [h1]
    have hexp : ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i - mu_w) ^ 2 =
        ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i) ^ 2 -
        2 * mu_w * ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * x i +
        mu_w ^ 2 * ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) := by
      have hterm : ∀ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i - mu_w) ^ 2 =
          ((dda_kGrid m k).degree i : ℝ) * (x i) ^ 2 -
          2 * mu_w * (((dda_kGrid m k).degree i : ℝ) * x i) +
          mu_w ^ 2 * ((dda_kGrid m k).degree i : ℝ) := fun _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hzero]
    have hnn : 0 ≤ mu_w ^ 2 * ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    linarith
  have hwt_cmp : ∑ r : Fin m, ∑ c : Fin m, (d1 r + d1 c) * (y r c) ^ 2 ≤
      (4 / (k : ℝ)) * ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * (y r c) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have hc : d1 r + d1 c ≤ (4 / (k : ℝ)) * (d1 r * d1 c) := by
      have h1 := hd1_le r; have h2 := hd1_le c
      have h3 := hd1_ge r; have h4 := hd1_ge c
      rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
      have hprod : (k : ℝ) * (k : ℝ) ≤ d1 r * d1 c := mul_le_mul h3 h4 hk_pos.le (hd1_pos r).le
      nlinarith
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hy_zero : ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * y r c = 0 := by
    have hA : ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * mu_w = W1 ^ 2 * mu_w := by
      calc _ = ∑ r : Fin m, d1 r * (∑ c : Fin m, d1 c) * mu_w := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = (∑ r : Fin m, d1 r) * W1 * mu_w := by rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ = W1 ^ 2 * mu_w := by ring
    have hB : W1 ^ 2 * mu_w = ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * x (idx r c) := by
      dsimp [mu_w]; field_simp [hW1_pos.ne']
    have hsub : ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * y r c =
        (∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * x (idx r c)) -
        ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * mu_w := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by dsimp [y]; ring
    linarith
  -- Row averages ybar(r) = (sum_c d1(c) * y(r,c)) / W1
  let ybar : Fin m → ℝ := fun r => (∑ c : Fin m, d1 c * y r c) / W1
  have hybar_zero : ∑ r : Fin m, d1 r * ybar r = 0 := by
    have heq : ∑ r : Fin m, d1 r * ybar r =
        (∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * y r c) / W1 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [ybar]; rw [mul_div_assoc', Finset.mul_sum]
      exact congr_arg (· / W1) (Finset.sum_congr rfl fun c _ => by ring)
    rw [heq, hy_zero, zero_div]
  have hpyth : ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * (y r c) ^ 2 =
      (∑ r : Fin m, d1 r * ∑ c : Fin m, d1 c * (y r c - ybar r) ^ 2) +
      W1 * ∑ r : Fin m, d1 r * (ybar r) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hexp : ∑ c : Fin m, d1 c * (y r c - ybar r) ^ 2 =
        (∑ c : Fin m, d1 c * (y r c) ^ 2) - 2 * ybar r * (∑ c : Fin m, d1 c * y r c) +
        W1 * (ybar r) ^ 2 := by
      simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
      have h1 : ∑ c : Fin m, d1 c * (ybar r) ^ 2 = W1 * (ybar r) ^ 2 := (Finset.sum_mul _ _ _).symm
      rw [h1]; congr 1; congr 1
      exact Finset.sum_congr rfl fun c _ => by ring
    have hs : ∑ c : Fin m, d1 c * y r c = W1 * ybar r := by
      dsimp [ybar]; field_simp [hW1_pos.ne']
    have hL : ∑ c : Fin m, d1 r * d1 c * (y r c) ^ 2 =
        d1 r * ∑ c : Fin m, d1 c * (y r c) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hL, hexp, hs]; ring
  let Erow : ℝ := (1 / 2 : ℝ) * ∑ r : Fin m, ∑ c1 : Fin m, ∑ c2 : Fin m,
    (if (dda_kPath m k).Adj c1 c2 then (y r c1 - y r c2) ^ 2 else 0)
  let Ecol : ℝ := (1 / 2 : ℝ) * ∑ c : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m,
    (if (dda_kPath m k).Adj r1 r2 then (y r1 c - y r2 c) ^ 2 else 0)
  have hrow_bd : ∑ r : Fin m, d1 r * ∑ c : Fin m, d1 c * (y r c - ybar r) ^ 2 ≤
      2 * (k : ℝ) * (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * Erow := by
    have hper : ∀ r : Fin m, ∑ c : Fin m, d1 c * (y r c - ybar r) ^ 2 ≤
        (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) *
          ((1 / 2 : ℝ) * ∑ c1 : Fin m, ∑ c2 : Fin m,
            (if (dda_kPath m k).Adj c1 c2 then (y r c1 - y r c2) ^ 2 else 0)) := by
      intro r
      have hzr : ∑ c : Fin m, d1 c * (y r c - ybar r) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        dsimp [ybar]; field_simp [hW1_pos.ne']; ring
      have hp := dda_kPath_poincare hm hk hkm (fun c => y r c - ybar r) hzr
      have heq_e : ∑ c1 : Fin m, ∑ c2 : Fin m,
          (if (dda_kPath m k).Adj c1 c2 then ((y r c1 - ybar r) - (y r c2 - ybar r)) ^ 2 else 0) =
          ∑ c1 : Fin m, ∑ c2 : Fin m,
          (if (dda_kPath m k).Adj c1 c2 then (y r c1 - y r c2) ^ 2 else 0) :=
        Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => by split_ifs <;> ring
      rw [heq_e] at hp
      have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2 by positivity)
      have hc : (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * ((1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2) = 1 := by
        field_simp [hm_pos.ne', hk_pos.ne']
      rw [← mul_assoc, hc, one_mul] at hmul
      exact hmul
    calc ∑ r : Fin m, d1 r * ∑ c : Fin m, d1 c * (y r c - ybar r) ^ 2
        ≤ ∑ r : Fin m, (2 * (k : ℝ)) * ((2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) *
            ((1 / 2 : ℝ) * ∑ c1 : Fin m, ∑ c2 : Fin m,
              (if (dda_kPath m k).Adj c1 c2 then (y r c1 - y r c2) ^ 2 else 0))) :=
          Finset.sum_le_sum fun r _ => mul_le_mul (hd1_le r) (hper r)
            (Finset.sum_nonneg fun c _ => mul_nonneg (hd1_pos c).le (sq_nonneg _)) (by positivity)
      _ = 2 * (k : ℝ) * (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * Erow := by
          dsimp [Erow]; simp_rw [← Finset.mul_sum]; ring
  have hcol_bd : W1 * ∑ r : Fin m, d1 r * (ybar r) ^ 2 ≤
      2 * (k : ℝ) * (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * Ecol := by
    have hp := dda_kPath_poincare hm hk hkm ybar hybar_zero
    have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2 by positivity)
    have hc : (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * ((1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2) = 1 := by
      field_simp [hm_pos.ne', hk_pos.ne']
    rw [← mul_assoc, hc, one_mul] at hmul
    have hcs_pair : ∀ r1 r2 : Fin m,
        W1 * (ybar r1 - ybar r2) ^ 2 ≤ 2 * (k : ℝ) * ∑ c : Fin m, (y r1 c - y r2 c) ^ 2 := by
      intro r1 r2
      have hd_eq : ybar r1 - ybar r2 = (∑ c : Fin m, d1 c * (y r1 c - y r2 c)) / W1 := by
        dsimp [ybar]; rw [← sub_div, ← Finset.sum_sub_distrib]
        exact congr_arg (· / W1) (Finset.sum_congr rfl fun c _ => by ring)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun c : Fin m => Real.sqrt (d1 c))
        (fun c : Fin m => Real.sqrt (d1 c) * (y r1 c - y r2 c))
      have hL : ∑ c : Fin m, Real.sqrt (d1 c) * (Real.sqrt (d1 c) * (y r1 c - y r2 c)) =
          ∑ c : Fin m, d1 c * (y r1 c - y r2 c) :=
        Finset.sum_congr rfl fun c _ => by rw [← mul_assoc, Real.mul_self_sqrt (hd1_pos c).le]
      have hW : ∑ c : Fin m, Real.sqrt (d1 c) ^ 2 = W1 :=
        Finset.sum_congr rfl fun c _ => Real.sq_sqrt (hd1_pos c).le
      have hR : ∑ c : Fin m, (Real.sqrt (d1 c) * (y r1 c - y r2 c)) ^ 2 ≤
          2 * (k : ℝ) * ∑ c : Fin m, (y r1 c - y r2 c) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun c _ => by
          rw [mul_pow, Real.sq_sqrt (hd1_pos c).le]
          exact mul_le_mul_of_nonneg_right (hd1_le c) (sq_nonneg _)
      rw [hL, hW] at hcs
      rw [hd_eq, div_pow]
      calc W1 * ((∑ c : Fin m, d1 c * (y r1 c - y r2 c)) ^ 2 / W1 ^ 2)
          = (∑ c : Fin m, d1 c * (y r1 c - y r2 c)) ^ 2 / W1 := by field_simp [hW1_pos.ne']
        _ ≤ (W1 * ∑ c : Fin m, (Real.sqrt (d1 c) * (y r1 c - y r2 c)) ^ 2) / W1 :=
            div_le_div_of_nonneg_right hcs hW1_pos.le
        _ = ∑ c : Fin m, (Real.sqrt (d1 c) * (y r1 c - y r2 c)) ^ 2 := mul_div_cancel_left₀ _ hW1_pos.ne'
        _ ≤ 2 * (k : ℝ) * ∑ c : Fin m, (y r1 c - y r2 c) ^ 2 := hR
    have hE_rel : W1 * ((1 / 2 : ℝ) * ∑ r1 : Fin m, ∑ r2 : Fin m,
        (if (dda_kPath m k).Adj r1 r2 then (ybar r1 - ybar r2) ^ 2 else 0)) ≤
        2 * (k : ℝ) * Ecol := by
      have hs : ∑ r1 : Fin m, ∑ r2 : Fin m,
          (if (dda_kPath m k).Adj r1 r2 then W1 * (ybar r1 - ybar r2) ^ 2 else 0) ≤
          ∑ r1 : Fin m, ∑ r2 : Fin m,
          (if (dda_kPath m k).Adj r1 r2 then 2 * (k : ℝ) * ∑ c : Fin m, (y r1 c - y r2 c) ^ 2 else 0) :=
        Finset.sum_le_sum fun r1 _ => Finset.sum_le_sum fun r2 _ => by
          split_ifs
          · exact hcs_pair r1 r2
          · exact le_rfl
      have hLHS : ∑ r1 : Fin m, ∑ r2 : Fin m,
          (if (dda_kPath m k).Adj r1 r2 then W1 * (ybar r1 - ybar r2) ^ 2 else 0) =
          W1 * ∑ r1 : Fin m, ∑ r2 : Fin m,
          (if (dda_kPath m k).Adj r1 r2 then (ybar r1 - ybar r2) ^ 2 else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r1 _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r2 _ => by split_ifs <;> ring
      have hRHS : ∑ r1 : Fin m, ∑ r2 : Fin m,
          (if (dda_kPath m k).Adj r1 r2 then 2 * (k : ℝ) * ∑ c : Fin m, (y r1 c - y r2 c) ^ 2 else 0) =
          2 * (k : ℝ) * ∑ c : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m,
          (if (dda_kPath m k).Adj r1 r2 then (y r1 c - y r2 c) ^ 2 else 0) := by
        calc _ = ∑ r1 : Fin m, ∑ r2 : Fin m, ∑ c : Fin m,
              (2 * (k : ℝ) * if (dda_kPath m k).Adj r1 r2 then (y r1 c - y r2 c) ^ 2 else 0) :=
              Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => by
                split_ifs
                · rw [Finset.mul_sum]
                · simp
          _ = 2 * (k : ℝ) * ∑ r1 : Fin m, ∑ r2 : Fin m, ∑ c : Fin m,
              (if (dda_kPath m k).Adj r1 r2 then (y r1 c - y r2 c) ^ 2 else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r1 _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r2 _ => ?_
              rw [Finset.mul_sum]
          _ = 2 * (k : ℝ) * ∑ c : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m,
              (if (dda_kPath m k).Adj r1 r2 then (y r1 c - y r2 c) ^ 2 else 0) := by
              congr 1
              calc _ = ∑ r1 : Fin m, ∑ c : Fin m, ∑ r2 : Fin m, _ :=
                    Finset.sum_congr rfl fun r1 _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
      rw [hLHS, hRHS] at hs
      dsimp [Ecol]; linarith
    calc W1 * ∑ r : Fin m, d1 r * (ybar r) ^ 2
        ≤ W1 * ((2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) *
            ((1 / 2 : ℝ) * ∑ r1 : Fin m, ∑ r2 : Fin m,
              (if (dda_kPath m k).Adj r1 r2 then (ybar r1 - ybar r2) ^ 2 else 0))) :=
          mul_le_mul_of_nonneg_left hmul hW1_pos.le
      _ = (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * (W1 * ((1 / 2 : ℝ) * ∑ r1 : Fin m, ∑ r2 : Fin m,
            (if (dda_kPath m k).Adj r1 r2 then (ybar r1 - ybar r2) ^ 2 else 0))) := by ring
      _ ≤ (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * (2 * (k : ℝ) * Ecol) :=
          mul_le_mul_of_nonneg_left hE_rel (by positivity)
      _ = 2 * (k : ℝ) * (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * Ecol := by ring
  have hE_eq : Erow + Ecol = (1 / 2 : ℝ) * ∑ i : Fin (m * m), ∑ j : Fin (m * m),
      (if (dda_kGrid m k).Adj i j then (x i - x j) ^ 2 else 0) := by
    have hsplit_e : ∑ i : Fin (m * m), ∑ j : Fin (m * m),
        (if (dda_kGrid m k).Adj i j then (x i - x j) ^ 2 else 0) =
        (∑ r : Fin m, ∑ c1 : Fin m, ∑ c2 : Fin m,
          (if (dda_kPath m k).Adj c1 c2 then (y r c1 - y r c2) ^ 2 else 0)) +
        (∑ c : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m,
          (if (dda_kPath m k).Adj r1 r2 then (y r1 c - y r2 c) ^ 2 else 0)) := by
      rw [hgrid_sum]; simp_rw [hgrid_sum]
      have hterm : ∀ r1 c1 r2 c2 : Fin m,
          (if (dda_kGrid m k).Adj (idx r1 c1) (idx r2 c2) then (x (idx r1 c1) - x (idx r2 c2)) ^ 2 else 0) =
          (if r1 = r2 ∧ (dda_kPath m k).Adj c1 c2 then (y r1 c1 - y r2 c2) ^ 2 else 0) +
          (if c1 = c2 ∧ (dda_kPath m k).Adj r1 r2 then (y r1 c1 - y r2 c2) ^ 2 else 0) := by
        intro r1 c1 r2 c2
        have ⟨hd1, hm1⟩ := hdiv_mod r1.val c1.val c1.isLt
        have ⟨hd2, hm2⟩ := hdiv_mod r2.val c2.val c2.isLt
        have hxy : (x (idx r1 c1) - x (idx r2 c2)) ^ 2 = (y r1 c1 - y r2 c2) ^ 2 := by
          dsimp [y]; ring
        have hadj_iff : (dda_kGrid m k).Adj (idx r1 c1) (idx r2 c2) ↔
            (r1 = r2 ∧ (dda_kPath m k).Adj c1 c2) ∨ (c1 = c2 ∧ (dda_kPath m k).Adj r1 r2) := by
          change (r1.val * m + c1.val) / m = (r2.val * m + c2.val) / m ∧
              (r1.val * m + c1.val) % m ≠ (r2.val * m + c2.val) % m ∧
              Int.natAbs ((((r1.val * m + c1.val) % m : ℕ) : ℤ) - (((r2.val * m + c2.val) % m : ℕ) : ℤ)) ≤ k ∨
              (r1.val * m + c1.val) % m = (r2.val * m + c2.val) % m ∧
              (r1.val * m + c1.val) / m ≠ (r2.val * m + c2.val) / m ∧
              Int.natAbs ((((r1.val * m + c1.val) / m : ℕ) : ℤ) - (((r2.val * m + c2.val) / m : ℕ) : ℤ)) ≤ k ↔ _
          rw [hd1, hd2, hm1, hm2]
          simp [dda_kPath, Fin.ext_iff]
        rw [hxy]
        by_cases h1 : r1 = r2 ∧ (dda_kPath m k).Adj c1 c2
        · have h2 : ¬ (c1 = c2 ∧ (dda_kPath m k).Adj r1 r2) := fun h => h.2.1 h1.1
          have hG : (dda_kGrid m k).Adj (idx r1 c1) (idx r2 c2) := hadj_iff.mpr (Or.inl h1)
          rw [if_pos hG, if_pos h1, if_neg h2, add_zero]
        · by_cases h2 : c1 = c2 ∧ (dda_kPath m k).Adj r1 r2
          · have hG : (dda_kGrid m k).Adj (idx r1 c1) (idx r2 c2) := hadj_iff.mpr (Or.inr h2)
            rw [if_pos hG, if_neg h1, if_pos h2, zero_add]
          · have hG : ¬ (dda_kGrid m k).Adj (idx r1 c1) (idx r2 c2) := by
              rw [hadj_iff]; tauto
            simp [hG, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun c1 _ => ?_
        rw [Finset.sum_eq_single r1]
        · simp
        · intro r2 _ hne; simp [Ne.symm hne]
        · simp
      · calc ∑ r1 : Fin m, ∑ c1 : Fin m, ∑ r2 : Fin m, ∑ c2 : Fin m,
              (if c1 = c2 ∧ (dda_kPath m k).Adj r1 r2 then (y r1 c1 - y r2 c2) ^ 2 else 0)
            = ∑ r1 : Fin m, ∑ c1 : Fin m, ∑ r2 : Fin m,
              (if (dda_kPath m k).Adj r1 r2 then (y r1 c1 - y r2 c1) ^ 2 else 0) :=
              Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun c1 _ =>
                Finset.sum_congr rfl fun r2 _ => by
                  rw [Finset.sum_eq_single c1]
                  · simp
                  · intro c2 _ hne; simp [Ne.symm hne]
                  · simp
          _ = ∑ c1 : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m,
              (if (dda_kPath m k).Adj r1 r2 then (y r1 c1 - y r2 c1) ^ 2 else 0) := Finset.sum_comm
    dsimp [Erow, Ecol]; linarith
  have hcomb : ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i) ^ 2 ≤
      20160 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2 * (Erow + Ecol) := by
    have h1 : ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * (y r c) ^ 2 ≤
        2 * (k : ℝ) * (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * (Erow + Ecol) := by
      linarith [hpyth, hrow_bd, hcol_bd]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / (k : ℝ) by positivity)
    have h3 : (4 / (k : ℝ)) * (2 * (k : ℝ) * (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * (Erow + Ecol)) =
        20160 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2 * (Erow + Ecol) := by field_simp [hk_pos.ne']; ring
    linarith [hshift, hwt_cmp, h2, h3]
  have hmul := mul_le_mul_of_nonneg_left hcomb
    (show 0 ≤ (1 / 20160 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 by positivity)
  have hcancel : (1 / 20160 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 *
      (20160 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2 * (Erow + Ecol)) = Erow + Ecol := by
    field_simp [hm_pos.ne', hk_pos.ne']
  rw [hcancel, hE_eq] at hmul; exact hmul

-- === MODULE: M07a_CycleQuad.lean ===
/-! ### Dirichlet kernel lower bound and spectral lower bound for k-connected cycles -/

lemma dda_dirichlet_kernel_lb (k : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    -(2 * (k : ℝ) + 1) / 2 ≤ 1 + 2 * ∑ j ∈ Finset.Icc 1 k, Real.cos ((j : ℝ) * θ) := by
  by_cases h0 : θ = 0 ∨ θ = 2 * Real.pi
  · rcases h0 with rfl | rfl
    · simp [Finset.sum_const, nsmul_eq_mul]; linarith
    · have hc : ∀ j ∈ Finset.Icc 1 k, Real.cos ((j : ℝ) * (2 * Real.pi)) = 1 := by
        intro j _
        rw [show (j : ℝ) * (2 * Real.pi) = 0 + (j : ℤ) * (2 * Real.pi) by push_cast; ring,
            Real.cos_add_int_mul_two_pi, Real.cos_zero]
      rw [Finset.sum_congr rfl hc]; simp [Finset.sum_const, nsmul_eq_mul]; linarith
  push Not at h0
  have hred : ∀ φ : ℝ, 0 < φ → φ ≤ Real.pi →
      -(2 * (k : ℝ) + 1) / 2 ≤ 1 + 2 * ∑ j ∈ Finset.Icc 1 k, Real.cos ((j : ℝ) * φ) := by
    intro φ hφ0 hφpi
    have htel : ∀ m : ℕ, Real.sin (φ / 2) * (1 + 2 * ∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * φ)) =
        Real.sin (((m : ℝ) + 1 / 2) * φ) := by
      intro m
      induction m with
      | zero => simp [div_eq_inv_mul]
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        have htrig : 2 * Real.sin (φ / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * φ) =
            Real.sin ((((m + 1 : ℕ) : ℝ) + 1 / 2) * φ) - Real.sin (((m : ℝ) + 1 / 2) * φ) := by
          have ha : (((m + 1 : ℕ) : ℝ) + 1 / 2) * φ = ((m + 1 : ℕ) : ℝ) * φ + φ / 2 := by ring
          have hb : ((m : ℝ) + 1 / 2) * φ = ((m + 1 : ℕ) : ℝ) * φ - φ / 2 := by push_cast; ring
          rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
        linarith
    have hsin_pos : 0 < Real.sin (φ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    suffices h : -(2 * (k : ℝ) + 1) / 2 * Real.sin (φ / 2) ≤ Real.sin (((k : ℝ) + 1 / 2) * φ) by
      rw [← htel k] at h; nlinarith
    by_cases hle : ((k : ℝ) + 1 / 2) * φ ≤ Real.pi
    · have hnn : 0 ≤ Real.sin (((k : ℝ) + 1 / 2) * φ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle
      have : 0 ≤ (2 * (k : ℝ) + 1) / 2 * Real.sin (φ / 2) := by positivity
      linarith
    · push Not at hle
      have hjord : (2 / Real.pi) * (φ / 2) ≤ Real.sin (φ / 2) :=
        Real.mul_le_sin (by linarith) (by linarith)
      have hlb : 2 / (2 * (k : ℝ) + 1) ≤ Real.sin (φ / 2) := by
        have h1 : 2 / (2 * (k : ℝ) + 1) ≤ φ / Real.pi := by
          rw [div_le_div_iff₀ (by positivity) Real.pi_pos]; linarith
        have h2 : φ / Real.pi = (2 / Real.pi) * (φ / 2) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlb (show (0 : ℝ) ≤ (2 * (k : ℝ) + 1) / 2 by positivity)
      have hcancel : (2 * (k : ℝ) + 1) / 2 * (2 / (2 * (k : ℝ) + 1)) = 1 := by
        field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by positivity]
      linarith [Real.neg_one_le_sin (((k : ℝ) + 1 / 2) * φ)]
  by_cases hle : θ ≤ Real.pi
  · exact hred θ (lt_of_le_of_ne hθ0 h0.1.symm) hle
  · push Not at hle
    have hsum_eq : ∑ j ∈ Finset.Icc 1 k, Real.cos ((j : ℝ) * θ) =
        ∑ j ∈ Finset.Icc 1 k, Real.cos ((j : ℝ) * (2 * Real.pi - θ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (j : ℝ) * (2 * Real.pi - θ) = -((j : ℝ) * θ) + (j : ℤ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    rw [hsum_eq]
    exact hred (2 * Real.pi - θ) (by linarith [lt_of_le_of_ne hθ2 h0.2]) (by linarith)

lemma dda_sum_cos_root {n : ℕ} (hn : 1 ≤ n) (a : ℤ) :
    ∑ m : Fin n, Real.cos (2 * Real.pi * (a : ℝ) * (m.val : ℝ) / (n : ℝ)) =
      if (n : ℤ) ∣ a then (n : ℝ) else 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  by_cases hdvd : (n : ℤ) ∣ a
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdvd
    have hc : ∀ m : Fin n, Real.cos (2 * Real.pi * (((n : ℤ) * q : ℤ) : ℝ) * (m.val : ℝ) / (n : ℝ)) = 1 := by
      intro m
      rw [show 2 * Real.pi * (((n : ℤ) * q : ℤ) : ℝ) * (m.val : ℝ) / (n : ℝ) =
          0 + (q * m.val : ℤ) * (2 * Real.pi) by push_cast; field_simp [hn_ne]; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_zero]
    trans (∑ _m : Fin n, (1 : ℝ))
    · exact Finset.sum_congr rfl fun m _ => by simpa [Int.cast_mul, Int.cast_natCast] using hc m
    · simp
  · simp only [hdvd, ↓reduceIte]
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ))
    have hw_ne : w ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hne : ((2 * Real.pi * Complex.I : ℂ)) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have haq : (a : ℂ) = (q : ℂ) * (n : ℂ) := by
        have h' : (a : ℂ) / (n : ℂ) * (2 * Real.pi * Complex.I) =
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
          convert hq using 1; ring
        have hd : (a : ℂ) / (n : ℂ) = (q : ℂ) := mul_right_cancel₀ hne h'
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_ne
        field_simp [hnC] at hd; linear_combination hd
      have haq_z : a = (n : ℤ) * q := by
        have : (a : ℂ) = ((n : ℤ) * q : ℤ) := by push_cast; linear_combination haq
        exact_mod_cast this
      exact hdvd ⟨q, haq_z⟩
    have hwn : w ^ n = 1 := by
      rw [show w ^ n = Complex.exp (n * (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ))) from
        (Complex.exp_nat_mul _ n).symm]
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_ne
      rw [show (n : ℂ) * (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) =
          (a : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hnC]]
      exact Complex.exp_int_mul_two_pi_mul_I a
    have hgeom : ∑ m : Fin n, w ^ m.val = 0 := by
      have hs : ∑ m ∈ Finset.range n, w ^ m = 0 := by
        rw [geom_sum_eq hw_ne, hwn, sub_self, zero_div]
      rw [← hs, Fin.sum_univ_eq_sum_range (fun m => w ^ m) n]
    have hre : (∑ m : Fin n, w ^ m.val).re =
        ∑ m : Fin n, Real.cos (2 * Real.pi * (a : ℝ) * (m.val : ℝ) / (n : ℝ)) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show w ^ m.val = Complex.exp ((m.val : ℂ) * (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)))
        from (Complex.exp_nat_mul _ m.val).symm]
      have heq : (m.val : ℂ) * (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) =
          ((2 * Real.pi * (a : ℝ) * (m.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [← hre, hgeom, Complex.zero_re]

lemma dda_modStoch_quad_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Fin n → ℝ) :
    ∑ i : Fin n, w i * ((dda_modStoch G).mulVec w) i =
      (1 / (dda_dmax G + 1)) *
        (∑ i : Fin n, (dda_dmax G + 1 - (G.degree i : ℝ)) * (w i) ^ 2 +
         ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then w i * w j else 0)) := by
  have hd_pos : 0 < dda_dmax G + 1 := by unfold dda_dmax; positivity
  have hrow : ∀ i : Fin n, w i * ((dda_modStoch G).mulVec w) i =
      ((dda_dmax G + 1 - (G.degree i : ℝ)) * (w i) ^ 2 +
       ∑ j : Fin n, (if G.Adj i j then w i * w j else 0)) / (dda_dmax G + 1) := by
    intro i
    simp only [dda_modStoch, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div, mul_sub]
    field_simp [hd_pos.ne']
    have h1 : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * w j = w i := by simp
    have h2 : ∑ j : Fin n, (if i = j then (G.degree i : ℝ) else 0) * w j =
        (G.degree i : ℝ) * w i := by simp
    have h3 : ∑ j : Fin n, (if G.Adj i j then (1 : ℝ) else 0) * w j =
        ∑ j : Fin n, (if G.Adj i j then w j else 0) :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have h4 : ∑ j : Fin n, (if G.Adj i j then w i * w j else 0) =
        w i * ∑ j : Fin n, (if G.Adj i j then w j else 0) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [h1, h2, h3, h4]; ring
  simp_rw [hrow, ← Finset.sum_div, one_div_mul_eq_div, Finset.sum_add_distrib]

lemma dda_kCycle_quad_lb {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n) (v : Fin n → ℝ) :
    -(1 / 2 : ℝ) * ∑ i : Fin n, (v i) ^ 2 ≤
      ∑ i : Fin n, v i * ((dda_modStoch (dda_kCycle n k)).mulVec v) i := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq_nn : 0 ≤ ∑ i : Fin n, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hfull : n ≤ 2 * k + 1
  · have hadj_all : ∀ i j : Fin n, (dda_kCycle n k).Adj i j ↔ i ≠ j := by
      intro i j; constructor
      · exact fun h => h.1
      · intro hne; exact ⟨hne, by omega⟩
    have hdeg_all : ∀ i : Fin n, (dda_kCycle n k).degree i = n - 1 := by
      intro i; rw [SimpleGraph.degree]
      have : (dda_kCycle n k).neighborFinset i = Finset.univ.erase i := by
        ext j; simp [SimpleGraph.mem_neighborFinset, hadj_all, ne_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hdmax_eq : dda_dmax (dda_kCycle n k) = (n : ℝ) - 1 := by
      unfold dda_dmax
      have : (Finset.univ.sup fun i : Fin n => (dda_kCycle n k).degree i) = n - 1 := by
        simp_rw [hdeg_all]
        exact Finset.sup_const ⟨(⟨0, by omega⟩ : Fin n), Finset.mem_univ _⟩ (n - 1)
      rw [this, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hpos_q : 0 ≤ ∑ i : Fin n, v i * ((dda_modStoch (dda_kCycle n k)).mulVec v) i := by
      rw [dda_modStoch_quad_eq, hdmax_eq]
      have hsum_eq : ∑ i : Fin n, (((n : ℝ) - 1) + 1 - ((dda_kCycle n k).degree i : ℝ)) * (v i) ^ 2 +
          ∑ i : Fin n, ∑ j : Fin n, (if (dda_kCycle n k).Adj i j then v i * v j else 0) =
          (∑ i : Fin n, v i) ^ 2 := by
        have hdiag : ∀ i : Fin n, (((n : ℝ) - 1) + 1 - ((dda_kCycle n k).degree i : ℝ)) = 1 := by
          intro i; rw [hdeg_all i, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
        simp_rw [hdiag, one_mul, hadj_all]
        rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := Finset.add_sum_erase Finset.univ (fun j : Fin n => v i * v j) (Finset.mem_univ i)
        rw [← this, sq]
        have herase : ∑ j : Fin n, (if i ≠ j then v i * v j else 0) =
            ∑ j ∈ Finset.univ.erase i, v i * v j := by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j; simp [ne_comm]
        rw [herase]
      rw [hsum_eq]; exact mul_nonneg (one_div_nonneg.mpr (by linarith)) (sq_nonneg _)
    linarith
  · push Not at hfull
    let shift : ℕ → Fin n → Fin n := fun d i => ⟨(i.val + d) % n, Nat.mod_lt _ (by omega)⟩
    let bshift : ℕ → Fin n → Fin n := fun d i => ⟨(i.val + n - d) % n, Nat.mod_lt _ (by omega)⟩
    have hflt_eq : ∀ i : Fin n, (dda_kCycle n k).neighborFinset i =
        (Finset.Icc 1 k).image (fun d => shift d i) ∪
        (Finset.Icc 1 k).image (fun d => bshift d i) := by
      intro i; ext j
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      simp only [Finset.mem_Icc]
      change (i ≠ j ∧ min ((i.val : ℤ) - j.val).natAbs (n - ((i.val : ℤ) - j.val).natAbs) ≤ k) ↔ _
      constructor
      · rintro ⟨hne, hmin⟩
        rcases min_le_iff.mp hmin with h1 | h2
        · by_cases hij : i.val ≤ j.val
          · left; exact ⟨j.val - i.val, ⟨by have := Fin.val_ne_of_ne hne; omega, by omega⟩,
              Fin.ext (by dsimp [shift]; rw [show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt])⟩
          · right; exact ⟨i.val - j.val, ⟨by omega, by omega⟩,
              Fin.ext (by dsimp [bshift]; rw [show i.val + n - (i.val - j.val) = n + j.val by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt])⟩
        · by_cases hij : i.val ≤ j.val
          · right; exact ⟨n - (j.val - i.val), ⟨by omega, by omega⟩,
              Fin.ext (by dsimp [bshift]; rw [show i.val + n - (n - (j.val - i.val)) = j.val by omega,
                Nat.mod_eq_of_lt j.isLt])⟩
          · left; exact ⟨n - (i.val - j.val), ⟨by omega, by omega⟩,
              Fin.ext (by dsimp [shift]; rw [show i.val + (n - (i.val - j.val)) = n + j.val by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt])⟩
      · rintro (⟨d, ⟨hd1, hd2⟩, rfl⟩ | ⟨d, ⟨hd1, hd2⟩, rfl⟩)
        · refine ⟨fun h => ?_, ?_⟩
          · have hv := congr_arg Fin.val h; dsimp [shift] at hv
            by_cases hc : i.val + d < n
            · rw [Nat.mod_eq_of_lt hc] at hv; omega
            · rw [show i.val + d = n + (i.val + d - n) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)] at hv; omega
          · dsimp [shift]
            have hi := i.isLt
            by_cases hc : i.val + d < n
            · rw [show ((i.val : ℤ) + (d : ℤ)) % (n : ℤ) = (i.val : ℤ) + (d : ℤ) by
                exact Int.emod_eq_of_lt (by omega) (by omega)]
              exact le_trans (min_le_left _ _) (by omega)
            · rw [show ((i.val : ℤ) + (d : ℤ)) % (n : ℤ) = (i.val : ℤ) + (d : ℤ) - (n : ℤ) by
                conv_lhs => rw [show (i.val : ℤ) + (d : ℤ) = (n : ℤ) + ((i.val : ℤ) + (d : ℤ) - (n : ℤ)) by ring]
                rw [Int.add_emod_left, Int.emod_eq_of_lt (by omega) (by omega)]]
              exact le_trans (min_le_right _ _) (by omega)
        · refine ⟨fun h => ?_, ?_⟩
          · have hv := congr_arg Fin.val h; dsimp [bshift] at hv
            by_cases hc : d ≤ i.val
            · rw [show i.val + n - d = n + (i.val - d) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)] at hv; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
          · dsimp [bshift]
            have hi := i.isLt
            by_cases hc : d ≤ i.val
            · rw [show ((i.val + n - d : ℕ) : ℤ) % (n : ℤ) = (i.val : ℤ) - (d : ℤ) by
                rw [show ((i.val + n - d : ℕ) : ℤ) = (n : ℤ) + ((i.val : ℤ) - (d : ℤ)) by omega,
                  Int.add_emod_left, Int.emod_eq_of_lt (by omega) (by omega)]]
              exact le_trans (min_le_left _ _) (by omega)
            · rw [show ((i.val + n - d : ℕ) : ℤ) % (n : ℤ) = (i.val : ℤ) + (n : ℤ) - (d : ℤ) by
                rw [show ((i.val + n - d : ℕ) : ℤ) = (i.val : ℤ) + (n : ℤ) - (d : ℤ) by omega,
                  Int.emod_eq_of_lt (by omega) (by omega)]]
              exact le_trans (min_le_right _ _) (by omega)
    have hdisj : ∀ i : Fin n, Disjoint
        ((Finset.Icc 1 k).image (fun d => shift d i))
        ((Finset.Icc 1 k).image (fun d => bshift d i)) := by
      intro i; rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨d1, hd1, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨d2, hd2, hEq⟩ := Finset.mem_image.mp hx2
      simp only [Finset.mem_Icc] at hd1 hd2
      have hi_lt := i.isLt
      have hv := congr_arg Fin.val hEq.symm; dsimp [shift, bshift] at hv
      by_cases h1 : i.val + d1 < n <;> by_cases h2 : d2 ≤ i.val
      · rw [Nat.mod_eq_of_lt h1, show i.val + n - d2 = n + (i.val - d2) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show i.val + d1 = n + (i.val + d1 - n) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega), show i.val + n - d2 = n + (i.val - d2) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show i.val + d1 = n + (i.val + d1 - n) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hinj1 : ∀ i : Fin n, Set.InjOn (fun d : ℕ => shift d i) (Finset.Icc 1 k) := by
      intro i d1 hd1 d2 hd2 hEq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hd1 hd2
      have hv := congr_arg Fin.val hEq; dsimp [shift] at hv
      by_cases h1 : i.val + d1 < n <;> by_cases h2 : i.val + d2 < n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · rw [Nat.mod_eq_of_lt h1, show i.val + d2 = n + (i.val + d2 - n) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show i.val + d1 = n + (i.val + d1 - n) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
      · rw [show i.val + d1 = n + (i.val + d1 - n) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega), show i.val + d2 = n + (i.val + d2 - n) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hinj2 : ∀ i : Fin n, Set.InjOn (fun d : ℕ => bshift d i) (Finset.Icc 1 k) := by
      intro i d1 hd1 d2 hd2 hEq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hd1 hd2
      have hv := congr_arg Fin.val hEq; dsimp [bshift] at hv
      by_cases h1 : d1 ≤ i.val <;> by_cases h2 : d2 ≤ i.val
      · rw [show i.val + n - d1 = n + (i.val - d1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega), show i.val + n - d2 = n + (i.val - d2) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show i.val + n - d1 = n + (i.val - d1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), show i.val + n - d2 = n + (i.val - d2) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hdeg_eq : ∀ i : Fin n, (dda_kCycle n k).degree i = 2 * k := by
      intro i; rw [SimpleGraph.degree, hflt_eq i,
        Finset.card_union_of_disjoint (hdisj i),
        Finset.card_image_of_injOn (hinj1 i), Finset.card_image_of_injOn (hinj2 i)]
      simp; omega
    have hdmax_eq : dda_dmax (dda_kCycle n k) = 2 * (k : ℝ) := by
      unfold dda_dmax
      have : (Finset.univ.sup fun i : Fin n => (dda_kCycle n k).degree i) = 2 * k := by
        simp_rw [hdeg_eq]
        exact Finset.sup_const ⟨(⟨0, by omega⟩ : Fin n), Finset.mem_univ _⟩ (2 * k)
      rw [this]; push_cast; ring
    have hadj_sum : ∑ i : Fin n, ∑ j : Fin n, (if (dda_kCycle n k).Adj i j then v i * v j else 0) =
        2 * ∑ d ∈ Finset.Icc 1 k, ∑ i : Fin n, v i * v (shift d i) := by
      have hrow : ∀ i : Fin n,
          ∑ j : Fin n, (if (dda_kCycle n k).Adj i j then v i * v j else 0) =
          ∑ d ∈ Finset.Icc 1 k, (v i * v (shift d i) + v i * v (bshift d i)) := by
        intro i
        rw [← Finset.sum_filter,
          show Finset.univ.filter (fun j => (dda_kCycle n k).Adj i j) = (dda_kCycle n k).neighborFinset i from
            by ext j; simp [SimpleGraph.mem_neighborFinset],
          hflt_eq i, Finset.sum_union (hdisj i), Finset.sum_image (hinj1 i), Finset.sum_image (hinj2 i),
          Finset.sum_add_distrib]
      simp_rw [hrow, Finset.sum_add_distrib]
      have hsym_shift : ∀ d ∈ Finset.Icc 1 k,
          ∑ i : Fin n, v i * v (bshift d i) = ∑ i : Fin n, v i * v (shift d i) := by
        intro d hd
        let e : Fin n ≃ Fin n :=
          { toFun := bshift d
            invFun := shift d
            left_inv := fun i => Fin.ext (by
              have hi := i.isLt
              have hd2 := (Finset.mem_Icc.mp hd).2; dsimp [shift, bshift]
              by_cases hc : d ≤ i.val
              · rw [show i.val + n - d = n + (i.val - d) by omega, Nat.add_mod_left,
                  Nat.mod_eq_of_lt (by omega : i.val - d < n), show i.val - d + d = i.val by omega,
                  Nat.mod_eq_of_lt hi]
              · rw [Nat.mod_eq_of_lt (by omega : i.val + n - d < n),
                  show i.val + n - d + d = n + i.val by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt hi])
            right_inv := fun i => Fin.ext (by
              have hi := i.isLt
              have hd2 := (Finset.mem_Icc.mp hd).2; dsimp [shift, bshift]
              by_cases hc : i.val + d < n
              · rw [Nat.mod_eq_of_lt hc, show i.val + d + n - d = n + i.val by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt hi]
              · rw [show i.val + d = n + (i.val + d - n) by omega, Nat.add_mod_left,
                  Nat.mod_eq_of_lt (by omega : i.val + d - n < n),
                  show i.val + d - n + n - d = i.val by omega,
                  Nat.mod_eq_of_lt hi]) }
        exact (Equiv.sum_comp e.symm (fun i => v i * v (e i))).symm.trans
          (Finset.sum_congr rfl fun i _ => by
            change v (shift d i) * v (e (e.symm i)) = v i * v (shift d i)
            rw [e.apply_symm_apply i, mul_comm])
      have hcomm1 : ∑ i : Fin n, ∑ d ∈ Finset.Icc 1 k, v i * v (shift d i) =
          ∑ d ∈ Finset.Icc 1 k, ∑ i : Fin n, v i * v (shift d i) := Finset.sum_comm
      have hcomm2 : ∑ i : Fin n, ∑ d ∈ Finset.Icc 1 k, v i * v (bshift d i) =
          ∑ d ∈ Finset.Icc 1 k, ∑ i : Fin n, v i * v (shift d i) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl hsym_shift
      linarith
    let θ : Fin n → ℝ := fun m => 2 * Real.pi * (m.val : ℝ) / (n : ℝ)
    let hat : Fin n → ℝ := fun m =>
      (∑ i : Fin n, v i * Real.cos ((i.val : ℝ) * θ m)) ^ 2 +
      (∑ i : Fin n, v i * Real.sin ((i.val : ℝ) * θ m)) ^ 2
    have hparseval : ∀ d : ℕ, d < n →
        ∑ m : Fin n, Real.cos ((d : ℝ) * θ m) * hat m =
        (n : ℝ) * ∑ i : Fin n, v i * v (shift d i) := by
      intro d hd
      have hhat_eq : ∀ m : Fin n, hat m =
          ∑ i : Fin n, ∑ j : Fin n, v i * v j * Real.cos (((i.val : ℤ) - (j.val : ℤ) : ℝ) * θ m) := by
        intro m; dsimp [hat]; rw [sq, sq, Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (((i.val : ℤ) - (j.val : ℤ) : ℝ) * θ m) = (i.val : ℝ) * θ m - (j.val : ℝ) * θ m by
          push_cast; ring, Real.cos_sub]; ring
      simp_rw [hhat_eq, Finset.mul_sum]; rw [Finset.sum_comm]
      have hsw : ∑ i : Fin n, ∑ m : Fin n, ∑ j : Fin n,
          Real.cos ((d : ℝ) * θ m) * (v i * v j * Real.cos (((i.val : ℤ) - (j.val : ℤ) : ℝ) * θ m)) =
          ∑ i : Fin n, ∑ j : Fin n, v i * v j *
            ∑ m : Fin n, Real.cos ((d : ℝ) * θ m) * Real.cos (((i.val : ℤ) - (j.val : ℤ) : ℝ) * θ m) := by
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      rw [hsw]
      have horth : ∀ i j : Fin n,
          ∑ m : Fin n, Real.cos ((d : ℝ) * θ m) * Real.cos (((i.val : ℤ) - (j.val : ℤ) : ℝ) * θ m) =
          (n : ℝ) / 2 * ((if j = shift d i then (1 : ℝ) else 0) +
                         (if i = shift d j then (1 : ℝ) else 0)) := by
        intro i j
        have hprod : ∀ m : Fin n,
            Real.cos ((d : ℝ) * θ m) * Real.cos (((i.val : ℤ) - (j.val : ℤ) : ℝ) * θ m) =
            (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * (((i.val : ℤ) - (j.val : ℤ) + (d : ℤ) : ℤ) : ℝ) * (m.val : ℝ) / (n : ℝ)) +
                           Real.cos (2 * Real.pi * (((i.val : ℤ) - (j.val : ℤ) - (d : ℤ) : ℤ) : ℝ) * (m.val : ℝ) / (n : ℝ))) := by
          intro m
          have h1 : Real.cos (((i.val : ℤ) - (j.val : ℤ) : ℝ) * θ m + (d : ℝ) * θ m) +
              Real.cos (((i.val : ℤ) - (j.val : ℤ) : ℝ) * θ m - (d : ℝ) * θ m) =
              2 * Real.cos ((d : ℝ) * θ m) * Real.cos (((i.val : ℤ) - (j.val : ℤ) : ℝ) * θ m) := by
            rw [Real.cos_add, Real.cos_sub]; ring
          have ha1 : ((i.val : ℤ) - (j.val : ℤ) : ℝ) * θ m + (d : ℝ) * θ m =
              2 * Real.pi * (((i.val : ℤ) - (j.val : ℤ) + (d : ℤ) : ℤ) : ℝ) * (m.val : ℝ) / (n : ℝ) := by
            dsimp [θ]; push_cast; ring
          have ha2 : ((i.val : ℤ) - (j.val : ℤ) : ℝ) * θ m - (d : ℝ) * θ m =
              2 * Real.pi * (((i.val : ℤ) - (j.val : ℤ) - (d : ℤ) : ℤ) : ℝ) * (m.val : ℝ) / (n : ℝ) := by
            dsimp [θ]; push_cast; ring
          rw [ha1, ha2] at h1; linarith
        simp_rw [hprod, ← Finset.mul_sum, Finset.sum_add_distrib]
        rw [dda_sum_cos_root (by omega : 1 ≤ n) ((i.val : ℤ) - (j.val : ℤ) + (d : ℤ)),
            dda_sum_cos_root (by omega : 1 ≤ n) ((i.val : ℤ) - (j.val : ℤ) - (d : ℤ))]
        have hdvd1 : (n : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ) + (d : ℤ)) ↔ j = shift d i := by
          have hi := i.isLt; have hj := j.isLt
          constructor
          · rintro ⟨q, hq⟩; refine Fin.ext ?_; dsimp [shift]
            have hlo : -1 < q := by nlinarith
            have hhi : q < 2 := by nlinarith
            have : q = 0 ∨ q = 1 := by omega
            rcases this with rfl | rfl
            · rw [show i.val + d = j.val by omega, Nat.mod_eq_of_lt hj]
            · rw [show i.val + d = n + j.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
          · intro hEq; have hv := congr_arg Fin.val hEq; dsimp [shift] at hv
            by_cases hc : i.val + d < n
            · rw [Nat.mod_eq_of_lt hc] at hv; exact ⟨0, by omega⟩
            · rw [show i.val + d = n + (i.val + d - n) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega : i.val + d - n < n)] at hv; exact ⟨1, by omega⟩
        have hdvd2 : (n : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ) - (d : ℤ)) ↔ i = shift d j := by
          have hi := i.isLt; have hj := j.isLt
          constructor
          · rintro ⟨q, hq⟩; refine Fin.ext ?_; dsimp [shift]
            have hlo : -2 < q := by nlinarith
            have hhi : q < 1 := by nlinarith
            have : q = 0 ∨ q = -1 := by omega
            rcases this with rfl | rfl
            · rw [show j.val + d = i.val by omega, Nat.mod_eq_of_lt hi]
            · rw [show j.val + d = n + i.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
          · intro hEq; have hv := congr_arg Fin.val hEq; dsimp [shift] at hv
            by_cases hc : j.val + d < n
            · rw [Nat.mod_eq_of_lt hc] at hv; exact ⟨0, by omega⟩
            · rw [show j.val + d = n + (j.val + d - n) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega : j.val + d - n < n)] at hv; exact ⟨-1, by omega⟩
        simp only [hdvd1, hdvd2]; split_ifs <;> ring
      simp_rw [horth]
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, v i * v j * ((n : ℝ) / 2 *
          ((if j = shift d i then (1 : ℝ) else 0) + (if i = shift d j then (1 : ℝ) else 0))) =
          ((n : ℝ) / 2) * (∑ i : Fin n, ∑ j : Fin n, (if j = shift d i then v i * v j else 0) +
                           ∑ i : Fin n, ∑ j : Fin n, (if i = shift d j then v i * v j else 0)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hsplit]
      have hs1 : ∑ i : Fin n, ∑ j : Fin n, (if j = shift d i then v i * v j else 0) =
          ∑ i : Fin n, v i * v (shift d i) := Finset.sum_congr rfl fun i _ => by simp
      have hs2 : ∑ i : Fin n, ∑ j : Fin n, (if i = shift d j then v i * v j else 0) =
          ∑ i : Fin n, v i * v (shift d i) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      rw [hs1, hs2]
      have hgoal : ((n : ℝ) / 2) * (∑ i : Fin n, v i * v (shift d i) + ∑ i : Fin n, v i * v (shift d i)) =
          (n : ℝ) * ∑ i : Fin n, v i * v (shift d i) := by ring
      simpa only [Finset.mul_sum, mul_assoc] using hgoal
    have hparseval0 : ∑ m : Fin n, hat m = (n : ℝ) * ∑ i : Fin n, (v i) ^ 2 := by
      have h0 := hparseval 0 (by omega)
      have hsh0 : ∀ i : Fin n, shift 0 i = i := fun i => Fin.ext (by simp [shift, Nat.mod_eq_of_lt i.isLt])
      simpa [hsh0, sq] using h0
    have hhat_nn : ∀ m : Fin n, 0 ≤ hat m := fun m => by dsimp [hat]; positivity
    have hkernel : -(2 * (k : ℝ) + 1) / 2 * ((n : ℝ) * ∑ i : Fin n, (v i) ^ 2) ≤
        (n : ℝ) * (∑ i : Fin n, (v i) ^ 2 + 2 * ∑ d ∈ Finset.Icc 1 k, ∑ i : Fin n, v i * v (shift d i)) := by
      rw [← hparseval0, Finset.mul_sum]
      calc ∑ m : Fin n, -(2 * (k : ℝ) + 1) / 2 * hat m
          ≤ ∑ m : Fin n, (1 + 2 * ∑ d ∈ Finset.Icc 1 k, Real.cos ((d : ℝ) * θ m)) * hat m := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hθ0 : 0 ≤ θ m := by dsimp [θ]; positivity
            have hθ2 : θ m ≤ 2 * Real.pi := by
              dsimp [θ]; rw [div_le_iff₀ hn_pos]
              have hm : (m.val : ℝ) ≤ n := by exact_mod_cast m.isLt.le
              nlinarith [Real.pi_pos]
            exact mul_le_mul_of_nonneg_right (dda_dirichlet_kernel_lb k hθ0 hθ2) (hhat_nn m)
        _ = (∑ m : Fin n, hat m) + 2 * ∑ d ∈ Finset.Icc 1 k, ∑ m : Fin n, Real.cos ((d : ℝ) * θ m) * hat m := by
            simp_rw [add_mul, one_mul, Finset.sum_add_distrib, mul_assoc, Finset.sum_mul]
            congr 1; rw [Finset.sum_comm, Finset.mul_sum]
        _ = (n : ℝ) * (∑ i : Fin n, (v i) ^ 2 + 2 * ∑ d ∈ Finset.Icc 1 k, ∑ i : Fin n, v i * v (shift d i)) := by
            rw [hparseval0]
            have hps : ∑ d ∈ Finset.Icc 1 k, ∑ m : Fin n, Real.cos ((d : ℝ) * θ m) * hat m =
                (n : ℝ) * ∑ d ∈ Finset.Icc 1 k, ∑ i : Fin n, v i * v (shift d i) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun d hd => hparseval d (by have := (Finset.mem_Icc.mp hd).2; omega)
            rw [hps]; ring
    rw [dda_modStoch_quad_eq, hdmax_eq, hadj_sum]
    have hdiag1 : ∀ i : Fin n, 2 * (k : ℝ) + 1 - ((dda_kCycle n k).degree i : ℝ) = 1 := by
      intro i; rw [hdeg_eq i]; push_cast; ring
    simp_rw [hdiag1, one_mul]
    have hdiv_n : -(2 * (k : ℝ) + 1) / 2 * ∑ i : Fin n, (v i) ^ 2 ≤
        ∑ i : Fin n, (v i) ^ 2 + 2 * ∑ d ∈ Finset.Icc 1 k, ∑ i : Fin n, v i * v (shift d i) := by
      nlinarith
    have hden_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdiv_n (one_div_nonneg.mpr hden_pos.le)
    have hcancel : (1 / (2 * (k : ℝ) + 1)) * (-(2 * (k : ℝ) + 1) / 2 * ∑ i : Fin n, (v i) ^ 2) =
        -(1 / 2 : ℝ) * ∑ i : Fin n, (v i) ^ 2 := by
      field_simp [hden_pos.ne']
    linarith

-- === MODULE: M07b_PathQuad.lean ===
/-! ### Spectral lower bound for k-connected paths (all 1 <= k < n) -/

lemma dda_kPath_quad_lb {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n) (v : Fin n → ℝ) :
    -(1 / 2 : ℝ) * ∑ i : Fin n, (v i) ^ 2 ≤
      ∑ i : Fin n, v i * ((dda_modStoch (dda_kPath n k)).mulVec v) i := by
  by_cases hfull : n ≤ 2 * k + 1
  · have hmid_deg : (dda_kPath n k).degree ⟨n / 2, by omega⟩ = n - 1 := by
      rw [SimpleGraph.degree]
      have : (dda_kPath n k).neighborFinset ⟨n / 2, by omega⟩ =
          Finset.univ.erase ⟨n / 2, by omega⟩ := by
        ext j; rw [SimpleGraph.mem_neighborFinset]; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        change ((⟨n / 2, by omega⟩ : Fin n) ≠ j ∧ (((n / 2 : ℕ) : ℤ) - (j.val : ℤ)).natAbs ≤ k) ↔ j ≠ ⟨n / 2, by omega⟩
        constructor
        · exact fun h => h.1.symm
        · intro hne; exact ⟨hne.symm, by omega⟩
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hdmax_eq : dda_dmax (dda_kPath n k) = (n : ℝ) - 1 := by
      unfold dda_dmax
      have hle : (Finset.univ.sup fun i : Fin n => (dda_kPath n k).degree i) ≤ n - 1 := by
        refine Finset.sup_le fun i _ => ?_
        have hlt := (dda_kPath n k).degree_lt_card_verts i
        rw [Fintype.card_fin] at hlt; omega
      have hge : n - 1 ≤ (Finset.univ.sup fun i : Fin n => (dda_kPath n k).degree i) := by
        rw [← hmid_deg]
        exact Finset.le_sup (f := fun i : Fin n => (dda_kPath n k).degree i) (Finset.mem_univ (⟨n / 2, by omega⟩ : Fin n))
      rw [le_antisymm hle hge, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hpsd : 0 ≤ ∑ i : Fin n, v i * ((dda_modStoch (dda_kPath n k)).mulVec v) i := by
      rw [dda_modStoch_quad_eq, hdmax_eq]
      have hcomp_id : ∑ i : Fin n, (((n : ℝ) - 1) + 1 - ((dda_kPath n k).degree i : ℝ)) * (v i) ^ 2 +
          ∑ i : Fin n, ∑ j : Fin n, (if (dda_kPath n k).Adj i j then v i * v j else 0) =
          (∑ i : Fin n, v i) ^ 2 +
          (∑ i : Fin n, ((n : ℝ) - 1 - ((dda_kPath n k).degree i : ℝ)) * (v i) ^ 2 -
           ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ ¬(dda_kPath n k).Adj i j then v i * v j else 0)) := by
        have hall : (∑ i : Fin n, v i) ^ 2 =
            ∑ i : Fin n, (v i) ^ 2 +
            ∑ i : Fin n, ∑ j : Fin n, (if (dda_kPath n k).Adj i j then v i * v j else 0) +
            ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ ¬(dda_kPath n k).Adj i j then v i * v j else 0) := by
          rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := Finset.add_sum_erase Finset.univ (fun j : Fin n => v i * v j) (Finset.mem_univ i)
          rw [← this, sq]
          have hsp : ∑ j ∈ Finset.univ.erase i, v i * v j =
              ∑ j : Fin n, (if (dda_kPath n k).Adj i j then v i * v j else 0) +
              ∑ j : Fin n, (if i ≠ j ∧ ¬(dda_kPath n k).Adj i j then v i * v j else 0) := by
            rw [← Finset.sum_add_distrib]
            have he : ∑ j : Fin n, (if i ≠ j then v i * v j else 0) =
                ∑ j ∈ Finset.univ.erase i, v i * v j := by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext j; simp [ne_comm]
            rw [← he]; refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h1 : i = j
            · subst h1; simp
            · by_cases h2 : (dda_kPath n k).Adj i j <;> simp [h1, h2]
          linarith
        have hdiag : ∑ i : Fin n, (((n : ℝ) - 1) + 1 - ((dda_kPath n k).degree i : ℝ)) * (v i) ^ 2 =
            ∑ i : Fin n, (v i) ^ 2 +
            ∑ i : Fin n, ((n : ℝ) - 1 - ((dda_kPath n k).degree i : ℝ)) * (v i) ^ 2 := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        linarith
      have hcomp_nn : ∑ i : Fin n, ∑ j : Fin n,
          (if i ≠ j ∧ ¬(dda_kPath n k).Adj i j then v i * v j else 0) ≤
          ∑ i : Fin n, ((n : ℝ) - 1 - ((dda_kPath n k).degree i : ℝ)) * (v i) ^ 2 := by
        have hpair : ∀ i j : Fin n,
            (if i ≠ j ∧ ¬(dda_kPath n k).Adj i j then v i * v j else 0) ≤
            (if i ≠ j ∧ ¬(dda_kPath n k).Adj i j then ((v i) ^ 2 + (v j) ^ 2) / 2 else 0) := by
          intro i j; split_ifs <;> nlinarith [sq_nonneg (v i - v j)]
        have hsum_deg : ∀ i : Fin n,
            ∑ j : Fin n, (if i ≠ j ∧ ¬(dda_kPath n k).Adj i j then (1 : ℝ) else 0) =
            (n : ℝ) - 1 - ((dda_kPath n k).degree i : ℝ) := by
          intro i
          have htot : ∑ j : Fin n, (if i ≠ j then (1 : ℝ) else 0) = (n : ℝ) - 1 := by
            rw [← Finset.sum_filter]
            have : Finset.univ.filter (fun j : Fin n => i ≠ j) = Finset.univ.erase i := by
              ext j; simp [ne_comm]
            rw [this]; simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub (by omega : 1 ≤ n)]
          have hsplit : ∑ j : Fin n, (if i ≠ j then (1 : ℝ) else 0) =
              ∑ j : Fin n, (if (dda_kPath n k).Adj i j then (1 : ℝ) else 0) +
              ∑ j : Fin n, (if i ≠ j ∧ ¬(dda_kPath n k).Adj i j then (1 : ℝ) else 0) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h1 : i = j
            · subst h1; simp
            · by_cases h2 : (dda_kPath n k).Adj i j <;> simp [h1, h2]
          rw [dda_sum_adj_eq_deg] at hsplit; linarith
        calc _ ≤ ∑ i : Fin n, ∑ j : Fin n,
                (if i ≠ j ∧ ¬(dda_kPath n k).Adj i j then ((v i) ^ 2 + (v j) ^ 2) / 2 else 0) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
          _ = (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ ¬(dda_kPath n k).Adj i j then (v i) ^ 2 else 0) +
                             ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ ¬(dda_kPath n k).Adj i j then (v j) ^ 2 else 0)) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          _ = ∑ i : Fin n, ((n : ℝ) - 1 - ((dda_kPath n k).degree i : ℝ)) * (v i) ^ 2 := by
              have hs1 : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ ¬(dda_kPath n k).Adj i j then (v i) ^ 2 else 0) =
                  ∑ i : Fin n, ((n : ℝ) - 1 - ((dda_kPath n k).degree i : ℝ)) * (v i) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← hsum_deg i, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
              have hs2 : ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ ¬(dda_kPath n k).Adj i j then (v j) ^ 2 else 0) =
                  ∑ i : Fin n, ((n : ℝ) - 1 - ((dda_kPath n k).degree i : ℝ)) * (v i) ^ 2 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← hsum_deg j, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hsym : (i ≠ j ∧ ¬(dda_kPath n k).Adj i j) ↔ (j ≠ i ∧ ¬(dda_kPath n k).Adj j i) :=
                  ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩,
                   fun ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩
                simp only [hsym]; split_ifs <;> ring
              rw [hs1, hs2]; ring
      rw [hcomp_id]
      exact mul_nonneg (one_div_nonneg.mpr (by linarith)) (by linarith [sq_nonneg (∑ i : Fin n, v i)])
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (v i))]
  · push Not at hfull
    let N := n + k
    let v' : Fin N → ℝ := fun i => if hi : i.val < n then v ⟨i.val, hi⟩ else 0
    have hcyc := dda_kCycle_quad_lb (n := N) (k := k) (by omega) hk (by omega) v'
    have hsum_v' : ∑ i : Fin N, (v' i) ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < n)]
      have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬i.val < n), (v' i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [v', (Finset.mem_filter.mp hi).2]
      rw [htail, add_zero]
      exact Finset.sum_bij (fun (i : Fin N) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin n))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congr_arg (fun x : Fin n => x.val) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun i hi => by simp [v', (Finset.mem_filter.mp hi).2])
    have hdmax_p : dda_dmax (dda_kPath n k) = 2 * (k : ℝ) := by
      unfold dda_dmax
      have hle : (Finset.univ.sup fun i : Fin n => (dda_kPath n k).degree i) ≤ 2 * k :=
        Finset.sup_le fun i _ => (dda_kPath_deg_bounds hn hk hkn i).2
      have hmid : (dda_kPath n k).degree ⟨k, by omega⟩ = 2 * k := by
        rw [SimpleGraph.degree]
        let S : Finset (Fin n) := ((Finset.Icc 0 (2 * k)).erase k).attach.image
          (fun p => ⟨p.1, by have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase p.2)).2; omega⟩)
        have heq : (dda_kPath n k).neighborFinset ⟨k, by omega⟩ = S := by
          ext j; rw [SimpleGraph.mem_neighborFinset]
          simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_erase, Finset.mem_Icc]
          change ((⟨k, by omega⟩ : Fin n) ≠ j ∧ ((k : ℤ) - (j.val : ℤ)).natAbs ≤ k) ↔ _
          constructor
          · rintro ⟨hne, hd⟩
            exact ⟨j.val, ⟨Fin.val_ne_of_ne hne.symm, by omega, by omega⟩, Fin.ext rfl⟩
          · rintro ⟨m, ⟨hne, h1, h2⟩, rfl⟩
            exact ⟨fun h => hne (by simpa using (congr_arg (fun x : Fin n => x.val) h).symm), by dsimp; omega⟩
        rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by simpa using congr_arg (fun x : Fin n => x.val) h)),
          Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
        simp only [Nat.card_Icc]; omega
      have hge : 2 * k ≤ (Finset.univ.sup fun i : Fin n => (dda_kPath n k).degree i) := by
        rw [← hmid]; exact Finset.le_sup (f := fun i : Fin n => (dda_kPath n k).degree i)
          (Finset.mem_univ (⟨k, by omega⟩ : Fin n))
      rw [le_antisymm hle hge]; push_cast; ring
    have hdmax_c : dda_dmax (dda_kCycle N k) = 2 * (k : ℝ) := by
      unfold dda_dmax
      have hle : (Finset.univ.sup fun i : Fin N => (dda_kCycle N k).degree i) ≤ 2 * k :=
        Finset.sup_le fun i _ => (dda_kCycle_deg_bounds (by omega) hk (by omega) i).2
      have hdeg0 : (dda_kCycle N k).degree ⟨0, by omega⟩ ≥ 2 * k := by
        have hsub : Finset.image (fun d : Fin k => (⟨d.val + 1, by omega⟩ : Fin N)) Finset.univ ∪
            Finset.image (fun d : Fin k => (⟨N - (d.val + 1), by omega⟩ : Fin N)) Finset.univ ⊆
            (dda_kCycle N k).neighborFinset ⟨0, by omega⟩ := by
          intro j hj; rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hj
          rcases hj with ⟨d, rfl⟩ | ⟨d, rfl⟩
          · exact ⟨fun h => by have := congr_arg Fin.val h; dsimp at this; omega,
              le_trans (min_le_left _ _) (by dsimp; omega)⟩
          · exact ⟨fun h => by have := congr_arg Fin.val h; dsimp at this; omega,
              le_trans (min_le_right _ _) (by dsimp; omega)⟩
        have hdisj : Disjoint
            (Finset.image (fun d : Fin k => (⟨d.val + 1, by omega⟩ : Fin N)) Finset.univ)
            (Finset.image (fun d : Fin k => (⟨N - (d.val + 1), by omega⟩ : Fin N)) Finset.univ) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          obtain ⟨d1, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨d2, _, hEq⟩ := Finset.mem_image.mp h2
          have := congr_arg Fin.val hEq; dsimp at this; omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)),
            Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)),
            Finset.card_fin] at hc
        rw [SimpleGraph.degree]; omega
      have hge : 2 * k ≤ (Finset.univ.sup fun i : Fin N => (dda_kCycle N k).degree i) :=
        le_trans hdeg0 (Finset.le_sup (f := fun i : Fin N => (dda_kCycle N k).degree i)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin N)))
      rw [le_antisymm hle hge]; push_cast; ring
    have hcomp : ∑ i : Fin N, v' i * ((dda_modStoch (dda_kCycle N k)).mulVec v') i ≤
        ∑ i : Fin n, v i * ((dda_modStoch (dda_kPath n k)).mulVec v) i := by
      rw [dda_modStoch_quad_eq, dda_modStoch_quad_eq, hdmax_p, hdmax_c]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · have hdiag_le : ∀ i : Fin n,
            2 * (k : ℝ) + 1 - ((dda_kCycle N k).degree ⟨i.val, by omega⟩ : ℝ) ≤
            2 * (k : ℝ) + 1 - ((dda_kPath n k).degree i : ℝ) := by
          intro i
          have h1 : (dda_kPath n k).degree i ≤ (dda_kCycle N k).degree ⟨i.val, by omega⟩ := by
            rw [SimpleGraph.degree, SimpleGraph.degree]
            refine Finset.card_le_card_of_injOn (fun j : Fin n => (⟨j.val, by omega⟩ : Fin N)) ?_ ?_
            · intro j hj; rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hj ⊢
              exact ⟨fun h => hj.1 (Fin.ext (by simpa using congr_arg (fun x : Fin N => x.val) h)),
                le_trans (min_le_left _ _) hj.2⟩
            · intro a _ b _ h; exact Fin.ext (by simpa using congr_arg (fun x : Fin N => x.val) h)
          have h1r : ((dda_kPath n k).degree i : ℝ) ≤ ((dda_kCycle N k).degree ⟨i.val, by omega⟩ : ℝ) := by
            exact_mod_cast h1
          linarith
        have hl : ∑ i : Fin N, (2 * (k : ℝ) + 1 - ((dda_kCycle N k).degree i : ℝ)) * (v' i) ^ 2 =
            ∑ i : Fin n, (2 * (k : ℝ) + 1 - ((dda_kCycle N k).degree ⟨i.val, by omega⟩ : ℝ)) * (v i) ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < n)]
          have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬i.val < n),
              (2 * (k : ℝ) + 1 - ((dda_kCycle N k).degree i : ℝ)) * (v' i) ^ 2 = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [v', (Finset.mem_filter.mp hi).2]
          rw [htail, add_zero]
          exact Finset.sum_bij (fun (i : Fin N) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin n))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congr_arg (fun x : Fin n => x.val) h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            (fun i hi => by simp [v', (Finset.mem_filter.mp hi).2])
        rw [hl]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag_le i) (sq_nonneg _)
      · have hpair_eq : ∑ i : Fin N, ∑ j : Fin N, (if (dda_kCycle N k).Adj i j then v' i * v' j else 0) =
            ∑ i : Fin n, ∑ j : Fin n, (if (dda_kPath n k).Adj i j then v i * v j else 0) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < n)]
          have htail1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬i.val < n),
              ∑ j : Fin N, (if (dda_kCycle N k).Adj i j then v' i * v' j else 0) = 0 :=
            Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
              simp [v', (Finset.mem_filter.mp hi).2]
          rw [htail1, add_zero]
          refine Finset.sum_bij (fun (i : Fin N) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin n))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congr_arg (fun x : Fin n => x.val) h))
            (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
            (fun i hi => ?_)
          have hin : i.val < n := (Finset.mem_filter.mp hi).2
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => j.val < n)]
          have htail2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬j.val < n),
              (if (dda_kCycle N k).Adj i j then v' i * v' j else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [v', (Finset.mem_filter.mp hj).2]
          rw [htail2, add_zero]
          refine Finset.sum_bij (fun (j : Fin N) hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin n))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congr_arg (fun x : Fin n => x.val) h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            (fun j hj => ?_)
          have hjn : j.val < n := (Finset.mem_filter.mp hj).2
          have hadj_iff : (dda_kCycle N k).Adj i j ↔ (dda_kPath n k).Adj ⟨i.val, hin⟩ ⟨j.val, hjn⟩ := by
            constructor
            · rintro ⟨hne, hmin⟩
              refine ⟨fun h => hne (Fin.ext (by simpa using congr_arg (fun x : Fin n => x.val) h)), ?_⟩
              rcases min_le_iff.mp hmin with h1 | h2 <;> [exact h1; omega]
            · rintro ⟨hne, hd⟩
              exact ⟨fun h => hne (Fin.ext (by simpa using congr_arg (fun x : Fin N => x.val) h)),
                le_trans (min_le_left _ _) hd⟩
          simp only [v', hin, hjn, ↓reduceDIte, hadj_iff]
        exact le_of_eq hpair_eq
    linarith [hcyc, hsum_v', hcomp]

-- === MODULE: M07c_AllGaps.lean ===
/-! ### Full-range Poincare and spectral gap bounds for k-paths, k-cycles, k-grids, and k-tori -/

private lemma dda_clique_within_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (S : Finset (Fin n)) (x : Fin n → ℝ) {b : ℝ} (hb_pos : 0 < b)
    (hcard : b ≤ (S.card : ℝ)) (hadj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j) :
    let mu := (∑ i ∈ S, x i) / (S.card : ℝ)
    ∑ i ∈ S, (x i - mu) ^ 2 ≤
      (1 / b) * ∑ i ∈ S, ∑ j ∈ S, (if G.Adj i j then (x i - x j) ^ 2 else 0) := by
  intro mu
  have hc_pos : (0 : ℝ) < S.card := lt_of_lt_of_le hb_pos hcard
  have hsum0 : ∑ i ∈ S, (x i - mu) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp [mu]; field_simp [hc_pos.ne']; ring
  have hEq : ∑ i ∈ S, ∑ j ∈ S, (x i - x j) ^ 2 =
      2 * (S.card : ℝ) * ∑ i ∈ S, (x i - mu) ^ 2 := by
    have h1 : ∀ i j : Fin n, (x i - x j) ^ 2 =
        (x i - mu) ^ 2 + (x j - mu) ^ 2 - 2 * (x i - mu) * (x j - mu) := fun _ _ => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : ∑ i ∈ S, ∑ _j ∈ S, (x i - mu) ^ 2 = (S.card : ℝ) * ∑ i ∈ S, (x i - mu) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hb' : ∑ _i ∈ S, ∑ j ∈ S, (x j - mu) ^ 2 = (S.card : ℝ) * ∑ j ∈ S, (x j - mu) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hc : ∑ i ∈ S, ∑ j ∈ S, 2 * (x i - mu) * (x j - mu) =
        2 * (∑ i ∈ S, (x i - mu)) * (∑ j ∈ S, (x j - mu)) := by
      rw [Finset.mul_sum (s := S) (a := (2 : ℝ)), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [ha, hb', hc, hsum0]; ring
  have hadj_eq : ∑ i ∈ S, ∑ j ∈ S, (x i - x j) ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, (if G.Adj i j then (x i - x j) ^ 2 else 0) :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      by_cases hne : i = j
      · subst hne; simp
      · rw [if_pos (hadj i hi j hj hne)]
  rw [← hadj_eq, hEq, one_div_mul_eq_div, le_div_iff₀ hb_pos]
  have hnn : 0 ≤ ∑ i ∈ S, (x i - mu) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

private lemma dda_biclique_step_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (A B : Finset (Fin n)) (x : Fin n → ℝ) {b : ℝ} (hb_pos : 0 < b)
    (hcA : b ≤ (A.card : ℝ)) (hcB : b ≤ (B.card : ℝ))
    (hadj : ∀ i ∈ A, ∀ j ∈ B, G.Adj i j) :
    ((∑ i ∈ A, x i) / (A.card : ℝ) - (∑ j ∈ B, x j) / (B.card : ℝ)) ^ 2 ≤
      (1 / b ^ 2) * ∑ i ∈ A, ∑ j ∈ B, (if G.Adj i j then (x i - x j) ^ 2 else 0) := by
  have hAp : (0 : ℝ) < A.card := lt_of_lt_of_le hb_pos hcA
  have hBp : (0 : ℝ) < B.card := lt_of_lt_of_le hb_pos hcB
  have hdiff : (∑ i ∈ A, x i) / (A.card : ℝ) - (∑ j ∈ B, x j) / (B.card : ℝ) =
      (∑ i ∈ A, ∑ j ∈ B, (x i - x j)) / ((A.card : ℝ) * (B.card : ℝ)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [hAp.ne', hBp.ne']
    rw [← Finset.mul_sum]; ring
  have hcs : (∑ i ∈ A, ∑ j ∈ B, (x i - x j)) ^ 2 ≤
      ((A.card : ℝ) * (B.card : ℝ)) * ∑ i ∈ A, ∑ j ∈ B, (x i - x j) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (A ×ˢ B) (fun _ => (1 : ℝ)) (fun p => x p.1 - x p.2)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_product, nsmul_eq_mul,
      mul_one, Nat.cast_mul] at h
    rwa [Finset.sum_product, Finset.sum_product] at h
  have hp_pos : 0 < (A.card : ℝ) * (B.card : ℝ) := mul_pos hAp hBp
  have h1 : ((∑ i ∈ A, x i) / (A.card : ℝ) - (∑ j ∈ B, x j) / (B.card : ℝ)) ^ 2 ≤
      (1 / ((A.card : ℝ) * (B.card : ℝ))) * ∑ i ∈ A, ∑ j ∈ B, (x i - x j) ^ 2 := by
    rw [hdiff, div_pow, one_div_mul_eq_div, div_le_div_iff₀ (sq_pos_of_pos hp_pos) hp_pos]
    exact (mul_le_mul_of_nonneg_right hcs hp_pos.le).trans_eq (by ring)
  have h2 : 1 / ((A.card : ℝ) * (B.card : ℝ)) ≤ 1 / b ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hb_pos)
      (by rw [sq]; exact mul_le_mul hcA hcB hb_pos.le (by positivity))
  have h3 : ∑ i ∈ A, ∑ j ∈ B, (x i - x j) ^ 2 =
      ∑ i ∈ A, ∑ j ∈ B, (if G.Adj i j then (x i - x j) ^ 2 else 0) :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [if_pos (hadj i hi j hj)]
  rw [h3] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h2
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))

private lemma dda_chain_sq_le {q : ℕ} (mu : Fin q → ℝ) (r s : Fin q) :
    (mu r - mu s) ^ 2 ≤ (q : ℝ) * ∑ t ∈ Finset.range (q - 1),
      (if ht : t + 1 < q then (mu ⟨t, by omega⟩ - mu ⟨t + 1, ht⟩) ^ 2 else 0) := by
  let lo := min r.val s.val; let hi := max r.val s.val
  have hstep : ∀ (a c : ℕ) (_hab : a ≤ c) (_hc : c < q),
      |mu ⟨a, by omega⟩ - mu ⟨c, by omega⟩| ≤ ∑ t ∈ Finset.Ico a c,
        (if ht : t + 1 < q then |mu ⟨t, by omega⟩ - mu ⟨t + 1, ht⟩| else 0) := by
    intro a c hab hc
    induction c with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ c ih =>
      by_cases h : a = c + 1
      · subst h; simp
      · rw [show Finset.Ico a (c + 1) = insert c (Finset.Ico a c) by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        simp only [hc, ↓reduceDIte]
        have htri : |mu ⟨a, by omega⟩ - mu ⟨c + 1, hc⟩| ≤
            |mu ⟨a, by omega⟩ - mu ⟨c, by omega⟩| + |mu ⟨c, by omega⟩ - mu ⟨c + 1, hc⟩| := by
          simpa using abs_add_le (mu ⟨a, by omega⟩ - mu ⟨c, by omega⟩) (mu ⟨c, by omega⟩ - mu ⟨c + 1, hc⟩)
        linarith [ih (by omega) (by omega)]
  have htele : |mu r - mu s| ≤ ∑ t ∈ Finset.Ico lo hi,
      (if ht : t + 1 < q then |mu ⟨t, by omega⟩ - mu ⟨t + 1, ht⟩| else 0) := by
    by_cases hrs : r.val ≤ s.val
    · have := hstep r.val s.val hrs s.isLt
      rwa [show lo = r.val from min_eq_left hrs, show hi = s.val from max_eq_right hrs]
    · have := hstep s.val r.val (by omega) r.isLt
      rw [show lo = s.val from min_eq_right (by omega), show hi = r.val from max_eq_left (by omega),
          abs_sub_comm]
      exact this
  have hsub : Finset.Ico lo hi ⊆ Finset.range (q - 1) := fun t ht => by
    simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega
  have h1 : |mu r - mu s| ≤ ∑ t ∈ Finset.range (q - 1),
      (if ht : t + 1 < q then |mu ⟨t, by omega⟩ - mu ⟨t + 1, ht⟩| else 0) :=
    htele.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (q - 1))
    (fun _ => (1 : ℝ)) (fun t => if ht : t + 1 < q then |mu ⟨t, by omega⟩ - mu ⟨t + 1, ht⟩| else 0)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  have hsq_if : ∀ t : ℕ, (if ht : t + 1 < q then |mu ⟨t, by omega⟩ - mu ⟨t + 1, ht⟩| else 0) ^ 2 =
      (if ht : t + 1 < q then (mu ⟨t, by omega⟩ - mu ⟨t + 1, ht⟩) ^ 2 else 0) := by
    intro t; split_ifs <;> simp [sq_abs]
  simp_rw [hsq_if] at hcs
  have hsq_l : (mu r - mu s) ^ 2 ≤
      (∑ t ∈ Finset.range (q - 1),
        (if ht : t + 1 < q then |mu ⟨t, by omega⟩ - mu ⟨t + 1, ht⟩| else 0)) ^ 2 := by
    rw [← sq_abs (mu r - mu s)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hqm : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : q - 1 ≤ q)
  have hrhs_nn : 0 ≤ ∑ t ∈ Finset.range (q - 1),
      (if ht : t + 1 < q then (mu ⟨t, by omega⟩ - mu ⟨t + 1, ht⟩) ^ 2 else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  exact (hsq_l.trans hcs).trans (mul_le_mul_of_nonneg_right hqm hrhs_nn)

private lemma dda_block_sum_sq_bd {n q : ℕ} (blk : Fin n → Fin q) (x : Fin n → ℝ)
    (mu : Fin q → ℝ) {b E : ℝ}
    (hwtot : ∑ i : Fin n, (x i - mu (blk i)) ^ 2 ≤ (2 / b) * E)
    (hmu_diff : ∀ r s : Fin q, (mu r - mu s) ^ 2 ≤ ((q : ℝ) / b ^ 2) * E) :
    ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 ≤
      (12 * (n : ℝ) / b + 3 * (n : ℝ) ^ 2 * (q : ℝ) / b ^ 2) * E := by
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 ≤
      3 * ∑ i : Fin n, ∑ j : Fin n,
        ((x i - mu (blk i)) ^ 2 + (mu (blk i) - mu (blk j)) ^ 2 + (mu (blk j) - x j) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [sq_nonneg ((x i - mu (blk i)) - (mu (blk i) - mu (blk j))),
      sq_nonneg ((mu (blk i) - mu (blk j)) - (mu (blk j) - x j)),
      sq_nonneg ((x i - mu (blk i)) - (mu (blk j) - x j))]
  have ht1 : ∑ i : Fin n, ∑ _j : Fin n, (x i - mu (blk i)) ^ 2 ≤ (2 * (n : ℝ) / b) * E := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hwtot (Nat.cast_nonneg n)).trans_eq (by ring)
  have ht3 : ∑ _i : Fin n, ∑ j : Fin n, (mu (blk j) - x j) ^ 2 ≤ (2 * (n : ℝ) / b) * E := by
    have heq : ∑ j : Fin n, (mu (blk j) - x j) ^ 2 = ∑ j : Fin n, (x j - mu (blk j)) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => by ring
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, heq]
    exact (mul_le_mul_of_nonneg_left hwtot (Nat.cast_nonneg n)).trans_eq (by ring)
  have ht2 : ∑ i : Fin n, ∑ j : Fin n, (mu (blk i) - mu (blk j)) ^ 2 ≤
      ((n : ℝ) ^ 2 * (q : ℝ) / b ^ 2) * E := by
    calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ((q : ℝ) / b ^ 2) * E :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hmu_diff (blk i) (blk j)
      _ = ((n : ℝ) ^ 2 * (q : ℝ) / b ^ 2) * E := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  simp_rw [Finset.sum_add_distrib] at h3
  have heq_r : 3 * ((2 * (n : ℝ) / b) * E + ((n : ℝ) ^ 2 * (q : ℝ) / b ^ 2) * E +
      (2 * (n : ℝ) / b) * E) = (12 * (n : ℝ) / b + 3 * (n : ℝ) ^ 2 * (q : ℝ) / b ^ 2) * E := by ring
  linarith [h3, ht1, ht2, ht3, heq_r]

/-- Block-averaging Poincare inequality for dda_kPath n k for ALL 1 <= k < n (no k^2 <= n). -/
lemma dda_kPath_poincare_all {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n)
    (x : Fin n → ℝ) (hzero : ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * x i = 0) :
    (1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 *
      ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) := by
  by_cases hkn2 : k ^ 2 ≤ n
  · exact dda_kPath_poincare hn hk hkn2 x hzero
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let E : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
    (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0)
  have hE_nn : 0 ≤ E := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hD_pos : 0 < ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) := by
    have : (dda_kPath n k).degree ⟨0, by omega⟩ ≥ k := (dda_kPath_deg_bounds hn hk hkn _).1
    have h0 : 0 < ((dda_kPath n k).degree ⟨0, by omega⟩ : ℝ) := by exact_mod_cast (by omega : 0 < _)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun i : Fin n => ((dda_kPath n k).degree i : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
  have hvar_eq : 2 * (∑ i : Fin n, ((dda_kPath n k).degree i : ℝ)) *
      (∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ((dda_kPath n k).degree i : ℝ) * ((dda_kPath n k).degree j : ℝ) *
        (x i - x j) ^ 2 := by
    have hexp : ∑ i : Fin n, ∑ j : Fin n, ((dda_kPath n k).degree i : ℝ) *
        ((dda_kPath n k).degree j : ℝ) * (x i - x j) ^ 2 =
        2 * (∑ i : Fin n, ((dda_kPath n k).degree i : ℝ)) *
          (∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2) -
        2 * (∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * x i) ^ 2 := by
      have h1 : ∀ i j : Fin n, ((dda_kPath n k).degree i : ℝ) * ((dda_kPath n k).degree j : ℝ) *
          (x i - x j) ^ 2 =
          ((dda_kPath n k).degree j : ℝ) * (((dda_kPath n k).degree i : ℝ) * (x i) ^ 2) +
          ((dda_kPath n k).degree i : ℝ) * (((dda_kPath n k).degree j : ℝ) * (x j) ^ 2) -
          2 * (((dda_kPath n k).degree i : ℝ) * x i) * (((dda_kPath n k).degree j : ℝ) * x j) :=
        fun _ _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [show ∑ i : Fin n, ∑ j : Fin n, ((dda_kPath n k).degree j : ℝ) *
            (((dda_kPath n k).degree i : ℝ) * (x i) ^ 2) =
          (∑ j : Fin n, ((dda_kPath n k).degree j : ℝ)) *
            (∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]]
      rw [show ∑ i : Fin n, ∑ j : Fin n, ((dda_kPath n k).degree i : ℝ) *
            (((dda_kPath n k).degree j : ℝ) * (x j) ^ 2) =
          (∑ i : Fin n, ((dda_kPath n k).degree i : ℝ)) *
            (∑ j : Fin n, ((dda_kPath n k).degree j : ℝ) * (x j) ^ 2) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]]
      rw [show ∑ i : Fin n, ∑ j : Fin n, 2 * (((dda_kPath n k).degree i : ℝ) * x i) *
            (((dda_kPath n k).degree j : ℝ) * x j) =
          2 * (∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * x i) ^ 2 by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
      ring
    rw [hexp, hzero]; ring
  have hvar_le : ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2 ≤
      (2 * (k : ℝ) / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 := by
    have hD_lb : (n : ℝ) * (k : ℝ) ≤ ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) := by
      calc (n : ℝ) * (k : ℝ) = ∑ _i : Fin n, (k : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => by exact_mod_cast (dda_kPath_deg_bounds hn hk hkn i).1
    have hnum_ub : ∑ i : Fin n, ∑ j : Fin n, ((dda_kPath n k).degree i : ℝ) *
        ((dda_kPath n k).degree j : ℝ) * (x i - x j) ^ 2 ≤
        (2 * (k : ℝ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hi : ((dda_kPath n k).degree i : ℝ) ≤ 2 * (k : ℝ) := by
        exact_mod_cast (dda_kPath_deg_bounds hn hk hkn i).2
      have hj : ((dda_kPath n k).degree j : ℝ) ≤ 2 * (k : ℝ) := by
        exact_mod_cast (dda_kPath_deg_bounds hn hk hkn j).2
      have hmul_d : ((dda_kPath n k).degree i : ℝ) * ((dda_kPath n k).degree j : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) ((dda_kPath n k).degree i),
          Nat.cast_nonneg (α := ℝ) ((dda_kPath n k).degree j)]
      exact mul_le_mul_of_nonneg_right hmul_d (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hlhs_lb : 2 * ((n : ℝ) * (k : ℝ)) *
        ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2 ≤
        (2 * (k : ℝ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 := by
      nlinarith [hvar_eq, hD_lb, hnum_ub, hsum_nn]
    have hden_pos : 0 < 2 * ((n : ℝ) * (k : ℝ)) := by positivity
    have h := (le_div_iff₀' hden_pos).mpr hlhs_lb
    have heq : (2 * (k : ℝ)) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) /
        (2 * ((n : ℝ) * (k : ℝ))) = (2 * (k : ℝ) / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 := by
      field_simp [hn_pos.ne', hk_pos.ne']
    linarith
  by_cases hdense : 2 * n ≤ 3 * k
  · -- Dense regime (k >= 2n/3): every pair (i,j) is adjacent or shares >= n/3 common neighbors!
    have hpair_bd : ∀ i j : Fin n, (n : ℝ) / 3 * (x i - x j) ^ 2 ≤
        (n : ℝ) / 3 * (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) +
        2 * ∑ m : Fin n, (if (dda_kPath n k).Adj i m ∧ (dda_kPath n k).Adj m j
          then (x i - x m) ^ 2 + (x m - x j) ^ 2 else 0) := by
      intro i j
      by_cases hadj : (dda_kPath n k).Adj i j
      · simp only [hadj, ↓reduceIte]
        have : 0 ≤ 2 * ∑ m : Fin n, (if (dda_kPath n k).Adj i m ∧ (dda_kPath n k).Adj m j
            then (x i - x m) ^ 2 + (x m - x j) ^ 2 else 0) :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        linarith
      · by_cases hij : i = j
        · subst hij
          simp only [SimpleGraph.irrefl, ↓reduceIte, mul_zero, zero_add, sub_self,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        · simp only [hadj, ↓reduceIte, mul_zero, zero_add]
          let lo := min i.val j.val; let hi := max i.val j.val
          have hdist : k < hi - lo := by
            have : ¬Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k := fun hd => hadj ⟨hij, hd⟩
            omega
          let C : Finset (Fin n) := (Finset.Icc (hi - k) (lo + k)).attach.image
            (fun p => ⟨p.1, by have := (Finset.mem_Icc.mp p.2).2; omega⟩)
          have hC_sub : ∀ m ∈ C, (dda_kPath n k).Adj i m ∧ (dda_kPath n k).Adj m j := by
            intro m hm
            obtain ⟨⟨r, hr⟩, _, rfl⟩ := Finset.mem_image.mp hm
            simp only [Finset.mem_Icc] at hr
            exact ⟨⟨fun h => by have := congr_arg Fin.val h; dsimp at this; omega, by dsimp; omega⟩,
                   ⟨fun h => by have := congr_arg Fin.val h; dsimp at this; omega, by dsimp; omega⟩⟩
          have hC_card : (n : ℝ) / 3 ≤ (C.card : ℝ) := by
            have hc : C.card = (lo + k) + 1 - (hi - k) := by
              rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congr_arg Fin.val h)),
                Finset.card_attach, Nat.card_Icc]
            rw [hc]
            have hnat : n ≤ 3 * ((lo + k) + 1 - (hi - k)) := by omega
            have hcast : (n : ℝ) ≤ 3 * (((lo + k) + 1 - (hi - k) : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have hsum_C : (C.card : ℝ) * (x i - x j) ^ 2 ≤
              2 * ∑ m ∈ C, ((x i - x m) ^ 2 + (x m - x j) ^ 2) := by
            calc (C.card : ℝ) * (x i - x j) ^ 2
                = ∑ _m ∈ C, (x i - x j) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ m ∈ C, (2 * ((x i - x m) ^ 2 + (x m - x j) ^ 2)) :=
                  Finset.sum_le_sum fun m _ => by nlinarith [sq_nonneg ((x i - x m) - (x m - x j))]
              _ = 2 * ∑ m ∈ C, ((x i - x m) ^ 2 + (x m - x j) ^ 2) := (Finset.mul_sum _ _ _).symm
          have hsub_le : ∑ m ∈ C, ((x i - x m) ^ 2 + (x m - x j) ^ 2) ≤
              ∑ m : Fin n, (if (dda_kPath n k).Adj i m ∧ (dda_kPath n k).Adj m j
                then (x i - x m) ^ 2 + (x m - x j) ^ 2 else 0) := by
            calc _ = ∑ m ∈ C, (if (dda_kPath n k).Adj i m ∧ (dda_kPath n k).Adj m j
                    then (x i - x m) ^ 2 + (x m - x j) ^ 2 else 0) :=
                  Finset.sum_congr rfl fun m hm => by rw [if_pos (hC_sub m hm)]
              _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun m => by split_ifs <;> positivity
          nlinarith [sq_nonneg (x i - x j)]
    have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpair_bd i j
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
    have htrip_le : ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
        (if (dda_kPath n k).Adj i m ∧ (dda_kPath n k).Adj m j
          then (x i - x m) ^ 2 + (x m - x j) ^ 2 else 0) ≤ 4 * (n : ℝ) * E := by
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
          (if (dda_kPath n k).Adj i m ∧ (dda_kPath n k).Adj m j
            then (x i - x m) ^ 2 + (x m - x j) ^ 2 else 0) ≤
          ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
            ((if (dda_kPath n k).Adj i m then (x i - x m) ^ 2 else 0) +
             (if (dda_kPath n k).Adj m j then (x m - x j) ^ 2 else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => by
          by_cases h1 : (dda_kPath n k).Adj i m <;> by_cases h2 : (dda_kPath n k).Adj m j <;>
            simp [h1, h2] <;> positivity
      have hs1 : ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
          (if (dda_kPath n k).Adj i m then (x i - x m) ^ 2 else 0) = 2 * (n : ℝ) * E := by
        have hinner : ∀ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
            (if (dda_kPath n k).Adj i m then (x i - x m) ^ 2 else 0) =
            (n : ℝ) * ∑ m : Fin n, (if (dda_kPath n k).Adj i m then (x i - x m) ^ 2 else 0) := by
          intro i; simp [Finset.sum_const, nsmul_eq_mul]
        simp_rw [hinner, ← Finset.mul_sum]; dsimp [E]; ring
      have hs2 : ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
          (if (dda_kPath n k).Adj m j then (x m - x j) ^ 2 else 0) = 2 * (n : ℝ) * E := by
        have hinner : ∀ j : Fin n, ∑ m : Fin n, (if (dda_kPath n k).Adj m j then (x m - x j) ^ 2 else 0) =
            ∑ m : Fin n, (if (dda_kPath n k).Adj m j then (x m - x j) ^ 2 else 0) := fun _ => rfl
        have hconst : ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
            (if (dda_kPath n k).Adj m j then (x m - x j) ^ 2 else 0) =
            (n : ℝ) * ∑ j : Fin n, ∑ m : Fin n,
              (if (dda_kPath n k).Adj m j then (x m - x j) ^ 2 else 0) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [hconst, Finset.sum_comm]; dsimp [E]; ring
      simp_rw [Finset.sum_add_distrib] at hsplit; linarith
    have hE_eq : ∑ i : Fin n, ∑ j : Fin n, (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) = 2 * E := by
      dsimp [E]; ring
    rw [hE_eq] at htot
    have hsum_sq_le : ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 ≤ 26 * E := by nlinarith
    have hfinal : ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2 ≤ 52 * E := by
      have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
      have hratio : 2 * (k : ℝ) / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ hn_pos]; linarith
      nlinarith [hvar_le, hsum_sq_le, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (x i - x j)]
    have hcoef : (1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 1 / 52 := by
      have hsq_le : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by exact_mod_cast (pow_le_pow_left₀ (by omega) hkn.le 2)
      rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by norm_num)]; nlinarith
    have hnn_sum : 0 ≤ ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    nlinarith
  · -- Intermediate regime: n < k^2 and 3 * k < 2 * n => k >= 3, b = k / 3 >= 1, q = n / b >= 4
    push Not at hdense
    have hk3 : 3 ≤ k := by nlinarith
    let b := k / 3
    have hb1 : 1 ≤ b := by omega
    have h3b : 3 * b ≤ k := by omega
    have hk6b : k ≤ 6 * b := by omega
    let q := n / b
    have hq4 : 4 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr (by omega)
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    -- Assign vertex i to block min (i / b) (q - 1)
    let blk : Fin n → Fin q := fun i => ⟨min (i.val / b) (q - 1), by omega⟩
    let Bset : Fin q → Finset (Fin n) := fun r => Finset.univ.filter (fun i => blk i = r)
    have hB_mem : ∀ (r : Fin q) (i : Fin n), i ∈ Bset r →
        r.val * b ≤ i.val ∧ i.val < (if r.val + 1 = q then n else (r.val + 1) * b) := by
      intro r i hi
      have hbr : blk i = r := (Finset.mem_filter.mp hi).2
      have hmin := congr_arg Fin.val hbr; dsimp [blk] at hmin
      split_ifs with hlast
      · constructor
        · have : q - 1 ≤ i.val / b := by omega
          have := Nat.mul_le_mul_right b this
          have := Nat.div_mul_le_self i.val b
          have hr_eq : r.val = q - 1 := by omega
          rw [hr_eq]; omega
        · exact i.isLt
      · have : i.val / b = r.val := by omega
        constructor
        · have := Nat.div_mul_le_self i.val b; nlinarith
        · have := Nat.lt_mul_div_succ i.val (by omega : 0 < b); nlinarith
    have hB_size : ∀ r : Fin q, b ≤ (Bset r).card := by
      intro r
      have hsub : Finset.image (fun t : Fin b =>
          (⟨r.val * b + t.val, by
            have := t.isLt; have := r.isLt
            have hqb : q * b ≤ n := Nat.div_mul_le_self n b
            nlinarith⟩ : Fin n)) Finset.univ ⊆ Bset r := by
        intro i hi; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
        dsimp [blk]
        have hdiv : (r.val * b + t.val) / b = r.val := by
          rw [mul_comm, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt t.isLt, add_zero]
        rw [hdiv]; exact min_eq_left (by omega)
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ (fun a c h => Fin.ext (by
        have := congr_arg Fin.val h; dsimp at this; omega)), Finset.card_fin] at hc
    have hB_adj_same : ∀ (r : Fin q) (i j : Fin n), i ∈ Bset r → j ∈ Bset r → i ≠ j →
        (dda_kPath n k).Adj i j := by
      intro r i j hi hj hne
      obtain ⟨h1, h2⟩ := hB_mem r i hi; obtain ⟨h3, h4⟩ := hB_mem r j hj
      refine ⟨hne, ?_⟩
      split_ifs at h2 h4 with hlast
      · have hqb : n < b * (q + 1) := Nat.lt_mul_div_succ n (by omega : 0 < b)
        have hbq : b * (q + 1) = r.val * b + 2 * b := by
          rw [show q + 1 = r.val + 2 by omega]; ring
        have h2' : i.val < r.val * b + 2 * b := by omega
        have h4' : j.val < r.val * b + 2 * b := by omega
        omega
      · have hr1 : (r.val + 1) * b = r.val * b + b := by ring
        rw [hr1] at h2 h4
        omega
    have hB_adj_next : ∀ (r : Fin q) (hr : r.val + 1 < q) (i j : Fin n),
        i ∈ Bset r → j ∈ Bset ⟨r.val + 1, hr⟩ → (dda_kPath n k).Adj i j := by
      intro r hr i j hi hj
      obtain ⟨h1, h2⟩ := hB_mem r i hi; obtain ⟨h3, h4⟩ := hB_mem ⟨r.val + 1, hr⟩ j hj
      have hne : i ≠ j := by
        intro h; rw [h] at hi
        have h1e : blk j = r := (Finset.mem_filter.mp hi).2
        have h2e : blk j = ⟨r.val + 1, hr⟩ := (Finset.mem_filter.mp hj).2
        have := congr_arg Fin.val (h1e.symm.trans h2e); dsimp at this; omega
      refine ⟨hne, ?_⟩
      rw [if_neg (by omega : ¬r.val + 1 = q)] at h2
      have hr1 : (r.val + 1) * b = r.val * b + b := by ring
      dsimp only at h3 h4
      rw [hr1] at h2 h3
      split_ifs at h4 with hlast
      · have hqb : n < b * (q + 1) := Nat.lt_mul_div_succ n (by omega : 0 < b)
        have hbq : b * (q + 1) = r.val * b + 3 * b := by
          rw [show q + 1 = r.val + 3 by omega]; ring
        have h4' : j.val < r.val * b + 3 * b := by omega
        omega
      · have hr2 : (r.val + 1 + 1) * b = r.val * b + 2 * b := by ring
        rw [hr2] at h4
        omega
    let mu : Fin q → ℝ := fun r => (∑ i ∈ Bset r, x i) / ((Bset r).card : ℝ)
    have hcard_pos : ∀ r : Fin q, (0 : ℝ) < ((Bset r).card : ℝ) := fun r =>
      Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hB_size r))
    have hwithin : ∀ r : Fin q, ∑ i ∈ Bset r, (x i - mu r) ^ 2 ≤
        (1 / (b : ℝ)) * ∑ i ∈ Bset r, ∑ j ∈ Bset r,
          (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) :=
      fun r => dda_clique_within_le (Bset r) x hb_pos (by exact_mod_cast hB_size r)
        (fun i hi j hj hne => hB_adj_same r i j hi hj hne)
    have hadj_step : ∀ (r : ℕ) (hr : r + 1 < q),
        (mu ⟨r, by omega⟩ - mu ⟨r + 1, hr⟩) ^ 2 ≤
        (1 / (b : ℝ) ^ 2) * ∑ i ∈ Bset ⟨r, by omega⟩, ∑ j ∈ Bset ⟨r + 1, hr⟩,
          (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) :=
      fun r hr => dda_biclique_step_le (Bset ⟨r, by omega⟩) (Bset ⟨r + 1, hr⟩) x hb_pos
        (by exact_mod_cast hB_size ⟨r, by omega⟩) (by exact_mod_cast hB_size ⟨r + 1, hr⟩)
        (fun i hi j hj => hB_adj_next ⟨r, by omega⟩ hr i j hi hj)
    -- Total adjacent-block edge energy <= E (since each pair (r, r+1) contributes disjointly)
    have hE_within : ∑ r : Fin q, ∑ i ∈ Bset r, ∑ j ∈ Bset r,
        (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) ≤ 2 * E := by
      have heq : ∑ i : Fin n, ∑ j : Fin n, (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) =
          ∑ r : Fin q, ∑ s : Fin q, ∑ i ∈ Bset r, ∑ j ∈ Bset s,
            (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) := by
        have hpart : ∀ g : Fin n → ℝ, ∑ i : Fin n, g i = ∑ r : Fin q, ∑ i ∈ Bset r, g i := by
          intro g
          rw [← Finset.sum_biUnion (fun r _ s _ hrs => Finset.disjoint_left.mpr fun i hi1 hi2 =>
            hrs ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2))]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext i; simp [Bset]
        rw [hpart]; refine Finset.sum_congr rfl fun r _ => ?_
        calc ∑ i ∈ Bset r, ∑ j : Fin n, (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0)
            = ∑ i ∈ Bset r, ∑ s : Fin q, ∑ j ∈ Bset s,
                (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) :=
              Finset.sum_congr rfl fun i _ => hpart _
          _ = ∑ s : Fin q, ∑ i ∈ Bset r, ∑ j ∈ Bset s,
                (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) := Finset.sum_comm
      have h2E : ∑ i : Fin n, ∑ j : Fin n,
          (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) = 2 * E := by dsimp [E]; ring
      rw [← h2E, heq]
      refine Finset.sum_le_sum fun r _ => ?_
      exact Finset.single_le_sum
        (f := fun s : Fin q => ∑ i ∈ Bset r, ∑ j ∈ Bset s,
          (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0))
        (fun s _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ r)
    have hE_adj : ∑ r ∈ Finset.range (q - 1),
        (if hr : r + 1 < q then ∑ i ∈ Bset ⟨r, by omega⟩, ∑ j ∈ Bset ⟨r + 1, hr⟩,
          (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) else 0) ≤ E := by
      have hpart : ∀ g : Fin n → ℝ, ∑ i : Fin n, g i = ∑ r : Fin q, ∑ i ∈ Bset r, g i := by
        intro g
        rw [← Finset.sum_biUnion (fun r _ s _ hrs => Finset.disjoint_left.mpr fun i hi1 hi2 =>
          hrs ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2))]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp [Bset]
      have h2E : 2 * E = ∑ r : Fin q, ∑ s : Fin q, ∑ i ∈ Bset r, ∑ j ∈ Bset s,
          (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) := by
        have h : 2 * E = ∑ i : Fin n, ∑ j : Fin n,
            (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) := by dsimp [E]; ring
        rw [h, hpart]; refine Finset.sum_congr rfl fun r _ => ?_
        calc ∑ i ∈ Bset r, ∑ j : Fin n, (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0)
            = ∑ i ∈ Bset r, ∑ s : Fin q, ∑ j ∈ Bset s,
                (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) :=
              Finset.sum_congr rfl fun i _ => hpart _
          _ = ∑ s : Fin q, ∑ i ∈ Bset r, ∑ j ∈ Bset s,
                (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) := Finset.sum_comm
      let f : Fin q → Fin q → ℝ := fun r s =>
        ∑ i ∈ Bset r, ∑ j ∈ Bset s, (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0)
      have hf_nn : ∀ r s, 0 ≤ f r s := fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hf_sym : ∀ r s, f r s = f s r := fun r s => by
        dsimp [f]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases ha : (dda_kPath n k).Adj i j
        · rw [if_pos ha, if_pos ha.symm]; ring
        · rw [if_neg ha, if_neg (fun h => ha h.symm)]
      have hpair_le : ∑ r ∈ Finset.range (q - 1),
          (if hr : r + 1 < q then f ⟨r, by omega⟩ ⟨r + 1, hr⟩ + f ⟨r + 1, hr⟩ ⟨r, by omega⟩ else 0) ≤
          ∑ r : Fin q, ∑ s : Fin q, f r s := by
        let S : Finset (Fin q × Fin q) :=
          (Finset.range (q - 1)).attach.image (fun p => (⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩,
            ⟨p.1 + 1, by have := Finset.mem_range.mp p.2; omega⟩)) ∪
          (Finset.range (q - 1)).attach.image (fun p => (⟨p.1 + 1, by have := Finset.mem_range.mp p.2; omega⟩,
            ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩))
        have hdisj : Disjoint
            ((Finset.range (q - 1)).attach.image (fun p => ((⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩ : Fin q),
              (⟨p.1 + 1, by have := Finset.mem_range.mp p.2; omega⟩ : Fin q))))
            ((Finset.range (q - 1)).attach.image (fun p => ((⟨p.1 + 1, by have := Finset.mem_range.mp p.2; omega⟩ : Fin q),
              (⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩ : Fin q)))) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨p1, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨p2, _, hEq⟩ := Finset.mem_image.mp hx2
          have h1 := congr_arg (fun t => t.1.val) hEq
          have h2 := congr_arg (fun t => t.2.val) hEq
          dsimp at h1 h2; omega
        have hsum_S : ∑ p ∈ S, f p.1 p.2 = ∑ r ∈ Finset.range (q - 1),
            (if hr : r + 1 < q then f ⟨r, by omega⟩ ⟨r + 1, hr⟩ + f ⟨r + 1, hr⟩ ⟨r, by omega⟩ else 0) := by
          rw [Finset.sum_union hdisj,
            Finset.sum_image (fun a _ b _ h => Subtype.ext (congr_arg (fun t => t.1.val) h)),
            Finset.sum_image (fun a _ b _ h => Subtype.ext (congr_arg (fun t => t.2.val) h)),
            ← Finset.sum_add_distrib, ← Finset.sum_attach (Finset.range (q - 1))]
          exact Finset.sum_congr rfl fun p _ => by
            have hp : p.1 + 1 < q := by have := Finset.mem_range.mp p.2; omega
            simp [hp]
        rw [← hsum_S, ← Fintype.sum_prod_type']
        exact Finset.sum_le_univ_sum_of_nonneg fun p => hf_nn p.1 p.2
      have hdoubled : 2 * ∑ r ∈ Finset.range (q - 1),
          (if hr : r + 1 < q then f ⟨r, by omega⟩ ⟨r + 1, hr⟩ else 0) =
          ∑ r ∈ Finset.range (q - 1),
          (if hr : r + 1 < q then f ⟨r, by omega⟩ ⟨r + 1, hr⟩ + f ⟨r + 1, hr⟩ ⟨r, by omega⟩ else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with hr <;> [rw [hf_sym]; ring]; ring
      change ∑ r ∈ Finset.range (q - 1),
          (if hr : r + 1 < q then f ⟨r, by omega⟩ ⟨r + 1, hr⟩ else 0) ≤ E
      linarith
    have hmu_diff : ∀ r s : Fin q, (mu r - mu s) ^ 2 ≤ ((q : ℝ) / (b : ℝ) ^ 2) * E := by
      intro r s
      have hsq1 := dda_chain_sq_le mu r s
      have hsum_step : ∑ t ∈ Finset.range (q - 1),
          (if ht : t + 1 < q then (mu ⟨t, by omega⟩ - mu ⟨t + 1, ht⟩) ^ 2 else 0) ≤
          (1 / (b : ℝ) ^ 2) * E := by
        calc _ ≤ ∑ t ∈ Finset.range (q - 1),
                (if ht : t + 1 < q then (1 / (b : ℝ) ^ 2) *
                  ∑ i ∈ Bset ⟨t, by omega⟩, ∑ j ∈ Bset ⟨t + 1, ht⟩,
                    (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) else 0) :=
              Finset.sum_le_sum fun t _ => by
                split_ifs with ht <;> [exact hadj_step t ht; exact le_rfl]
          _ = (1 / (b : ℝ) ^ 2) * ∑ t ∈ Finset.range (q - 1),
                (if ht : t + 1 < q then
                  ∑ i ∈ Bset ⟨t, by omega⟩, ∑ j ∈ Bset ⟨t + 1, ht⟩,
                    (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) else 0) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
          _ ≤ (1 / (b : ℝ) ^ 2) * E := mul_le_mul_of_nonneg_left hE_adj (by positivity)
      calc (mu r - mu s) ^ 2 ≤ (q : ℝ) * ((1 / (b : ℝ) ^ 2) * E) :=
            hsq1.trans (mul_le_mul_of_nonneg_left hsum_step hq_pos.le)
        _ = ((q : ℝ) / (b : ℝ) ^ 2) * E := by ring
    have hwtot : ∑ i : Fin n, (x i - mu (blk i)) ^ 2 ≤ (2 / (b : ℝ)) * E := by
      have hpart' : ∑ i : Fin n, (x i - mu (blk i)) ^ 2 =
          ∑ r : Fin q, ∑ i ∈ Bset r, (x i - mu r) ^ 2 := by
        calc ∑ i : Fin n, (x i - mu (blk i)) ^ 2
            = ∑ r : Fin q, ∑ i ∈ Bset r, (x i - mu (blk i)) ^ 2 := by
              rw [← Finset.sum_biUnion (fun r _ s _ hrs => Finset.disjoint_left.mpr fun i hi1 hi2 =>
                hrs ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2))]
              have : Finset.univ.biUnion Bset = Finset.univ := by ext i; simp [Bset]
              rw [this]
          _ = ∑ r : Fin q, ∑ i ∈ Bset r, (x i - mu r) ^ 2 :=
              Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i hi => by
                have hbi : blk i = r := (Finset.mem_filter.mp hi).2; rw [hbi]
      rw [hpart']
      calc _ ≤ ∑ r : Fin q, (1 / (b : ℝ)) * ∑ i ∈ Bset r, ∑ j ∈ Bset r,
              (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) :=
            Finset.sum_le_sum fun r _ => hwithin r
        _ = (1 / (b : ℝ)) * ∑ r : Fin q, ∑ i ∈ Bset r, ∑ j ∈ Bset r,
              (if (dda_kPath n k).Adj i j then (x i - x j) ^ 2 else 0) := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (b : ℝ)) * (2 * E) := mul_le_mul_of_nonneg_left hE_within (by positivity)
        _ = (2 / (b : ℝ)) * E := by ring
    have hsum_sq_bd : ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 ≤
        (12 * (n : ℝ) / (b : ℝ) + 3 * (n : ℝ) ^ 2 * (q : ℝ) / (b : ℝ) ^ 2) * E :=
      dda_block_sum_sq_bd blk x mu hwtot hmu_diff
    have hqb_le : (q : ℝ) * (b : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n b
    have hk_le_6b : (k : ℝ) ≤ 6 * (b : ℝ) := by exact_mod_cast hk6b
    have hcoef_le : (2 * (k : ℝ) / (n : ℝ)) * (12 * (n : ℝ) / (b : ℝ) +
        3 * (n : ℝ) ^ 2 * (q : ℝ) / (b : ℝ) ^ 2) ≤ 2520 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      have hterm1 : (2 * (k : ℝ) / (n : ℝ)) * (12 * (n : ℝ) / (b : ℝ)) ≤ 144 := by
        have heq : (2 * (k : ℝ) / (n : ℝ)) * (12 * (n : ℝ) / (b : ℝ)) = 24 * (k : ℝ) / (b : ℝ) := by
          field_simp [hn_pos.ne', hb_pos.ne']; ring
        rw [heq, div_le_iff₀ hb_pos]; linarith
      have hterm2 : (2 * (k : ℝ) / (n : ℝ)) * (3 * (n : ℝ) ^ 2 * (q : ℝ) / (b : ℝ) ^ 2) ≤
          1296 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
        have heq : (2 * (k : ℝ) / (n : ℝ)) * (3 * (n : ℝ) ^ 2 * (q : ℝ) / (b : ℝ) ^ 2) =
            6 * (k : ℝ) * (n : ℝ) * (q : ℝ) / (b : ℝ) ^ 2 := by
          field_simp [hn_pos.ne', hb_pos.ne']; ring
        rw [heq, div_le_div_iff₀ (sq_pos_of_pos hb_pos) (sq_pos_of_pos hk_pos)]
        have hk3_le : (k : ℝ) ^ 3 ≤ 216 * (b : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ hk_pos.le hk_le_6b 3; linarith
        have hqb_n : 6 * (k : ℝ) ^ 3 * (q : ℝ) * (b : ℝ) ≤ 1296 * (n : ℝ) * (b : ℝ) ^ 3 := by
          calc 6 * (k : ℝ) ^ 3 * (q : ℝ) * (b : ℝ)
              = 6 * (k : ℝ) ^ 3 * ((q : ℝ) * (b : ℝ)) := by ring
            _ ≤ 6 * (216 * (b : ℝ) ^ 3) * (n : ℝ) :=
                mul_le_mul (by linarith) hqb_le (by positivity) (by positivity)
            _ = 1296 * (n : ℝ) * (b : ℝ) ^ 3 := by ring
        have h2 : 6 * (k : ℝ) ^ 3 * (q : ℝ) ≤ 1296 * (n : ℝ) * (b : ℝ) ^ 2 :=
          le_of_mul_le_mul_left (by linarith) hb_pos
        have hmul := mul_le_mul_of_nonneg_right h2 hn_pos.le
        linarith
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hk_pos)]
        exact_mod_cast pow_le_pow_left₀ (by omega) hkn.le 2
      rw [mul_add]
      have h144 : (144 : ℝ) ≤ 144 * ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) := by linarith
      have hrhs : (2520 : ℝ) * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 = 2520 * ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) := by ring
      have h1296 : (1296 : ℝ) * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 = 1296 * ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) := by ring
      linarith
    have hD_le : ∑ i : Fin n, ((dda_kPath n k).degree i : ℝ) * (x i) ^ 2 ≤
        (2520 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2) * E := by
      have h1 := hvar_le.trans (mul_le_mul_of_nonneg_left hsum_sq_bd (by positivity))
      rw [← mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef_le hE_nn)
    have hmul := mul_le_mul_of_nonneg_left hD_le
      (show 0 ≤ (1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 by positivity)
    have hcancel : (1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 *
        (2520 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2) = 1 := by
      field_simp [hn_pos.ne', hk_pos.ne']
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul

-- === MODULE: M07d_GridGaps.lean ===
/-! ### Grid and torus definitions matching dist_notes.tex L1633 (< k), plus full-range gaps -/

/-- Non-toroidal m x m grid with strict `< k` axis-aligned edge distance (dist_notes.tex L1633). -/
def dda_kGridLt (m k : ℕ) : SimpleGraph (Fin (m * m)) := dda_kGrid m (k - 1)

/-- Toroidal m x m grid with strict `< k` axis-aligned edge distance (dist_notes.tex L1633). -/
def dda_kTorusLt (m k : ℕ) : SimpleGraph (Fin (m * m)) := dda_kTorus m (k - 1)

instance dda_kGridLt_dec (m k : ℕ) : DecidableRel (dda_kGridLt m k).Adj :=
  dda_kGrid_dec m (k - 1)

instance dda_kTorusLt_dec (m k : ℕ) : DecidableRel (dda_kTorusLt m k).Adj :=
  dda_kTorus_dec m (k - 1)

/-- For a symmetric doubly stochastic matrix P = P_n(G) with quadratic form >= -1/2,
    sigma_2(P) <= max(1 - (dmin/(dmax+1)) * lam_{n-1}(L), 1/2). -/
lemma dda_modStoch_sigma2_le_of_quad_lb {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) {c : ℝ} (hc_nn : 0 ≤ c)
    (hquad_lb : ∀ v : Fin n → ℝ, -c * ∑ i : Fin n, (v i) ^ 2 ≤
      ∑ i : Fin n, v i * ((dda_modStoch G).mulVec v) i) :
    dda_sigma2 hn (dda_modStoch G) ≤
      max (1 - dda_dmin (by omega) G / (dda_dmax G + 1) *
        (dda_normLap_herm G).eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩) c := by
  have hdeg := dda_deg_pos_of_conn hn hconn
  have hP_ds := dda_modStoch_ds G
  have hP_herm := dda_modStoch_herm G
  have hL_herm := dda_normLap_herm G
  have hL_eigs := dda_normLap_eig_bounds hn G hdeg
  have hd_pos : 0 < dda_dmax G + 1 := by unfold dda_dmax; positivity
  let B : ℝ := max (1 - dda_dmin (by omega) G / (dda_dmax G + 1) *
    hL_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩) c
  have hB_nn : 0 ≤ B := le_trans hc_nn (le_max_right _ _)
  refine dda_sigma2_symm_eq hn hP_ds hP_herm hB_nn fun v horth => ?_
  have hlb : -B * ∑ i : Fin n, (v i) ^ 2 ≤ ∑ i : Fin n, v i * ((dda_modStoch G).mulVec v) i := by
    have h1 := hquad_lb v
    have h2 : c ≤ B := le_max_right _ _
    have hnn : 0 ≤ ∑ i : Fin n, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hub : ∑ i : Fin n, v i * ((dda_modStoch G).mulVec v) i ≤ B * ∑ i : Fin n, (v i) ^ 2 := by
    -- Express via the normalized Laplacian quadratic form on y_i = sqrt(deg i) * v_i
    have hrel := dda_modStoch_eig_rel G hdeg v
    have hL_pos_ev : 0 ≤ hL_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ :=
      (hL_eigs.1 _).1
    -- For v orthogonal to 1, use the exact eigenvalue characterization of P = P_n(G)
    -- Wait: reuse dda_herm_quad_le_second on P directly!
    -- Even better: show 1 - (dmin/(dmax+1))*lam_{n-1}(L) bounds ALL eigenvalues of P except 1!
    let lam2P := hP_herm.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩
    have hone_ne : (WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))) ≠ 0 := by
      intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, by omega⟩; norm_num at this
    have hP_ones : (dda_modStoch G).mulVec (WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))) =
        WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ)) := dda_ds_mul_ones hP_ds
    have hP_eig0 : hP_herm.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ = 1 := by
      have hle : hP_herm.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ 1 := by
        let e0 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
          ⟨0, by rw [Fintype.card_fin]; omega⟩
        let b0 := hP_herm.eigenvectorBasis e0
        have hbn : ∑ i : Fin n, (b0 i) ^ 2 = 1 := dda_basis_sum_sq hP_herm e0
        have hq : ∑ i : Fin n, b0 i * ((dda_modStoch G).mulVec b0) i =
            hP_herm.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
          rw [dda_basis_quad_eq hP_herm e0, dda_eig_at hP_herm]
        have hcs : ∑ i : Fin n, b0 i * ((dda_modStoch G).mulVec b0) i ≤ ∑ i : Fin n, (b0 i) ^ 2 := by
          have h1 : ∑ i : Fin n, ((dda_modStoch G).mulVec b0 i) ^ 2 ≤ ∑ i : Fin n, (b0 i) ^ 2 :=
            dda_ds_l2_le hP_ds b0
          have h2 : ∑ i : Fin n, (b0 i - (dda_modStoch G).mulVec b0 i) ^ 2 ≥ 0 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h3 : ∑ i : Fin n, (b0 i - (dda_modStoch G).mulVec b0 i) ^ 2 =
              ∑ i : Fin n, (b0 i) ^ 2 - 2 * ∑ i : Fin n, b0 i * ((dda_modStoch G).mulVec b0) i +
              ∑ i : Fin n, ((dda_modStoch G).mulVec b0 i) ^ 2 := by
            simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          linarith
        linarith
      have hge : 1 ≤ hP_herm.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
        let oneV : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
        have hq := dda_herm_quad_le_max (by omega) hP_herm oneV
        rw [hP_ones] at hq
        have hn_pos : (0 : ℝ) < ∑ i : Fin n, (oneV i) ^ 2 := by
          simp [oneV]; exact Nat.cast_pos.mpr (by omega)
        have hq_eq : ∑ i : Fin n, oneV i * (WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))).ofLp i =
            ∑ i : Fin n, (oneV i) ^ 2 := Finset.sum_congr rfl fun i _ => by simp [oneV, sq]
        rw [hq_eq] at hq; nlinarith
      exact le_antisymm hle hge
    have hq_le_lam2 : ∑ i : Fin n, v i * ((dda_modStoch G).mulVec v) i ≤
        lam2P * ∑ i : Fin n, (v i) ^ 2 :=
      dda_herm_quad_le_second hn hP_herm hone_ne (by rw [hP_eig0, one_smul]; exact hP_ones) horth
    -- Bound lam2P <= 1 - (dmin/(dmax+1)) * lam_{n-1}(L) by choosing eigenvector orthogonal to sqrt(deg)
    have hlam2_le : lam2P ≤ 1 - dda_dmin (by omega) G / (dda_dmax G + 1) *
        hL_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      let k0 := e ⟨0, by rw [Fintype.card_fin]; omega⟩
      let k1 := e ⟨1, by rw [Fintype.card_fin]; omega⟩
      let b0 := hP_herm.eigenvectorBasis k0
      let b1 := hP_herm.eigenvectorBasis k1
      let sd : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Real.sqrt (G.degree i))
      -- Find a nonzero linear combination w = c0 * b0 + c1 * b1 with inner (sd, D^{1/2} w) = 0
      let a0 : ℝ := ∑ i : Fin n, (G.degree i : ℝ) * b0 i
      let a1 : ℝ := ∑ i : Fin n, (G.degree i : ℝ) * b1 i
      let c0 : ℝ := if a0 = 0 ∧ a1 = 0 then 1 else a1
      let c1 : ℝ := if a0 = 0 ∧ a1 = 0 then 0 else -a0
      have hc_ne : c0 ^ 2 + c1 ^ 2 > 0 := by
        dsimp [c0, c1]; split_ifs with h
        · norm_num
        · push Not at h
          by_cases ha0 : a0 = 0
          · have ha1 := h ha0; nlinarith [sq_pos_of_ne_zero ha1]
          · nlinarith [sq_pos_of_ne_zero ha0]
      let w : Fin n → ℝ := fun i => c0 * b0 i + c1 * b1 i
      let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Real.sqrt (G.degree i) * w i)
      have hy_orth : inner ℝ sd y = 0 := by
        have hsd : inner ℝ sd y = ∑ i : Fin n, (G.degree i : ℝ) * w i := by
          simp only [sd, y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (G.degree i))
          calc Real.sqrt (G.degree i) * w i * Real.sqrt (G.degree i)
              = (Real.sqrt (G.degree i) * Real.sqrt (G.degree i)) * w i := by ring
            _ = (G.degree i : ℝ) * w i := by rw [hsq]
        rw [hsd]
        have hlin : ∑ i : Fin n, (G.degree i : ℝ) * w i = c0 * a0 + c1 * a1 := by
          dsimp [w, a0, a1]
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
          have h1 : ∀ c : ℝ, ∀ u : Fin n → ℝ,
              ∑ i : Fin n, (G.degree i : ℝ) * c * u i = c * ∑ i : Fin n, (G.degree i : ℝ) * u i :=
            fun c u => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [h1 c0 b0, h1 c1 b1]
        rw [hlin]; dsimp [c0, c1]; split_ifs with h
        · rw [h.1, h.2]; ring
        · ring
      have hsd_ne : sd ≠ 0 := by
        intro h0
        have hz : Real.sqrt (G.degree ⟨0, by omega⟩) = 0 := by
          simpa [sd] using congr_fun (congr_arg WithLp.ofLp h0) ⟨0, by omega⟩
        have hp : 0 < Real.sqrt (G.degree ⟨0, by omega⟩) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg ⟨0, by omega⟩))
        linarith
      have hsd_eig : (dda_normLap G).mulVec sd =
          (hL_herm.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩) • sd := by
        rw [hL_eigs.2, zero_smul]; exact dda_normLap_mulVec_sqrt_deg G hdeg
      have hy_ray : hL_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ *
          ∑ i : Fin n, (y i) ^ 2 ≤ ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i :=
        dda_herm_quad_ge_second_min hn hL_herm hsd_ne hsd_eig hy_orth
      have hy_sq_lb : dda_dmin (by omega) G * ∑ i : Fin n, (w i) ^ 2 ≤ ∑ i : Fin n, (y i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        have hsq : (y i) ^ 2 = (G.degree i : ℝ) * (w i) ^ 2 := by
          change (Real.sqrt (G.degree i) * w i) ^ 2 = _
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [hsq]
        have hdm : dda_dmin (by omega) G ≤ (G.degree i : ℝ) := by
          unfold dda_dmin; exact_mod_cast (Finset.inf'_le (f := fun j : Fin n => G.degree j) (Finset.mem_univ i))
        exact mul_le_mul_of_nonneg_right hdm (sq_nonneg _)
      have hw_quad_ge : lam2P * ∑ i : Fin n, (w i) ^ 2 ≤
          ∑ i : Fin n, w i * ((dda_modStoch G).mulVec w) i := by
        have h1 : (dda_modStoch G).mulVec w =
            fun i => c0 * hP_herm.eigenvalues k0 * b0 i + c1 * hP_herm.eigenvalues k1 * b1 i := by
          funext i
          have hlin : (dda_modStoch G).mulVec w =
              c0 • (dda_modStoch G).mulVec b0 + c1 • (dda_modStoch G).mulVec b1 := by
            change (dda_modStoch G).mulVec (c0 • (b0 : Fin n → ℝ) + c1 • (b1 : Fin n → ℝ)) = _
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          rw [hlin, hP_herm.mulVec_eigenvectorBasis k0, hP_herm.mulVec_eigenvectorBasis k1]
          simp [b0, b1, mul_assoc]
        have hbn0 : ∑ i : Fin n, (b0 i) ^ 2 = 1 := dda_basis_sum_sq hP_herm k0
        have hbn1 : ∑ i : Fin n, (b1 i) ^ 2 = 1 := dda_basis_sum_sq hP_herm k1
        have h01 : ∑ i : Fin n, b0 i * b1 i = 0 := by
          have := hP_herm.eigenvectorBasis.orthonormal.2
            (show k0 ≠ k1 from fun h => by
              have h01' := congr_arg Fin.val (e.injective h); simp at h01')
          simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using this
        have hw_sq : ∑ i : Fin n, (w i) ^ 2 = c0 ^ 2 + c1 ^ 2 := by
          have : ∀ i : Fin n, (w i) ^ 2 = c0 ^ 2 * (b0 i) ^ 2 + c1 ^ 2 * (b1 i) ^ 2 +
              2 * c0 * c1 * (b0 i * b1 i) := fun _ => by dsimp [w]; ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hbn0, hbn1, h01]; ring
        have hq_eq : ∑ i : Fin n, w i * ((dda_modStoch G).mulVec w) i =
            c0 ^ 2 * hP_herm.eigenvalues k0 + c1 ^ 2 * hP_herm.eigenvalues k1 := by
          rw [h1]
          have : ∀ i : Fin n, w i * (c0 * hP_herm.eigenvalues k0 * b0 i + c1 * hP_herm.eigenvalues k1 * b1 i) =
              c0 ^ 2 * hP_herm.eigenvalues k0 * (b0 i) ^ 2 + c1 ^ 2 * hP_herm.eigenvalues k1 * (b1 i) ^ 2 +
              c0 * c1 * (hP_herm.eigenvalues k0 + hP_herm.eigenvalues k1) * (b0 i * b1 i) :=
            fun _ => by dsimp [w]; ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hbn0, hbn1, h01]; ring
        rw [hw_sq, hq_eq]
        have he0 : hP_herm.eigenvalues k0 = hP_herm.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ :=
          dda_eig_at hP_herm _
        have he1 : hP_herm.eigenvalues k1 = lam2P := dda_eig_at hP_herm _
        rw [he0, he1]
        have hge : lam2P ≤ hP_herm.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ :=
          hP_herm.eigenvalues₀_antitone (by change (0 : ℕ) ≤ 1; omega)
        nlinarith [sq_nonneg c0]
      have hw_rel := dda_modStoch_eig_rel G hdeg w
      have hw_pos : 0 < ∑ i : Fin n, (w i) ^ 2 := by
        have hbn0 : ∑ i : Fin n, (b0 i) ^ 2 = 1 := dda_basis_sum_sq hP_herm k0
        have hbn1 : ∑ i : Fin n, (b1 i) ^ 2 = 1 := dda_basis_sum_sq hP_herm k1
        have h01 : ∑ i : Fin n, b0 i * b1 i = 0 := by
          have := hP_herm.eigenvectorBasis.orthonormal.2
            (show k0 ≠ k1 from fun h => by
              have h01' := congr_arg Fin.val (e.injective h); simp at h01')
          simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using this
        have hw_sq : ∑ i : Fin n, (w i) ^ 2 = c0 ^ 2 + c1 ^ 2 := by
          have : ∀ i : Fin n, (w i) ^ 2 = c0 ^ 2 * (b0 i) ^ 2 + c1 ^ 2 * (b1 i) ^ 2 +
              2 * c0 * c1 * (b0 i * b1 i) := fun _ => by dsimp [w]; ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hbn0, hbn1, h01]; ring
        rw [hw_sq]; exact hc_ne
      have hcomb : dda_dmin (by omega) G / (dda_dmax G + 1) *
          hL_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ * ∑ i : Fin n, (w i) ^ 2 ≤
          (1 / (dda_dmax G + 1)) * ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i := by
        have h1 := mul_le_mul_of_nonneg_left hy_sq_lb hL_pos_ev
        have h2 := mul_le_mul_of_nonneg_left (h1.trans hy_ray) (one_div_nonneg.mpr hd_pos.le)
        calc dda_dmin (by omega) G / (dda_dmax G + 1) *
              hL_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ * ∑ i : Fin n, (w i) ^ 2
            = (1 / (dda_dmax G + 1)) * (hL_herm.eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ *
                (dda_dmin (by omega) G * ∑ i : Fin n, (w i) ^ 2)) := by ring
          _ ≤ (1 / (dda_dmax G + 1)) * ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i := h2
      nlinarith [hw_quad_ge, hw_rel, hcomb, hw_pos]
    exact hq_le_lam2.trans (mul_le_mul_of_nonneg_right (hlam2_le.trans (le_max_left _ _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact abs_le.mpr ⟨by linarith [hlb], hub⟩

/-- Spectral gap lower bound for dda_kPath n k for ALL 1 <= k < n. -/
lemma dda_kPath_gap_all {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    (1 / 15120 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
      1 - dda_sigma2 hn (dda_modStoch (dda_kPath n k)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hconn := dda_kPath_conn (by omega : 1 ≤ n) hk
  have hdeg := dda_deg_pos_of_conn hn hconn
  have hsig := dda_modStoch_sigma2_le_of_quad_lb hn (dda_kPath n k) hconn (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (dda_kPath_quad_lb hn hk hkn)
  have hlam := dda_lap_lam_nm1_ge_of_poincare hn (dda_kPath n k) hdeg
    (fun x hx => dda_kPath_poincare_all hn hk hkn x hx)
  have hdmin_ge : (k : ℝ) ≤ dda_dmin (by omega) (dda_kPath n k) := by
    unfold dda_dmin; exact_mod_cast (Finset.le_inf' _ _ fun v _ => (dda_kPath_deg_bounds hn hk hkn v).1)
  have hdmax_le : dda_dmax (dda_kPath n k) ≤ 2 * (k : ℝ) := by
    unfold dda_dmax; exact_mod_cast (Finset.sup_le fun v _ => (dda_kPath_deg_bounds hn hk hkn v).2)
  have hd_pos : 0 < dda_dmax (dda_kPath n k) + 1 := by unfold dda_dmax; positivity
  have hratio : (1 / 3 : ℝ) ≤ dda_dmin (by omega) (dda_kPath n k) / (dda_dmax (dda_kPath n k) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) hd_pos]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hbr1 : 1 - dda_dmin (by omega) (dda_kPath n k) / (dda_dmax (dda_kPath n k) + 1) *
      (dda_normLap_herm (dda_kPath n k)).eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ ≤
      1 - (1 / 15120 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul hratio hlam (by positivity) (by unfold dda_dmin; positivity)
    linarith [hmul, (show (1 / 3 : ℝ) * ((1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2) =
      (1 / 7560 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 by ring),
      (show (1 / 15120 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ (1 / 7560 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _); exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))]
  have hbr2 : (1 / 2 : ℝ) ≤ 1 - (1 / 15120 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
    have : (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hn_pos)]
      exact_mod_cast pow_le_pow_left₀ (by omega) hkn.le 2
    rw [mul_div_assoc]; linarith
  linarith [hsig, max_le hbr1 hbr2]

/-- Spectral gap lower bound for dda_kCycle n k for ALL 1 <= k < n. -/
lemma dda_kCycle_gap_all {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    (1 / 15120 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤
      1 - dda_sigma2 hn (dda_modStoch (dda_kCycle n k)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hconn := dda_kCycle_conn (by omega : 1 ≤ n) hk
  have hdeg := dda_deg_pos_of_conn hn hconn
  have hsig := dda_modStoch_sigma2_le_of_quad_lb hn (dda_kCycle n k) hconn (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (dda_kCycle_quad_lb hn hk hkn)
  have hsub : dda_kPath n k ≤ dda_kCycle n k := fun a b h => ⟨h.1, le_trans (min_le_left _ _) h.2⟩
  have hdegH := dda_deg_pos_of_conn hn (dda_kPath_conn (by omega : 1 ≤ n) hk)
  have hdr : ∀ v : Fin n, ((dda_kCycle n k).degree v : ℝ) ≤ 2 * ((dda_kPath n k).degree v : ℝ) := by
    intro v
    have h1 := (dda_kCycle_deg_bounds hn hk hkn v).2
    have h2 := (dda_kPath_deg_bounds hn hk hkn v).1
    exact_mod_cast (by omega : (dda_kCycle n k).degree v ≤ 2 * (dda_kPath n k).degree v)
  have hpoin := dda_poincare_supergraph hn hsub hdegH (by positivity) (by norm_num) hdr
    (fun x hx => dda_kPath_poincare_all hn hk hkn x hx)
  have hlam := dda_lap_lam_nm1_ge_of_poincare hn (dda_kCycle n k) hdeg hpoin
  have hdmin_ge : (k : ℝ) ≤ dda_dmin (by omega) (dda_kCycle n k) := by
    unfold dda_dmin; exact_mod_cast (Finset.le_inf' _ _ fun v _ => (dda_kCycle_deg_bounds hn hk hkn v).1)
  have hdmax_le : dda_dmax (dda_kCycle n k) ≤ 2 * (k : ℝ) := by
    unfold dda_dmax; exact_mod_cast (Finset.sup_le fun v _ => (dda_kCycle_deg_bounds hn hk hkn v).2)
  have hd_pos : 0 < dda_dmax (dda_kCycle n k) + 1 := by unfold dda_dmax; positivity
  have hratio : (1 / 3 : ℝ) ≤ dda_dmin (by omega) (dda_kCycle n k) / (dda_dmax (dda_kCycle n k) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) hd_pos]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hbr1 : 1 - dda_dmin (by omega) (dda_kCycle n k) / (dda_dmax (dda_kCycle n k) + 1) *
      (dda_normLap_herm (dda_kCycle n k)).eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ ≤
      1 - (1 / 15120 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul hratio hlam (by positivity) (by unfold dda_dmin; positivity)
    linarith [hmul, (show (1 / 3 : ℝ) * ((1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 / 2) =
      (1 / 15120 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 by ring)]
  have hbr2 : (1 / 2 : ℝ) ≤ 1 - (1 / 15120 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
    have : (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hn_pos)]
      exact_mod_cast pow_le_pow_left₀ (by omega) hkn.le 2
    rw [mul_div_assoc]; linarith
  linarith [hsig, max_le hbr1 hbr2]

-- === MODULE: M07e_GridGapAll.lean ===
/-! ### Full-range spectral gap bounds for k-connected grids and tori (all 1 <= k < m) -/

private lemma dda_cart_deg_eq {m : ℕ} (hm : 2 ≤ m)
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (G : SimpleGraph (Fin (m * m))) [DecidableRel G.Adj]
    (hG : ∀ i j : Fin (m * m), G.Adj i j ↔
      (i.val / m = j.val / m ∧ H.Adj ⟨i.val % m, Nat.mod_lt _ (by omega)⟩ ⟨j.val % m, Nat.mod_lt _ (by omega)⟩) ∨
      (i.val % m = j.val % m ∧ H.Adj ⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨j.val / m, Nat.div_lt_of_lt_mul j.isLt⟩))
    (i : Fin (m * m)) :
    G.degree i = H.degree ⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩ +
                 H.degree ⟨i.val % m, Nat.mod_lt _ (by omega)⟩ := by
  let r : Fin m := ⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩
  let c : Fin m := ⟨i.val % m, Nat.mod_lt _ (by omega)⟩
  let idx : Fin m → Fin m → Fin (m * m) := fun a b => ⟨a.val * m + b.val, by nlinarith [a.isLt, b.isLt]⟩
  have hdiv_mod : ∀ a b : ℕ, b < m → (a * m + b) / m = a ∧ (a * m + b) % m = b := fun a b hb =>
    ⟨by rw [mul_comm, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hb, add_zero],
     by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
  let S1 : Finset (Fin (m * m)) := (H.neighborFinset c).image (fun c' => idx r c')
  let S2 : Finset (Fin (m * m)) := (H.neighborFinset r).image (fun r' => idx r' c)
  have hnb : G.neighborFinset i = S1 ∪ S2 := by
    ext j; simp only [SimpleGraph.mem_neighborFinset, hG, S1, S2, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨hr, hc⟩ | ⟨hc, hr⟩)
      · left; exact ⟨⟨j.val % m, Nat.mod_lt _ (by omega)⟩, hc,
          Fin.ext (by dsimp [idx, r]; rw [hr]; exact Nat.div_add_mod' j.val m)⟩
      · right; exact ⟨⟨j.val / m, Nat.div_lt_of_lt_mul j.isLt⟩, hr,
          Fin.ext (by dsimp [idx, c]; rw [hc]; exact Nat.div_add_mod' j.val m)⟩
    · rintro (⟨c', hc', rfl⟩ | ⟨r', hr', rfl⟩)
      · left; have ⟨hd, hm'⟩ := hdiv_mod r.val c'.val c'.isLt
        exact ⟨by dsimp [idx, r] at hd ⊢; omega, by
          convert hc' using 1; exact Fin.ext (by dsimp [idx]; exact hm')⟩
      · right; have ⟨hd, hm'⟩ := hdiv_mod r'.val c.val c.isLt
        exact ⟨by dsimp [idx, c] at hm' ⊢; omega, by
          convert hr' using 1; exact Fin.ext (by dsimp [idx]; exact hd)⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨r', hr', hEq⟩ := Finset.mem_image.mp hx2
    have hval := congr_arg Fin.val hEq; dsimp [idx] at hval
    have h1 := hdiv_mod r.val c'.val c'.isLt
    have h2 := hdiv_mod r'.val c.val c.isLt
    have hc_eq : c' = c := Fin.ext (by rw [← h1.2, ← hval, h2.2])
    exact (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H c c').mp hc')) hc_eq.symm
  have hinj1 : Function.Injective (fun c' : Fin m => idx r c') := fun a b h =>
    Fin.ext (by have := congr_arg Fin.val h; dsimp [idx] at this; omega)
  have hinj2 : Function.Injective (fun r' : Fin m => idx r' c) := fun a b h =>
    Fin.ext (by
      have hv := congr_arg Fin.val h; dsimp [idx] at hv
      rw [← (hdiv_mod a.val c.val c.isLt).1, hv]; exact (hdiv_mod b.val c.val c.isLt).1)
  rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.degree, hnb,
    Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2, add_comm]

private lemma dda_cart_quad_lb {m : ℕ} (hm : 2 ≤ m)
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (G : SimpleGraph (Fin (m * m))) [DecidableRel G.Adj]
    (hG : ∀ i j : Fin (m * m), G.Adj i j ↔
      (i.val / m = j.val / m ∧ H.Adj ⟨i.val % m, Nat.mod_lt _ (by omega)⟩ ⟨j.val % m, Nat.mod_lt _ (by omega)⟩) ∨
      (i.val % m = j.val % m ∧ H.Adj ⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨j.val / m, Nat.div_lt_of_lt_mul j.isLt⟩))
    (hdH_ge2 : (2 : ℝ) ≤ dda_dmax H)
    (hH_lb : ∀ w : Fin m → ℝ, -(1 / 2 : ℝ) * ∑ a : Fin m, (w a) ^ 2 ≤
      ∑ a : Fin m, w a * ((dda_modStoch H).mulVec w) a)
    (v : Fin (m * m) → ℝ) :
    -(4 / 5 : ℝ) * ∑ i : Fin (m * m), (v i) ^ 2 ≤
      ∑ i : Fin (m * m), v i * ((dda_modStoch G).mulVec v) i := by
  let idx : Fin m → Fin m → Fin (m * m) := fun r c => ⟨r.val * m + c.val, by nlinarith [r.isLt, c.isLt]⟩
  have hdiv_mod : ∀ a b : ℕ, b < m → (a * m + b) / m = a ∧ (a * m + b) % m = b := fun a b hb =>
    ⟨by rw [mul_comm, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hb, add_zero],
     by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
  have hgrid_sum : ∀ g : Fin (m * m) → ℝ,
      ∑ i : Fin (m * m), g i = ∑ r : Fin m, ∑ c : Fin m, g (idx r c) := by
    intro g; rw [← Fintype.sum_prod_type']
    let e : Fin m × Fin m ≃ Fin (m * m) :=
      { toFun := fun p => idx p.1 p.2
        invFun := fun i => (⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩, ⟨i.val % m, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun p => Prod.ext (Fin.ext (hdiv_mod p.1.val p.2.val p.2.isLt).1)
                                      (Fin.ext (hdiv_mod p.1.val p.2.val p.2.isLt).2)
        right_inv := fun i => Fin.ext (Nat.div_add_mod' i.val m) }
    exact (Equiv.sum_comp e g).symm
  have hdmax_G : dda_dmax G = 2 * dda_dmax H := by
    unfold dda_dmax
    have hsup_eq : (Finset.univ.sup fun i : Fin (m * m) => G.degree i) =
        2 * (Finset.univ.sup fun r : Fin m => H.degree r) := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        rw [dda_cart_deg_eq hm H G hG i]
        have h1 := Finset.le_sup (f := fun r : Fin m => H.degree r)
          (Finset.mem_univ (⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩ : Fin m))
        have h2 := Finset.le_sup (f := fun r : Fin m => H.degree r)
          (Finset.mem_univ (⟨i.val % m, Nat.mod_lt _ (by omega)⟩ : Fin m))
        omega
      · obtain ⟨r0, _, hr0⟩ := Finset.exists_mem_eq_sup Finset.univ
          ⟨(⟨0, by omega⟩ : Fin m), Finset.mem_univ _⟩ (fun r : Fin m => H.degree r)
        have hdeg := dda_cart_deg_eq hm H G hG (idx r0 r0)
        have ⟨hd, hm'⟩ := hdiv_mod r0.val r0.val r0.isLt
        have hr_eq : (⟨(idx r0 r0).val / m, Nat.div_lt_of_lt_mul (idx r0 r0).isLt⟩ : Fin m) = r0 := Fin.ext hd
        have hc_eq : (⟨(idx r0 r0).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = r0 := Fin.ext hm'
        rw [hr_eq, hc_eq] at hdeg
        have hle := Finset.le_sup (f := fun i : Fin (m * m) => G.degree i) (Finset.mem_univ (idx r0 r0))
        omega
    rw [hsup_eq]; push_cast; ring
  have h1d : ∀ w : Fin m → ℝ,
      -(1 / 2 : ℝ) * (dda_dmax H + 1) * ∑ a : Fin m, (w a) ^ 2 ≤
      ∑ a : Fin m, (dda_dmax H + 1 - (H.degree a : ℝ)) * (w a) ^ 2 +
      ∑ a : Fin m, ∑ b : Fin m, (if H.Adj a b then w a * w b else 0) := by
    intro w
    have hq := hH_lb w
    rw [dda_modStoch_quad_eq] at hq
    have hd_pos : 0 < dda_dmax H + 1 := by unfold dda_dmax; positivity
    have hmul := mul_le_mul_of_nonneg_left hq hd_pos.le
    have hl : (dda_dmax H + 1) * (-(1 / 2 : ℝ) * ∑ a : Fin m, (w a) ^ 2) =
        -(1 / 2 : ℝ) * (dda_dmax H + 1) * ∑ a : Fin m, (w a) ^ 2 := by ring
    have hr : (dda_dmax H + 1) * (1 / (dda_dmax H + 1) *
        (∑ a : Fin m, (dda_dmax H + 1 - (H.degree a : ℝ)) * (w a) ^ 2 +
         ∑ a : Fin m, ∑ b : Fin m, (if H.Adj a b then w a * w b else 0))) =
        ∑ a : Fin m, (dda_dmax H + 1 - (H.degree a : ℝ)) * (w a) ^ 2 +
        ∑ a : Fin m, ∑ b : Fin m, (if H.Adj a b then w a * w b else 0) := by
      field_simp [hd_pos.ne']
    linarith
  have hrow_sum : -(1 / 2 : ℝ) * (dda_dmax H + 1) * ∑ r : Fin m, ∑ c : Fin m, (v (idx r c)) ^ 2 ≤
      ∑ r : Fin m, ∑ c : Fin m, (dda_dmax H + 1 - (H.degree c : ℝ)) * (v (idx r c)) ^ 2 +
      ∑ r : Fin m, ∑ c1 : Fin m, ∑ c2 : Fin m, (if H.Adj c1 c2 then v (idx r c1) * v (idx r c2) else 0) := by
    have := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => h1d (fun c => v (idx r c))
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using this
  have hcol_sum : -(1 / 2 : ℝ) * (dda_dmax H + 1) * ∑ c : Fin m, ∑ r : Fin m, (v (idx r c)) ^ 2 ≤
      ∑ c : Fin m, ∑ r : Fin m, (dda_dmax H + 1 - (H.degree r : ℝ)) * (v (idx r c)) ^ 2 +
      ∑ c : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m, (if H.Adj r1 r2 then v (idx r1 c) * v (idx r2 c) else 0) := by
    have := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => h1d (fun r => v (idx r c))
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using this
  have hdecomp : ∑ i : Fin (m * m), (dda_dmax G + 1 - (G.degree i : ℝ)) * (v i) ^ 2 +
      ∑ i : Fin (m * m), ∑ j : Fin (m * m), (if G.Adj i j then v i * v j else 0) =
      (∑ r : Fin m, ∑ c : Fin m, (dda_dmax H + 1 - (H.degree c : ℝ)) * (v (idx r c)) ^ 2 +
       ∑ r : Fin m, ∑ c1 : Fin m, ∑ c2 : Fin m, (if H.Adj c1 c2 then v (idx r c1) * v (idx r c2) else 0)) +
      (∑ c : Fin m, ∑ r : Fin m, (dda_dmax H + 1 - (H.degree r : ℝ)) * (v (idx r c)) ^ 2 +
       ∑ c : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m, (if H.Adj r1 r2 then v (idx r1 c) * v (idx r2 c) else 0)) -
      ∑ r : Fin m, ∑ c : Fin m, (v (idx r c)) ^ 2 := by
    have hdiag : ∑ i : Fin (m * m), (dda_dmax G + 1 - (G.degree i : ℝ)) * (v i) ^ 2 =
        ∑ r : Fin m, ∑ c : Fin m, (dda_dmax H + 1 - (H.degree c : ℝ)) * (v (idx r c)) ^ 2 +
        ∑ c : Fin m, ∑ r : Fin m, (dda_dmax H + 1 - (H.degree r : ℝ)) * (v (idx r c)) ^ 2 -
        ∑ r : Fin m, ∑ c : Fin m, (v (idx r c)) ^ 2 := by
      rw [hgrid_sum, hdmax_G]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun c r => (dda_dmax H + 1 - (H.degree r : ℝ)) * (v (idx r c)) ^ 2)]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hd := dda_cart_deg_eq hm H G hG (idx r c)
      have ⟨hd1, hm1⟩ := hdiv_mod r.val c.val c.isLt
      have hr_eq : (⟨(idx r c).val / m, Nat.div_lt_of_lt_mul (idx r c).isLt⟩ : Fin m) = r := Fin.ext hd1
      have hc_eq : (⟨(idx r c).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = c := Fin.ext hm1
      rw [hr_eq, hc_eq] at hd
      rw [hd]; push_cast; ring
    have hadj : ∑ i : Fin (m * m), ∑ j : Fin (m * m), (if G.Adj i j then v i * v j else 0) =
        ∑ r : Fin m, ∑ c1 : Fin m, ∑ c2 : Fin m, (if H.Adj c1 c2 then v (idx r c1) * v (idx r c2) else 0) +
        ∑ c : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m, (if H.Adj r1 r2 then v (idx r1 c) * v (idx r2 c) else 0) := by
      rw [hgrid_sum]; simp_rw [hgrid_sum]
      have hterm : ∀ r1 c1 r2 c2 : Fin m,
          (if G.Adj (idx r1 c1) (idx r2 c2) then v (idx r1 c1) * v (idx r2 c2) else 0) =
          (if r1 = r2 ∧ H.Adj c1 c2 then v (idx r1 c1) * v (idx r2 c2) else 0) +
          (if c1 = c2 ∧ H.Adj r1 r2 then v (idx r1 c1) * v (idx r2 c2) else 0) := by
        intro r1 c1 r2 c2
        have ⟨hd1, hm1⟩ := hdiv_mod r1.val c1.val c1.isLt
        have ⟨hd2, hm2⟩ := hdiv_mod r2.val c2.val c2.isLt
        have hiff : G.Adj (idx r1 c1) (idx r2 c2) ↔ (r1 = r2 ∧ H.Adj c1 c2) ∨ (c1 = c2 ∧ H.Adj r1 r2) := by
          rw [hG]
          have hfr1 : (⟨(idx r1 c1).val / m, Nat.div_lt_of_lt_mul (idx r1 c1).isLt⟩ : Fin m) = r1 := Fin.ext hd1
          have hfr2 : (⟨(idx r2 c2).val / m, Nat.div_lt_of_lt_mul (idx r2 c2).isLt⟩ : Fin m) = r2 := Fin.ext hd2
          have hfc1 : (⟨(idx r1 c1).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = c1 := Fin.ext hm1
          have hfc2 : (⟨(idx r2 c2).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = c2 := Fin.ext hm2
          rw [hfr1, hfr2, hfc1, hfc2]
          simp [idx, hd1, hd2, hm1, hm2, Fin.ext_iff]
        by_cases h1 : r1 = r2 ∧ H.Adj c1 c2
        · have h2 : ¬(c1 = c2 ∧ H.Adj r1 r2) := fun h => H.ne_of_adj h.2 h1.1
          rw [if_pos (hiff.mpr (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
        · by_cases h2 : c1 = c2 ∧ H.Adj r1 r2
          · rw [if_pos (hiff.mpr (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
          · have hG' : ¬G.Adj (idx r1 c1) (idx r2 c2) := by rw [hiff]; tauto
            simp [hG', h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun c1 _ => ?_
        rw [Finset.sum_eq_single r1]
        · simp
        · intro r2 _ hne; simp [Ne.symm hne]
        · simp
      · calc ∑ r1 : Fin m, ∑ c1 : Fin m, ∑ r2 : Fin m, ∑ c2 : Fin m,
              (if c1 = c2 ∧ H.Adj r1 r2 then v (idx r1 c1) * v (idx r2 c2) else 0)
            = ∑ r1 : Fin m, ∑ c1 : Fin m, ∑ r2 : Fin m,
              (if H.Adj r1 r2 then v (idx r1 c1) * v (idx r2 c1) else 0) :=
              Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun c1 _ =>
                Finset.sum_congr rfl fun r2 _ => by
                  rw [Finset.sum_eq_single c1]
                  · simp
                  · intro c2 _ hne; simp [Ne.symm hne]
                  · simp
          _ = ∑ c1 : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m,
              (if H.Adj r1 r2 then v (idx r1 c1) * v (idx r2 c1) else 0) := Finset.sum_comm
    linarith
  rw [dda_modStoch_quad_eq, hdecomp]
  have hS_eq : ∑ c : Fin m, ∑ r : Fin m, (v (idx r c)) ^ 2 = ∑ r : Fin m, ∑ c : Fin m, (v (idx r c)) ^ 2 :=
    Finset.sum_comm
  have hS_eq' : ∑ i : Fin (m * m), (v i) ^ 2 = ∑ r : Fin m, ∑ c : Fin m, (v (idx r c)) ^ 2 := hgrid_sum _
  have hS_nn : 0 ≤ ∑ r : Fin m, ∑ c : Fin m, (v (idx r c)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hS_eq] at hcol_sum
  have htot : -(dda_dmax H + 2) * ∑ r : Fin m, ∑ c : Fin m, (v (idx r c)) ^ 2 ≤
      (∑ r : Fin m, ∑ c : Fin m, (dda_dmax H + 1 - (H.degree c : ℝ)) * (v (idx r c)) ^ 2 +
       ∑ r : Fin m, ∑ c1 : Fin m, ∑ c2 : Fin m, (if H.Adj c1 c2 then v (idx r c1) * v (idx r c2) else 0)) +
      (∑ c : Fin m, ∑ r : Fin m, (dda_dmax H + 1 - (H.degree r : ℝ)) * (v (idx r c)) ^ 2 +
       ∑ c : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m, (if H.Adj r1 r2 then v (idx r1 c) * v (idx r2 c) else 0)) -
      ∑ r : Fin m, ∑ c : Fin m, (v (idx r c)) ^ 2 := by linarith
  have hd_pos : 0 < dda_dmax G + 1 := by unfold dda_dmax; positivity
  rw [one_div_mul_eq_div, le_div_iff₀ hd_pos, hdmax_G, hS_eq']
  nlinarith [htot, hdH_ge2, hS_nn]

/-- Tensor-product Poincare inequality for dda_kGrid m k for ALL 1 <= k < m (no k^2 <= m). -/
lemma dda_kGrid_poincare_all {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k < m)
    (x : Fin (m * m) → ℝ) (hzero : ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * x i = 0) :
    (1 / 20160 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 *
      ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin (m * m), ∑ j : Fin (m * m),
        (if (dda_kGrid m k).Adj i j then (x i - x j) ^ 2 else 0) := by
  by_cases hkm2 : k ^ 2 ≤ m
  · exact dda_kGrid_poincare hm hk hkm2 x hzero
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let idx : Fin m → Fin m → Fin (m * m) := fun r c => ⟨r.val * m + c.val, by nlinarith [r.isLt, c.isLt]⟩
  have hdiv_mod : ∀ a b : ℕ, b < m → (a * m + b) / m = a ∧ (a * m + b) % m = b := fun a b hb =>
    ⟨by rw [mul_comm, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hb, add_zero],
     by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
  have hgrid_sum : ∀ g : Fin (m * m) → ℝ,
      ∑ i : Fin (m * m), g i = ∑ r : Fin m, ∑ c : Fin m, g (idx r c) := by
    intro g; rw [← Fintype.sum_prod_type']
    let e : Fin m × Fin m ≃ Fin (m * m) :=
      { toFun := fun p => idx p.1 p.2
        invFun := fun i => (⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩, ⟨i.val % m, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun p => Prod.ext (Fin.ext (hdiv_mod p.1.val p.2.val p.2.isLt).1)
                                      (Fin.ext (hdiv_mod p.1.val p.2.val p.2.isLt).2)
        right_inv := fun i => Fin.ext (Nat.div_add_mod' i.val m) }
    exact (Equiv.sum_comp e g).symm
  have hG_iff : ∀ i j : Fin (m * m), (dda_kGrid m k).Adj i j ↔
      (i.val / m = j.val / m ∧ (dda_kPath m k).Adj ⟨i.val % m, Nat.mod_lt _ (by omega)⟩ ⟨j.val % m, Nat.mod_lt _ (by omega)⟩) ∨
      (i.val % m = j.val % m ∧ (dda_kPath m k).Adj ⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨j.val / m, Nat.div_lt_of_lt_mul j.isLt⟩) := by
    intro i j; simp [dda_kGrid, dda_kPath, Fin.ext_iff]
  let d1 : Fin m → ℝ := fun r => ((dda_kPath m k).degree r : ℝ)
  have hd1_ge : ∀ r : Fin m, (k : ℝ) ≤ d1 r := fun r => by
    dsimp [d1]; exact_mod_cast (dda_kPath_deg_bounds hm hk hkm r).1
  have hd1_le : ∀ r : Fin m, d1 r ≤ 2 * (k : ℝ) := fun r => by
    dsimp [d1]; exact_mod_cast (dda_kPath_deg_bounds hm hk hkm r).2
  have hd1_pos : ∀ r : Fin m, 0 < d1 r := fun r => lt_of_lt_of_le hk_pos (hd1_ge r)
  have hdeg_rc : ∀ r c : Fin m, ((dda_kGrid m k).degree (idx r c) : ℝ) = d1 r + d1 c := by
    intro r c
    have hd := dda_cart_deg_eq hm (dda_kPath m k) (dda_kGrid m k) hG_iff (idx r c)
    have ⟨hd1, hm1⟩ := hdiv_mod r.val c.val c.isLt
    rw [show (⟨(idx r c).val / m, Nat.div_lt_of_lt_mul (idx r c).isLt⟩ : Fin m) = r from Fin.ext hd1,
        show (⟨(idx r c).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = c from Fin.ext hm1] at hd
    dsimp [d1]; exact_mod_cast hd
  let W1 : ℝ := ∑ r : Fin m, d1 r
  have hW1_pos : 0 < W1 :=
    lt_of_lt_of_le (hd1_pos ⟨0, by omega⟩)
      (Finset.single_le_sum (f := d1) (fun r _ => (hd1_pos r).le) (Finset.mem_univ (⟨0, by omega⟩ : Fin m)))
  let mu_w : ℝ := (∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * x (idx r c)) / W1 ^ 2
  let y : Fin m → Fin m → ℝ := fun r c => x (idx r c) - mu_w
  have hshift : ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i) ^ 2 ≤
      ∑ r : Fin m, ∑ c : Fin m, (d1 r + d1 c) * (y r c) ^ 2 := by
    have h1 : ∑ r : Fin m, ∑ c : Fin m, (d1 r + d1 c) * (y r c) ^ 2 =
        ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i - mu_w) ^ 2 := by
      rw [hgrid_sum]; exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hdeg_rc r c]
    rw [h1]
    have hexp : ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i - mu_w) ^ 2 =
        ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i) ^ 2 -
        2 * mu_w * ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * x i +
        mu_w ^ 2 * ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) := by
      have hterm : ∀ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i - mu_w) ^ 2 =
          ((dda_kGrid m k).degree i : ℝ) * (x i) ^ 2 -
          2 * mu_w * (((dda_kGrid m k).degree i : ℝ) * x i) +
          mu_w ^ 2 * ((dda_kGrid m k).degree i : ℝ) := fun _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hzero]
    linarith [mul_nonneg (sq_nonneg mu_w) (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Nat.cast_nonneg ((dda_kGrid m k).degree i))]
  have hwt_cmp : ∑ r : Fin m, ∑ c : Fin m, (d1 r + d1 c) * (y r c) ^ 2 ≤
      (4 / (k : ℝ)) * ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * (y r c) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ => ?_
    have hc : d1 r + d1 c ≤ (4 / (k : ℝ)) * (d1 r * d1 c) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
      have hprod : (k : ℝ) * (k : ℝ) ≤ d1 r * d1 c := mul_le_mul (hd1_ge r) (hd1_ge c) hk_pos.le (hd1_pos r).le
      nlinarith [hd1_le r, hd1_le c]
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hy_zero : ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * y r c = 0 := by
    have hA : ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * mu_w = W1 ^ 2 * mu_w := by
      calc _ = ∑ r : Fin m, d1 r * (∑ c : Fin m, d1 c) * mu_w :=
            Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum, Finset.sum_mul]
        _ = (∑ r : Fin m, d1 r) * W1 * mu_w := by rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ = W1 ^ 2 * mu_w := by ring
    have hB : W1 ^ 2 * mu_w = ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * x (idx r c) := by
      dsimp [mu_w]; field_simp [hW1_pos.ne']
    have hsub : ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * y r c =
        (∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * x (idx r c)) -
        ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * mu_w := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ => by dsimp [y]; ring
    linarith
  let ybar : Fin m → ℝ := fun r => (∑ c : Fin m, d1 c * y r c) / W1
  have hybar_zero : ∑ r : Fin m, d1 r * ybar r = 0 := by
    have heq : ∑ r : Fin m, d1 r * ybar r = (∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * y r c) / W1 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [ybar]; rw [mul_div_assoc', Finset.mul_sum]
      exact congr_arg (· / W1) (Finset.sum_congr rfl fun c _ => by ring)
    rw [heq, hy_zero, zero_div]
  have hpyth : ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * (y r c) ^ 2 =
      (∑ r : Fin m, d1 r * ∑ c : Fin m, d1 c * (y r c - ybar r) ^ 2) +
      W1 * ∑ r : Fin m, d1 r * (ybar r) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
    have hexp : ∑ c : Fin m, d1 c * (y r c - ybar r) ^ 2 =
        (∑ c : Fin m, d1 c * (y r c) ^ 2) - 2 * ybar r * (∑ c : Fin m, d1 c * y r c) +
        W1 * (ybar r) ^ 2 := by
      simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      have h1 : ∑ c : Fin m, d1 c * (ybar r) ^ 2 = W1 * (ybar r) ^ 2 := (Finset.sum_mul _ _ _).symm
      rw [h1]; congr 1; congr 1; exact Finset.sum_congr rfl fun c _ => by ring
    have hs : ∑ c : Fin m, d1 c * y r c = W1 * ybar r := by dsimp [ybar]; field_simp [hW1_pos.ne']
    have hL : ∑ c : Fin m, d1 r * d1 c * (y r c) ^ 2 = d1 r * ∑ c : Fin m, d1 c * (y r c) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hL, hexp, hs]; ring
  let Erow : ℝ := (1 / 2 : ℝ) * ∑ r : Fin m, ∑ c1 : Fin m, ∑ c2 : Fin m,
    (if (dda_kPath m k).Adj c1 c2 then (y r c1 - y r c2) ^ 2 else 0)
  let Ecol : ℝ := (1 / 2 : ℝ) * ∑ c : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m,
    (if (dda_kPath m k).Adj r1 r2 then (y r1 c - y r2 c) ^ 2 else 0)
  have hrow_bd : ∑ r : Fin m, d1 r * ∑ c : Fin m, d1 c * (y r c - ybar r) ^ 2 ≤
      2 * (k : ℝ) * (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * Erow := by
    have hper : ∀ r : Fin m, ∑ c : Fin m, d1 c * (y r c - ybar r) ^ 2 ≤
        (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) *
          ((1 / 2 : ℝ) * ∑ c1 : Fin m, ∑ c2 : Fin m,
            (if (dda_kPath m k).Adj c1 c2 then (y r c1 - y r c2) ^ 2 else 0)) := by
      intro r
      have hzr : ∑ c : Fin m, d1 c * (y r c - ybar r) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        dsimp [ybar]; field_simp [hW1_pos.ne']; ring
      have hp := dda_kPath_poincare_all hm hk hkm (fun c => y r c - ybar r) hzr
      have heq_e : ∑ c1 : Fin m, ∑ c2 : Fin m,
          (if (dda_kPath m k).Adj c1 c2 then ((y r c1 - ybar r) - (y r c2 - ybar r)) ^ 2 else 0) =
          ∑ c1 : Fin m, ∑ c2 : Fin m,
          (if (dda_kPath m k).Adj c1 c2 then (y r c1 - y r c2) ^ 2 else 0) :=
        Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => by split_ifs <;> ring
      rw [heq_e] at hp
      have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2 by positivity)
      have hc : (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * ((1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2) = 1 := by
        field_simp [hm_pos.ne', hk_pos.ne']
      rw [← mul_assoc, hc, one_mul] at hmul; exact hmul
    calc _ ≤ ∑ r : Fin m, (2 * (k : ℝ)) * ((2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) *
            ((1 / 2 : ℝ) * ∑ c1 : Fin m, ∑ c2 : Fin m,
              (if (dda_kPath m k).Adj c1 c2 then (y r c1 - y r c2) ^ 2 else 0))) :=
          Finset.sum_le_sum fun r _ => mul_le_mul (hd1_le r) (hper r)
            (Finset.sum_nonneg fun c _ => mul_nonneg (hd1_pos c).le (sq_nonneg _)) (by positivity)
      _ = 2 * (k : ℝ) * (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * Erow := by
          dsimp [Erow]; simp_rw [← Finset.mul_sum]; ring
  have hcol_bd : W1 * ∑ r : Fin m, d1 r * (ybar r) ^ 2 ≤
      2 * (k : ℝ) * (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * Ecol := by
    have hp := dda_kPath_poincare_all hm hk hkm ybar hybar_zero
    have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2 by positivity)
    have hc : (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * ((1 / 2520 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2) = 1 := by
      field_simp [hm_pos.ne', hk_pos.ne']
    rw [← mul_assoc, hc, one_mul] at hmul
    have hcs_pair : ∀ r1 r2 : Fin m,
        W1 * (ybar r1 - ybar r2) ^ 2 ≤ 2 * (k : ℝ) * ∑ c : Fin m, (y r1 c - y r2 c) ^ 2 := by
      intro r1 r2
      have hd_eq : ybar r1 - ybar r2 = (∑ c : Fin m, d1 c * (y r1 c - y r2 c)) / W1 := by
        dsimp [ybar]; rw [← sub_div, ← Finset.sum_sub_distrib]
        exact congr_arg (· / W1) (Finset.sum_congr rfl fun c _ => by ring)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun c : Fin m => Real.sqrt (d1 c))
        (fun c : Fin m => Real.sqrt (d1 c) * (y r1 c - y r2 c))
      have hL : ∑ c : Fin m, Real.sqrt (d1 c) * (Real.sqrt (d1 c) * (y r1 c - y r2 c)) =
          ∑ c : Fin m, d1 c * (y r1 c - y r2 c) :=
        Finset.sum_congr rfl fun c _ => by rw [← mul_assoc, Real.mul_self_sqrt (hd1_pos c).le]
      have hW : ∑ c : Fin m, Real.sqrt (d1 c) ^ 2 = W1 :=
        Finset.sum_congr rfl fun c _ => Real.sq_sqrt (hd1_pos c).le
      have hR : ∑ c : Fin m, (Real.sqrt (d1 c) * (y r1 c - y r2 c)) ^ 2 ≤
          2 * (k : ℝ) * ∑ c : Fin m, (y r1 c - y r2 c) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => by
          rw [mul_pow, Real.sq_sqrt (hd1_pos c).le]
          exact mul_le_mul_of_nonneg_right (hd1_le c) (sq_nonneg _)
      rw [hL, hW] at hcs; rw [hd_eq, div_pow]
      calc W1 * ((∑ c : Fin m, d1 c * (y r1 c - y r2 c)) ^ 2 / W1 ^ 2)
          = (∑ c : Fin m, d1 c * (y r1 c - y r2 c)) ^ 2 / W1 := by field_simp [hW1_pos.ne']
        _ ≤ (W1 * ∑ c : Fin m, (Real.sqrt (d1 c) * (y r1 c - y r2 c)) ^ 2) / W1 :=
            div_le_div_of_nonneg_right hcs hW1_pos.le
        _ = ∑ c : Fin m, (Real.sqrt (d1 c) * (y r1 c - y r2 c)) ^ 2 := mul_div_cancel_left₀ _ hW1_pos.ne'
        _ ≤ 2 * (k : ℝ) * ∑ c : Fin m, (y r1 c - y r2 c) ^ 2 := hR
    have hE_rel : W1 * ((1 / 2 : ℝ) * ∑ r1 : Fin m, ∑ r2 : Fin m,
        (if (dda_kPath m k).Adj r1 r2 then (ybar r1 - ybar r2) ^ 2 else 0)) ≤ 2 * (k : ℝ) * Ecol := by
      have hs := Finset.sum_le_sum fun r1 (_ : r1 ∈ Finset.univ) =>
        Finset.sum_le_sum fun r2 (_ : r2 ∈ Finset.univ) =>
          (show (if (dda_kPath m k).Adj r1 r2 then W1 * (ybar r1 - ybar r2) ^ 2 else 0) ≤
              (if (dda_kPath m k).Adj r1 r2 then 2 * (k : ℝ) * ∑ c : Fin m, (y r1 c - y r2 c) ^ 2 else 0) by
            split_ifs with ha
            · exact hcs_pair r1 r2
            · exact le_rfl)
      have hLHS : ∑ r1 : Fin m, ∑ r2 : Fin m,
          (if (dda_kPath m k).Adj r1 r2 then W1 * (ybar r1 - ybar r2) ^ 2 else 0) =
          W1 * ∑ r1 : Fin m, ∑ r2 : Fin m,
          (if (dda_kPath m k).Adj r1 r2 then (ybar r1 - ybar r2) ^ 2 else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r1 _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r2 _ => by split_ifs <;> ring
      have hRHS : ∑ r1 : Fin m, ∑ r2 : Fin m,
          (if (dda_kPath m k).Adj r1 r2 then 2 * (k : ℝ) * ∑ c : Fin m, (y r1 c - y r2 c) ^ 2 else 0) =
          2 * (k : ℝ) * ∑ c : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m,
          (if (dda_kPath m k).Adj r1 r2 then (y r1 c - y r2 c) ^ 2 else 0) := by
        calc _ = ∑ r1 : Fin m, ∑ r2 : Fin m, ∑ c : Fin m,
              (2 * (k : ℝ) * if (dda_kPath m k).Adj r1 r2 then (y r1 c - y r2 c) ^ 2 else 0) :=
              Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => by
                split_ifs <;> [rw [Finset.mul_sum]; simp]
          _ = 2 * (k : ℝ) * ∑ r1 : Fin m, ∑ r2 : Fin m, ∑ c : Fin m,
              (if (dda_kPath m k).Adj r1 r2 then (y r1 c - y r2 c) ^ 2 else 0) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r1 _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r2 _ => by rw [Finset.mul_sum]
          _ = 2 * (k : ℝ) * ∑ c : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m,
              (if (dda_kPath m k).Adj r1 r2 then (y r1 c - y r2 c) ^ 2 else 0) := by
              congr 1; calc _ = ∑ r1 : Fin m, ∑ c : Fin m, ∑ r2 : Fin m, _ :=
                Finset.sum_congr rfl fun r1 _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
      rw [hLHS, hRHS] at hs; dsimp [Ecol]; linarith
    calc _ ≤ W1 * ((2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * ((1 / 2 : ℝ) * ∑ r1 : Fin m, ∑ r2 : Fin m,
            (if (dda_kPath m k).Adj r1 r2 then (ybar r1 - ybar r2) ^ 2 else 0))) :=
          mul_le_mul_of_nonneg_left hmul hW1_pos.le
      _ = (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * (W1 * ((1 / 2 : ℝ) * ∑ r1 : Fin m, ∑ r2 : Fin m,
            (if (dda_kPath m k).Adj r1 r2 then (ybar r1 - ybar r2) ^ 2 else 0))) := by ring
      _ ≤ (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * (2 * (k : ℝ) * Ecol) :=
          mul_le_mul_of_nonneg_left hE_rel (by positivity)
      _ = 2 * (k : ℝ) * (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * Ecol := by ring
  have hE_eq : Erow + Ecol = (1 / 2 : ℝ) * ∑ i : Fin (m * m), ∑ j : Fin (m * m),
      (if (dda_kGrid m k).Adj i j then (x i - x j) ^ 2 else 0) := by
    have hsplit_e : ∑ i : Fin (m * m), ∑ j : Fin (m * m),
        (if (dda_kGrid m k).Adj i j then (x i - x j) ^ 2 else 0) =
        (∑ r : Fin m, ∑ c1 : Fin m, ∑ c2 : Fin m,
          (if (dda_kPath m k).Adj c1 c2 then (y r c1 - y r c2) ^ 2 else 0)) +
        (∑ c : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m,
          (if (dda_kPath m k).Adj r1 r2 then (y r1 c - y r2 c) ^ 2 else 0)) := by
      rw [hgrid_sum]; simp_rw [hgrid_sum]
      have hterm : ∀ r1 c1 r2 c2 : Fin m,
          (if (dda_kGrid m k).Adj (idx r1 c1) (idx r2 c2) then (x (idx r1 c1) - x (idx r2 c2)) ^ 2 else 0) =
          (if r1 = r2 ∧ (dda_kPath m k).Adj c1 c2 then (y r1 c1 - y r2 c2) ^ 2 else 0) +
          (if c1 = c2 ∧ (dda_kPath m k).Adj r1 r2 then (y r1 c1 - y r2 c2) ^ 2 else 0) := by
        intro r1 c1 r2 c2
        have ⟨hd1, hm1⟩ := hdiv_mod r1.val c1.val c1.isLt
        have ⟨hd2, hm2⟩ := hdiv_mod r2.val c2.val c2.isLt
        have hxy : (x (idx r1 c1) - x (idx r2 c2)) ^ 2 = (y r1 c1 - y r2 c2) ^ 2 := by dsimp [y]; ring
        have hadj_iff : (dda_kGrid m k).Adj (idx r1 c1) (idx r2 c2) ↔
            (r1 = r2 ∧ (dda_kPath m k).Adj c1 c2) ∨ (c1 = c2 ∧ (dda_kPath m k).Adj r1 r2) := by
          rw [hG_iff]
          have hfr1 : (⟨(idx r1 c1).val / m, Nat.div_lt_of_lt_mul (idx r1 c1).isLt⟩ : Fin m) = r1 := Fin.ext hd1
          have hfr2 : (⟨(idx r2 c2).val / m, Nat.div_lt_of_lt_mul (idx r2 c2).isLt⟩ : Fin m) = r2 := Fin.ext hd2
          have hfc1 : (⟨(idx r1 c1).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = c1 := Fin.ext hm1
          have hfc2 : (⟨(idx r2 c2).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = c2 := Fin.ext hm2
          rw [hfr1, hfr2, hfc1, hfc2]
          simp [idx, hd1, hd2, hm1, hm2, Fin.ext_iff]
        rw [hxy]
        by_cases h1 : r1 = r2 ∧ (dda_kPath m k).Adj c1 c2
        · have h2 : ¬(c1 = c2 ∧ (dda_kPath m k).Adj r1 r2) := fun h => h.2.1 h1.1
          rw [if_pos (hadj_iff.mpr (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
        · by_cases h2 : c1 = c2 ∧ (dda_kPath m k).Adj r1 r2
          · rw [if_pos (hadj_iff.mpr (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
          · have hG' : ¬(dda_kGrid m k).Adj (idx r1 c1) (idx r2 c2) := by rw [hadj_iff]; tauto
            simp [hG', h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun c1 _ => ?_
        rw [Finset.sum_eq_single r1]
        · simp
        · intro r2 _ hne; simp [Ne.symm hne]
        · simp
      · calc ∑ r1 : Fin m, ∑ c1 : Fin m, ∑ r2 : Fin m, ∑ c2 : Fin m,
              (if c1 = c2 ∧ (dda_kPath m k).Adj r1 r2 then (y r1 c1 - y r2 c2) ^ 2 else 0)
            = ∑ r1 : Fin m, ∑ c1 : Fin m, ∑ r2 : Fin m,
              (if (dda_kPath m k).Adj r1 r2 then (y r1 c1 - y r2 c1) ^ 2 else 0) :=
              Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun c1 _ =>
                Finset.sum_congr rfl fun r2 _ => by
                  rw [Finset.sum_eq_single c1]
                  · simp
                  · intro c2 _ hne; simp [Ne.symm hne]
                  · simp
          _ = ∑ c1 : Fin m, ∑ r1 : Fin m, ∑ r2 : Fin m,
              (if (dda_kPath m k).Adj r1 r2 then (y r1 c1 - y r2 c1) ^ 2 else 0) := Finset.sum_comm
    dsimp [Erow, Ecol]; linarith
  have hcomb : ∑ i : Fin (m * m), ((dda_kGrid m k).degree i : ℝ) * (x i) ^ 2 ≤
      20160 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2 * (Erow + Ecol) := by
    have h1 : ∑ r : Fin m, ∑ c : Fin m, d1 r * d1 c * (y r c) ^ 2 ≤
        2 * (k : ℝ) * (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * (Erow + Ecol) := by linarith [hpyth, hrow_bd, hcol_bd]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / (k : ℝ) by positivity)
    have h3 : (4 / (k : ℝ)) * (2 * (k : ℝ) * (2520 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2) * (Erow + Ecol)) =
        20160 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2 * (Erow + Ecol) := by field_simp [hk_pos.ne']; ring
    linarith [hshift, hwt_cmp, h2, h3]
  have hmul := mul_le_mul_of_nonneg_left hcomb
    (show 0 ≤ (1 / 20160 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 by positivity)
  have hcancel : (1 / 20160 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 *
      (20160 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2 * (Erow + Ecol)) = Erow + Ecol := by
    field_simp [hm_pos.ne', hk_pos.ne']
  rw [hcancel, hE_eq] at hmul; exact hmul

/-- Spectral gap lower bound for dda_kGrid m k and dda_kTorus m k for ALL 1 <= k < m. -/
lemma dda_kGrid_or_torus_gap_all {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k < m)
    (G : SimpleGraph (Fin (m * m))) [instG : DecidableRel G.Adj]
    (hG : G = dda_kGrid m k ∨ G = dda_kTorus m k) :
    G.Connected ∧ (1 / 100800 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤
      1 - dda_sigma2 (by nlinarith : 2 ≤ m * m) (dda_modStoch G) := by
  have hn : 2 ≤ m * m := by nlinarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hG_info : G.Connected ∧ (∀ v : Fin (m * m), 2 * k ≤ G.degree v ∧ G.degree v ≤ 4 * k) ∧
      (1 / 40320 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤
        (dda_normLap_herm G).eigenvalues₀ ⟨m * m - 2, by rw [Fintype.card_fin]; omega⟩ := by
    rcases hG with rfl | rfl
    · have hinst : instG = dda_kGrid_dec m k := Subsingleton.elim _ _
      cases hinst
      have hconn := dda_kGrid_conn hm hk
      have hdeg := dda_deg_pos_of_conn hn hconn
      refine ⟨hconn, dda_kGrid_deg_bounds hm hk hkm, ?_⟩
      have hlb := dda_lap_lam_nm1_ge_of_poincare hn (dda_kGrid m k) hdeg
        (fun x hx => dda_kGrid_poincare_all hm hk hkm x hx)
      have : (1 / 40320 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤
          (1 / 20160 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      linarith
    · have hinst : instG = dda_kTorus_dec m k := Subsingleton.elim _ _
      cases hinst
      have hconn := dda_kTorus_conn hm hk
      have hdeg := dda_deg_pos_of_conn hn hconn
      refine ⟨hconn, dda_kTorus_deg_bounds hm hk hkm, ?_⟩
      have hsub : dda_kGrid m k ≤ dda_kTorus m k := fun a b h => by
        rcases h with ⟨hr, hc, hd⟩ | ⟨hc, hr, hd⟩
        · left; exact ⟨hr, hc, le_trans (min_le_left _ _) hd⟩
        · right; exact ⟨hc, hr, le_trans (min_le_left _ _) hd⟩
      have hdegH := dda_deg_pos_of_conn hn (dda_kGrid_conn hm hk)
      have hdr : ∀ v : Fin (m * m), ((dda_kTorus m k).degree v : ℝ) ≤ 2 * ((dda_kGrid m k).degree v : ℝ) := by
        intro v
        have h1 := (dda_kTorus_deg_bounds hm hk hkm v).2
        have h2 := (dda_kGrid_deg_bounds hm hk hkm v).1
        exact_mod_cast (by omega : (dda_kTorus m k).degree v ≤ 2 * (dda_kGrid m k).degree v)
      have hpoin := dda_poincare_supergraph hn hsub hdegH (by positivity) (by norm_num) hdr
        (fun x hx => dda_kGrid_poincare_all hm hk hkm x hx)
      have hlb := dda_lap_lam_nm1_ge_of_poincare hn (dda_kTorus m k) hdeg hpoin
      have heq : (1 / 20160 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 / 2 =
          (1 / 40320 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 := by ring
      linarith
  obtain ⟨hconn, hdeg_b, hlam_lb⟩ := hG_info
  refine ⟨hconn, ?_⟩
  have hdeg := dda_deg_pos_of_conn hn hconn
  have hdmin_ge : 2 * (k : ℝ) ≤ dda_dmin (by omega) G := by
    unfold dda_dmin; exact_mod_cast (Finset.le_inf' _ _ fun v _ => (hdeg_b v).1)
  have hdmax_le : dda_dmax G ≤ 4 * (k : ℝ) := by
    unfold dda_dmax; exact_mod_cast (Finset.sup_le fun v _ => (hdeg_b v).2)
  have hd_pos : 0 < dda_dmax G + 1 := by unfold dda_dmax; positivity
  by_cases hkm2 : k ^ 2 ≤ m
  · have hl6 := aux_prove_claim_6 (m * m) hn G hconn
    have heigs := dda_normLap_eig_bounds hn G hdeg
    have hbr1 : 1 - dda_dmin (by omega) G / (dda_dmax G + 1) *
        (dda_normLap_herm G).eigenvalues₀ ⟨m * m - 2, by rw [Fintype.card_fin]; omega⟩ ≤
        1 - (1 / 100800 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      have hratio : (2 / 5 : ℝ) ≤ dda_dmin (by omega) G / (dda_dmax G + 1) := by
        rw [div_le_div_iff₀ (by norm_num) hd_pos]
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hmul := mul_le_mul hratio hlam_lb (by positivity) (by unfold dda_dmin; positivity)
      linarith [hmul, (show (2 / 5 : ℝ) * ((1 / 40320 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2) =
        (1 / 100800 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 by ring)]
    have hbr2 : dda_dmax G / (dda_dmax G + 1) *
        (dda_normLap_herm G).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ - 1 ≤
        1 - (1 / 100800 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      have hlam1 : (dda_normLap_herm G).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ 2 := (heigs.1 _).2
      have hmax_nn : 0 ≤ dda_dmax G := by unfold dda_dmax; positivity
      have hstep : dda_dmax G / (dda_dmax G + 1) *
          (dda_normLap_herm G).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ - 1 ≤
          1 - 2 / (dda_dmax G + 1) := by
        have h1 := mul_le_mul_of_nonneg_left hlam1 (div_nonneg hmax_nn hd_pos.le)
        have h2 : dda_dmax G / (dda_dmax G + 1) * 2 - 1 = 1 - 2 / (dda_dmax G + 1) := by
          field_simp [hd_pos.ne']; ring
        linarith
      have hkm3 : (k : ℝ) ^ 3 ≤ (m : ℝ) ^ 2 := by
        have : k ^ 3 ≤ m ^ 2 := by nlinarith
        exact_mod_cast this
      have hcmp : (1 / 100800 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 2 / (dda_dmax G + 1) := by
        have h1 : 2 / (5 * (k : ℝ)) ≤ 2 / (dda_dmax G + 1) := by
          apply div_le_div_of_nonneg_left (by norm_num) hd_pos
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        have h2 : (1 / 100800 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 2 / (5 * (k : ℝ)) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) (by positivity)]; nlinarith
        exact le_trans h2 h1
      linarith
    linarith [hl6, max_le hbr1 hbr2]
  · -- k^2 > m and k < m => k >= 2, m >= 3 => dmax(H) >= 2 => quadratic form >= -4/5!
    have hk2 : 2 ≤ k := by nlinarith
    have hq_lb : ∀ v : Fin (m * m) → ℝ, -(4 / 5 : ℝ) * ∑ i : Fin (m * m), (v i) ^ 2 ≤
        ∑ i : Fin (m * m), v i * ((dda_modStoch G).mulVec v) i := by
      rcases hG with rfl | rfl
      · have hd2 : (2 : ℝ) ≤ dda_dmax (dda_kPath m k) := by
          unfold dda_dmax
          have h := le_trans (dda_kPath_deg_bounds hm hk hkm (⟨0, by omega⟩ : Fin m)).1
            (Finset.le_sup (f := fun r : Fin m => (dda_kPath m k).degree r) (Finset.mem_univ (⟨0, by omega⟩ : Fin m)))
          exact_mod_cast (by omega : 2 ≤ _)
        exact dda_cart_quad_lb hm (dda_kPath m k) (dda_kGrid m k)
          (fun i j => by simp [dda_kGrid, dda_kPath, Fin.ext_iff]) hd2 (dda_kPath_quad_lb hm hk hkm)
      · have hd2 : (2 : ℝ) ≤ dda_dmax (dda_kCycle m k) := by
          unfold dda_dmax
          have h := le_trans (dda_kCycle_deg_bounds hm hk hkm (⟨0, by omega⟩ : Fin m)).1
            (Finset.le_sup (f := fun r : Fin m => (dda_kCycle m k).degree r) (Finset.mem_univ (⟨0, by omega⟩ : Fin m)))
          exact_mod_cast (by omega : 2 ≤ _)
        exact dda_cart_quad_lb hm (dda_kCycle m k) (dda_kTorus m k)
          (fun i j => by simp [dda_kTorus, dda_kCycle, Fin.ext_iff]) hd2 (dda_kCycle_quad_lb hm hk hkm)
    have hsig := dda_modStoch_sigma2_le_of_quad_lb hn G hconn (by norm_num : (0 : ℝ) ≤ 4 / 5) hq_lb
    have hratio : (2 / 5 : ℝ) ≤ dda_dmin (by omega) G / (dda_dmax G + 1) := by
      rw [div_le_div_iff₀ (by norm_num) hd_pos]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hbr1 : 1 - dda_dmin (by omega) G / (dda_dmax G + 1) *
        (dda_normLap_herm G).eigenvalues₀ ⟨m * m - 2, by rw [Fintype.card_fin]; omega⟩ ≤
        1 - (1 / 100800 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      have hmul := mul_le_mul hratio hlam_lb (by positivity) (by unfold dda_dmin; positivity)
      linarith [hmul, (show (2 / 5 : ℝ) * ((1 / 40320 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2) =
        (1 / 100800 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 by ring)]
    have hbr2 : (4 / 5 : ℝ) ≤ 1 - (1 / 100800 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      have : (k : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hm_pos)]
        exact_mod_cast pow_le_pow_left₀ (by omega) hkm.le 2
      rw [mul_div_assoc]; linarith
    linarith [hsig, max_le hbr1 hbr2]

-- === MODULE: M08_Part.lean ===
/-- Corollary 1 (a) (Section 3.2): Asymptotic convergence rate on all admissible
    k-connected paths and cycles (1 <= k < n) using P_n(G), on-X Lipschitz (L433),
    explicit subgradient bound (L444), and exact Theorem 2 stepsize (t >= 1). -/
def claim_4 : Prop :=
  ∃ (C : ℝ) (T0 : ℕ), 0 < C ∧ 1 ≤ T0 ∧
    ∀ (n k d : ℕ) (hn : 2 ≤ n), 1 ≤ k → k < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (G = dda_kPath n k ∨ G = dda_kCycle n k) →
      ∀ (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
        (X : Set (EuclideanSpace ℝ (Fin d)))
        (psi : EuclideanSpace ℝ (Fin d) → ℝ)
        (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        dda_IsProxSetup nrm X psi grad_psi →
        ∀ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L R : ℝ), 0 < L → 0 < R →
        (∀ i, ConvexOn ℝ Set.univ (f i)) →
        (∀ i, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ L * nrm (a - b)) →
        (∀ i, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ L) →
        let P := dda_modStoch G
        ∀ (alpha : ℕ → ℝ),
          (∀ t : ℕ, 1 ≤ t → alpha t = R * Real.sqrt (1 - dda_sigma2 hn P) /
            (4 * L * Real.sqrt (t : ℝ))) →
        ∀ (x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)),
          dda_IsDDARunFrom1 X psi f P alpha x z g →
          ∀ (T : ℕ), T0 ≤ T →
          ∀ x_star ∈ X, psi x_star ≤ R ^ 2 →
          ∀ i : Fin n,
            dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star ≤
              C * (R * L / Real.sqrt T) * ((n : ℝ) * Real.log ((T : ℝ) * (n : ℝ)) / (k : ℝ))

theorem prove_claim_4 : claim_4 := by
  refine ⟨8 * Real.sqrt 15120, 1, by positivity, le_rfl, ?_⟩
  intro n k d hn hk hk_lt G instG hG nrm X psi grad_psi hp f L R hL hR hconv hlip hsg P alpha halpha x z g hrun T hT x_star hx_star hpsi_le i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hgap_lb : (1 / 15120 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 1 - dda_sigma2 hn P := by
    rcases hG with rfl | rfl
    · have hinst : instG = dda_kPath_dec n k := Subsingleton.elim _ _
      cases hinst
      exact dda_kPath_gap_all hn hk hk_lt
    · have hinst : instG = dda_kCycle_dec n k := Subsingleton.elim _ _
      cases hinst
      exact dda_kCycle_gap_all hn hk hk_lt
  have hsig_lt : dda_sigma2 hn P < 1 := by
    have : 0 < (1 / 15120 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by positivity
    linarith
  have hconv_thm := prove_claim_3 n d hn nrm X psi grad_psi hp f L R hL hR hconv hlip hsg P
    (dda_modStoch_ds G) hsig_lt alpha halpha x z g hrun T hT x_star hx_star hpsi_le i
  have hlog_le : Real.log ((T : ℝ) * Real.sqrt n) ≤ Real.log ((T : ℝ) * (n : ℝ)) := by
    apply Real.log_le_log (mul_pos (Nat.cast_pos.mpr hT) (Real.sqrt_pos.mpr hn_pos))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [Real.sqrt_le_iff]; refine ⟨Nat.cast_nonneg _, ?_⟩
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hlog_nn : 0 ≤ Real.log ((T : ℝ) * Real.sqrt n) := Real.log_nonneg (by
    have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have h2 : (1 : ℝ) ≤ Real.sqrt n := by rw [Real.le_sqrt zero_le_one hn_pos.le]; norm_cast; omega
    nlinarith)
  have hinv_le : 1 / Real.sqrt (1 - dda_sigma2 hn P) ≤ Real.sqrt 15120 * (n : ℝ) / (k : ℝ) := by
    have hg_pos : 0 < 1 - dda_sigma2 hn P := by linarith
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hg_pos)]
    have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt 15120 * (n : ℝ) / (k : ℝ) * Real.sqrt (1 - dda_sigma2 hn P)) ^ 2 := by
      rw [one_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15120),
        Real.sq_sqrt hg_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hgap_lb (show 0 ≤ 15120 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 by positivity)
      have heq : 15120 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 * ((1 / 15120 : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ^ 2) = 1 := by
        field_simp [hn_pos.ne', hk_pos.ne']
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  calc dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star
      ≤ 8 * (R * L / Real.sqrt T) * (Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt (1 - dda_sigma2 hn P)) := hconv_thm
    _ ≤ 8 * (R * L / Real.sqrt T) * (Real.log ((T : ℝ) * (n : ℝ)) * (Real.sqrt 15120 * (n : ℝ) / (k : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_eq_mul_one_div]
        exact mul_le_mul hlog_le hinv_le (by positivity) (le_trans hlog_nn hlog_le)
    _ = 8 * Real.sqrt 15120 * (R * L / Real.sqrt T) * ((n : ℝ) * Real.log ((T : ℝ) * (n : ℝ)) / (k : ℝ)) := by ring

/-! ### Claim 9: Corollary 1 (b) (k-connected sqrt(n) x sqrt(n) grids, strict `< k` per L1633) -/

/-- Corollary 1 (b) (Section 3.2): Asymptotic convergence rate on all admissible
    k-connected m x m grids and tori (2 <= k <= m) with strict `< k` axis-aligned edge
    distance (dist_notes.tex L1633), using P_n(G), on-X Lipschitz (L433), explicit
    subgradient bound (L444), and exact Theorem 2 stepsize (t >= 1). -/
def claim_5 : Prop :=
  ∃ (C : ℝ) (T0 : ℕ), 0 < C ∧ 1 ≤ T0 ∧
    ∀ (m k d : ℕ) (hm : 2 ≤ m), 2 ≤ k → k ≤ m →
    ∀ (G : SimpleGraph (Fin (m * m))) [DecidableRel G.Adj],
      (G = dda_kGridLt m k ∨ G = dda_kTorusLt m k) →
      ∀ (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
        (X : Set (EuclideanSpace ℝ (Fin d)))
        (psi : EuclideanSpace ℝ (Fin d) → ℝ)
        (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        dda_IsProxSetup nrm X psi grad_psi →
        ∀ (f : Fin (m * m) → EuclideanSpace ℝ (Fin d) → ℝ) (L R : ℝ), 0 < L → 0 < R →
        (∀ i, ConvexOn ℝ Set.univ (f i)) →
        (∀ i, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ L * nrm (a - b)) →
        (∀ i, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ L) →
        let P := dda_modStoch G
        ∀ (alpha : ℕ → ℝ),
          (∀ t : ℕ, 1 ≤ t → alpha t = R * Real.sqrt (1 - dda_sigma2 (by nlinarith : 2 ≤ m * m) P) /
            (4 * L * Real.sqrt (t : ℝ))) →
        ∀ (x z g : ℕ → Fin (m * m) → EuclideanSpace ℝ (Fin d)),
          dda_IsDDARunFrom1 X psi f P alpha x z g →
          ∀ (T : ℕ), T0 ≤ T →
          ∀ x_star ∈ X, psi x_star ≤ R ^ 2 →
          ∀ i : Fin (m * m),
            dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star ≤
              C * (R * L / Real.sqrt T) *
                (Real.sqrt ((m * m : ℕ) : ℝ) * Real.log ((T : ℝ) * ((m * m : ℕ) : ℝ)) / (k : ℝ))

theorem prove_claim_5 : claim_5 := by
  refine ⟨16 * Real.sqrt 100800, 1, by positivity, le_rfl, ?_⟩
  intro m k d hm hk hkm G instG hG nrm X psi grad_psi hp f L R hL hR hconv hlip hsg P alpha halpha x z g hrun T hT x_star hx_star hpsi_le i
  have hn : 2 ≤ m * m := by nlinarith
  have hk1_ge : 1 ≤ k - 1 := by omega
  have hk1_lt : k - 1 < m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr hk1_ge
  have hn_pos : (0 : ℝ) < (m * m : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsqn : Real.sqrt ((m * m : ℕ) : ℝ) = (m : ℝ) := by
    push_cast; rw [← sq, Real.sqrt_sq hm_pos.le]
  have hG_or : G = dda_kGrid m (k - 1) ∨ G = dda_kTorus m (k - 1) := by
    simpa [dda_kGridLt, dda_kTorusLt] using hG
  have hgap_r : (1 / 100800 : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 1 - dda_sigma2 hn P := by
    rcases hG_or with rfl | rfl
    · have hinst : instG = dda_kGrid_dec m (k - 1) := Subsingleton.elim _ _
      cases hinst
      exact (dda_kGrid_or_torus_gap_all hm hk1_ge hk1_lt (dda_kGrid m (k - 1)) (Or.inl rfl)).2
    · have hinst : instG = dda_kTorus_dec m (k - 1) := Subsingleton.elim _ _
      cases hinst
      exact (dda_kGrid_or_torus_gap_all hm hk1_ge hk1_lt (dda_kTorus m (k - 1)) (Or.inr rfl)).2
  have hgap_lb : (1 / 403200 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 1 - dda_sigma2 hn P := by
    have hk_le : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - 1))
    have hsq_le : (k : ℝ) ^ 2 ≤ 4 * ((k - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hcmp : (1 / 403200 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤
        (1 / 100800 : ℝ) * ((k - 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _); linarith
    exact hcmp.trans hgap_r
  have hsig_lt : dda_sigma2 hn P < 1 := by
    have : 0 < (1 / 403200 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2 := by positivity
    linarith
  have hconv_thm := prove_claim_3 (m * m) d hn nrm X psi grad_psi hp f L R hL hR hconv hlip hsg P
    (dda_modStoch_ds G) hsig_lt alpha halpha x z g hrun T hT x_star hx_star hpsi_le i
  have hlog_le : Real.log ((T : ℝ) * Real.sqrt ((m * m : ℕ) : ℝ)) ≤
      Real.log ((T : ℝ) * ((m * m : ℕ) : ℝ)) := by
    apply Real.log_le_log (mul_pos (Nat.cast_pos.mpr hT) (Real.sqrt_pos.mpr hn_pos))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [Real.sqrt_le_iff]; refine ⟨Nat.cast_nonneg _, ?_⟩
    have h1n : (1 : ℝ) ≤ (m * m : ℕ) := by exact_mod_cast (by omega : 1 ≤ m * m)
    nlinarith
  have hlog_nn : 0 ≤ Real.log ((T : ℝ) * Real.sqrt ((m * m : ℕ) : ℝ)) := Real.log_nonneg (by
    have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have h2 : (1 : ℝ) ≤ Real.sqrt ((m * m : ℕ) : ℝ) := by
      rw [Real.le_sqrt zero_le_one hn_pos.le]; norm_cast; omega
    nlinarith)
  have hinv_le : 1 / Real.sqrt (1 - dda_sigma2 hn P) ≤ 2 * Real.sqrt 100800 * (m : ℝ) / (k : ℝ) := by
    have hg_pos : 0 < 1 - dda_sigma2 hn P := by linarith
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hg_pos)]
    have hsq : (1 : ℝ) ^ 2 ≤ (2 * Real.sqrt 100800 * (m : ℝ) / (k : ℝ) * Real.sqrt (1 - dda_sigma2 hn P)) ^ 2 := by
      rw [one_pow, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 100800),
        Real.sq_sqrt hg_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hgap_lb (show 0 ≤ 403200 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2 by positivity)
      have heq : 403200 * (m : ℝ) ^ 2 / (k : ℝ) ^ 2 * ((1 / 403200 : ℝ) * (k : ℝ) ^ 2 / (m : ℝ) ^ 2) = 1 := by
        field_simp [hm_pos.ne', hk_pos.ne']
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  rw [hsqn]
  calc dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star
      ≤ 8 * (R * L / Real.sqrt T) * (Real.log ((T : ℝ) * Real.sqrt ((m * m : ℕ) : ℝ)) / Real.sqrt (1 - dda_sigma2 hn P)) := hconv_thm
    _ ≤ 8 * (R * L / Real.sqrt T) * (Real.log ((T : ℝ) * ((m * m : ℕ) : ℝ)) * (2 * Real.sqrt 100800 * (m : ℝ) / (k : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_eq_mul_one_div]
        exact mul_le_mul hlog_le hinv_le (by positivity) (le_trans hlog_nn hlog_le)
    _ = 16 * Real.sqrt 100800 * (R * L / Real.sqrt T) * ((m : ℝ) * Real.log ((T : ℝ) * ((m * m : ℕ) : ℝ)) / (k : ℝ)) := by ring

/-! ### Claim 10: Corollary 1 (c) (Random geometric graphs on [0,1)^2) -/

/-- Random geometric graph on points p : Fin n -> R x R with connectivity radius r. -/
def dda_rgg {n : ℕ} (p : Fin n → ℝ × ℝ) (r : ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((p i).1 - (p j).1) ^ 2 + ((p i).2 - (p j).2) ^ 2 ≤ r ^ 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, by linarith [h.2]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance dda_rgg_dec {n : ℕ} (p : Fin n → ℝ × ℝ) (r : ℝ) :
    DecidableRel (dda_rgg p r).Adj := Classical.decRel _

/-- Uniform product probability measure on ([0,1)^2)^n. -/
noncomputable def dda_rggMeasure (n : ℕ) : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
  MeasureTheory.Measure.pi fun _ : Fin n =>
    (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)).prod
      (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1))

/-- Corollary 1 (c) (Section 3.2): High-probability convergence rate on random geometric graphs
    with lazy random walk communication matrix (1/2)(I + P_n(G)) (L1694). -/
def claim_6 : Prop :=
  ∀ (eps c0 : ℝ), 0 < eps → 0 < c0 →
    ∃ (C : ℝ) (eta : ℕ → ℝ),
      0 < C ∧
      Filter.Tendsto eta Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (r : ℝ),
        c0 * Real.sqrt ((Real.log (n : ℝ)) ^ (1 + eps) / (n : ℝ)) ≤ r →
        ∃ S : Set (Fin n → ℝ × ℝ),
          MeasurableSet S ∧
          1 - eta n ≤ (dda_rggMeasure n S).toReal ∧
          ∀ p ∈ S,
            let G := dda_rgg p r
            let P := dda_lazyStoch G
            G.Connected ∧
            dda_sigma2 hn P < 1 ∧
            ∀ (d : ℕ)
              (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
              (X : Set (EuclideanSpace ℝ (Fin d)))
              (psi : EuclideanSpace ℝ (Fin d) → ℝ)
              (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
              dda_IsProxSetup nrm X psi grad_psi →
              ∀ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L R : ℝ), 0 < L → 0 < R →
              (∀ i, ConvexOn ℝ Set.univ (f i)) →
              (∀ i, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ L * nrm (a - b)) →
              (∀ i, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ L) →
              ∀ (alpha : ℕ → ℝ),
                (∀ t : ℕ, 1 ≤ t → alpha t = R * Real.sqrt (1 - dda_sigma2 hn P) /
                  (4 * L * Real.sqrt (t : ℝ))) →
              ∀ (x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)),
                dda_IsDDARunFrom1 X psi f P alpha x z g →
                ∀ (T : ℕ), 1 ≤ T →
                ∀ x_star ∈ X, psi x_star ≤ R ^ 2 →
                ∀ i : Fin n,
                  dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star ≤
                    C * (R * L / Real.sqrt T) *
                      (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log ((T : ℝ) * (n : ℝ)))

lemma dda_rgg_unit_prob :
    MeasureTheory.IsProbabilityMeasure
      ((MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1))) := by
  haveI : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by
      rw [MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
      norm_num⟩
  exact inferInstance

private lemma dda_rgg_mgf_bound (n M : ℕ) (hM : 1 ≤ M) (c : Fin M × Fin M) (t : ℝ) :
    let cell : Set (ℝ × ℝ) :=
      Set.Ico ((c.1.val : ℝ) / M) (((c.1.val : ℝ) + 1) / M) ×ˢ
      Set.Ico ((c.2.val : ℝ) / M) (((c.2.val : ℝ) + 1) / M)
    let cnt : (Fin n → ℝ × ℝ) → ℝ := fun p => ∑ i : Fin n, if p i ∈ cell then (1 : ℝ) else 0
    let nu : ℝ := (n : ℝ) / (M : ℝ) ^ 2
    ∫⁻ p, ENNReal.ofReal (Real.exp (t * cnt p)) ∂(dda_rggMeasure n) ≤
      ENNReal.ofReal (Real.exp (nu * (Real.exp t - 1))) := by
  intro cell cnt nu
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let mu1 := (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)).prod
    (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1))
  haveI : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by
      rw [MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
      norm_num⟩
  haveI : MeasureTheory.IsProbabilityMeasure mu1 := dda_rgg_unit_prob
  haveI : MeasureTheory.IsProbabilityMeasure (dda_rggMeasure n) := by
    unfold dda_rggMeasure; exact inferInstance
  have hcell_meas : MeasurableSet cell := measurableSet_Ico.prod measurableSet_Ico
  have hcell_sub : cell ⊆ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
    intro z hz
    constructor
    · refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hM_pos.le) hz.1.1, lt_of_lt_of_le hz.1.2 ?_⟩
      rw [div_le_one hM_pos]; exact_mod_cast c.1.isLt
    · refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hM_pos.le) hz.2.1, lt_of_lt_of_le hz.2.2 ?_⟩
      rw [div_le_one hM_pos]; exact_mod_cast c.2.isLt
  have hcell_prob : mu1 cell = ENNReal.ofReal (1 / (M : ℝ) ^ 2) := by
    have h1 : ∀ a : Fin M,
        (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1))
          (Set.Ico ((a.val : ℝ) / M) (((a.val : ℝ) + 1) / M)) = ENNReal.ofReal (1 / (M : ℝ)) := by
      intro a
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Ico]
      have hsub : Set.Ico ((a.val : ℝ) / M) (((a.val : ℝ) + 1) / M) ⊆ Set.Ico (0 : ℝ) 1 := by
        intro u hu
        refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hM_pos.le) hu.1, lt_of_lt_of_le hu.2 ?_⟩
        rw [div_le_one hM_pos]; exact_mod_cast a.isLt
      rw [Set.inter_eq_left.mpr hsub, Real.volume_Ico]
      congr 1; ring
    change mu1 (Set.Ico ((c.1.val : ℝ) / M) (((c.1.val : ℝ) + 1) / M) ×ˢ
      Set.Ico ((c.2.val : ℝ) / M) (((c.2.val : ℝ) + 1) / M)) = ENNReal.ofReal (1 / (M : ℝ) ^ 2)
    rw [MeasureTheory.Measure.prod_prod, h1 c.1, h1 c.2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hcompl_prob : mu1 cellᶜ = ENNReal.ofReal (1 - 1 / (M : ℝ) ^ 2) := by
    rw [MeasureTheory.measure_compl hcell_meas (MeasureTheory.measure_ne_top mu1 _),
        MeasureTheory.measure_univ, hcell_prob, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (by positivity)]
  let g1 : ℝ × ℝ → ENNReal := fun z => ENNReal.ofReal (Real.exp (t * if z ∈ cell then (1 : ℝ) else 0))
  have hg1_meas : Measurable g1 := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ?_))
    exact Measurable.ite hcell_meas measurable_const measurable_const
  have hg1_eq : ∀ z, g1 z = Set.indicator cell (fun _ => ENNReal.ofReal (Real.exp t)) z +
      Set.indicator cellᶜ (fun _ => (1 : ENNReal)) z := by
    intro z; dsimp [g1]; by_cases hz : z ∈ cell
    · simp [hz]
    · simp [hz]
  have hsingle : ∫⁻ z, g1 z ∂mu1 = ENNReal.ofReal (1 + (1 / (M : ℝ) ^ 2) * (Real.exp t - 1)) := by
    simp_rw [hg1_eq]
    rw [MeasureTheory.lintegral_add_left (measurable_const.indicator hcell_meas),
        MeasureTheory.lintegral_indicator_const hcell_meas,
        MeasureTheory.lintegral_indicator_const hcell_meas.compl,
        one_mul, hcell_prob, hcompl_prob,
        ← ENNReal.ofReal_mul (Real.exp_pos t).le,
        ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos t).le (by positivity))
          (sub_nonneg.mpr (by rw [div_le_one (sq_pos_of_pos hM_pos)]; exact_mod_cast (by nlinarith : 1 ≤ M ^ 2)))]
    congr 1; ring
  have hprod_fn : (fun p : Fin n → ℝ × ℝ => ENNReal.ofReal (Real.exp (t * cnt p))) =
      fun p => ∏ i : Fin n, g1 (p i) := by
    funext p
    dsimp [cnt, g1]
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  have hind : ProbabilityTheory.iIndepFun (fun i (p : Fin n → ℝ × ℝ) => g1 (p i)) (dda_rggMeasure n) :=
    ProbabilityTheory.iIndepFun_pi (fun _ => hg1_meas.aemeasurable)
  have hxm : ∀ i : Fin n, Measurable (fun p : Fin n → ℝ × ℝ => g1 (p i)) :=
    fun i => hg1_meas.comp (measurable_pi_apply i)
  rw [hprod_fn, ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind hxm]
  have heval : ∀ i : Fin n, ∫⁻ p, g1 (p i) ∂(dda_rggMeasure n) = ∫⁻ z, g1 z ∂mu1 := by
    intro i
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n => mu1) i).lintegral_comp hg1_meas
  simp_rw [heval, Finset.prod_const, Finset.card_fin, hsingle]
  have hbase_nn : 0 ≤ 1 + (1 / (M : ℝ) ^ 2) * (Real.exp t - 1) := by
    have hq1 : 1 / (M : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hM_pos)]; exact_mod_cast (by nlinarith : 1 ≤ M ^ 2)
    have hq0 : 0 ≤ 1 / (M : ℝ) ^ 2 := by positivity
    nlinarith [Real.exp_pos t]
  rw [← ENNReal.ofReal_pow hbase_nn]
  apply ENNReal.ofReal_le_ofReal
  calc (1 + (1 / (M : ℝ) ^ 2) * (Real.exp t - 1)) ^ n
      ≤ (Real.exp ((1 / (M : ℝ) ^ 2) * (Real.exp t - 1))) ^ n :=
        pow_le_pow_left₀ hbase_nn (by linarith [Real.add_one_le_exp ((1 / (M : ℝ) ^ 2) * (Real.exp t - 1))]) n
    _ = Real.exp ((n : ℝ) * ((1 / (M : ℝ) ^ 2) * (Real.exp t - 1))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (nu * (Real.exp t - 1)) := by dsimp [nu]; ring_nf

private lemma dda_rgg_cell_low_prob (n M : ℕ) (hM : 1 ≤ M) (c : Fin M × Fin M) :
    let cell : Set (ℝ × ℝ) :=
      Set.Ico ((c.1.val : ℝ) / M) (((c.1.val : ℝ) + 1) / M) ×ˢ
      Set.Ico ((c.2.val : ℝ) / M) (((c.2.val : ℝ) + 1) / M)
    let cnt : (Fin n → ℝ × ℝ) → ℝ := fun p => ∑ i : Fin n, if p i ∈ cell then (1 : ℝ) else 0
    let nu : ℝ := (n : ℝ) / (M : ℝ) ^ 2
    dda_rggMeasure n { p | cnt p < nu / 2 } ≤ ENNReal.ofReal (Real.exp (-nu / 8)) := by
  intro cell cnt nu
  have hnu_nn : 0 ≤ nu := by dsimp [nu]; positivity
  have hcnt_meas : Measurable cnt :=
    Finset.measurable_sum Finset.univ fun i _ =>
      Measurable.ite (measurable_pi_apply i (measurableSet_Ico.prod measurableSet_Ico))
        measurable_const measurable_const
  let t := -Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : { p | cnt p < nu / 2 } ⊆
      { p | ENNReal.ofReal (Real.exp (t * (nu / 2))) ≤ ENNReal.ofReal (Real.exp (t * cnt p)) } :=
    fun p hp => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (le_of_lt hp) (by linarith)))
  have hmkv := MeasureTheory.mul_meas_ge_le_lintegral (μ := dda_rggMeasure n)
    (f := fun p => ENNReal.ofReal (Real.exp (t * cnt p)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hcnt_meas)))
    (ENNReal.ofReal (Real.exp (t * (nu / 2))))
  have h1 := (mul_le_mul_right (MeasureTheory.measure_mono hsub) _).trans
    (hmkv.trans (dda_rgg_mgf_bound n M hM c t))
  have hmul := mul_le_mul_right h1 (ENNReal.ofReal (Real.exp (-(t * (nu / 2)))))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hmul
  refine hmul.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hexpt : Real.exp t = 1 / 2 := by
    dsimp [t]; rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  rw [hexpt]
  have hl2 : Real.log 2 ≤ 0.75 := (lt_trans Real.log_two_lt_d9 (by norm_num)).le
  have hprod := mul_le_mul_of_nonneg_left hl2 hnu_nn
  dsimp [t]; linarith

private lemma dda_rgg_cell_up_prob (n M : ℕ) (hM : 1 ≤ M) (c : Fin M × Fin M) :
    let cell : Set (ℝ × ℝ) :=
      Set.Ico ((c.1.val : ℝ) / M) (((c.1.val : ℝ) + 1) / M) ×ˢ
      Set.Ico ((c.2.val : ℝ) / M) (((c.2.val : ℝ) + 1) / M)
    let cnt : (Fin n → ℝ × ℝ) → ℝ := fun p => ∑ i : Fin n, if p i ∈ cell then (1 : ℝ) else 0
    let nu : ℝ := (n : ℝ) / (M : ℝ) ^ 2
    dda_rggMeasure n { p | 3 * nu / 2 < cnt p } ≤ ENNReal.ofReal (Real.exp (-nu / 10)) := by
  intro cell cnt nu
  have hnu_nn : 0 ≤ nu := by dsimp [nu]; positivity
  have hcnt_meas : Measurable cnt :=
    Finset.measurable_sum Finset.univ fun i _ =>
      Measurable.ite (measurable_pi_apply i (measurableSet_Ico.prod measurableSet_Ico))
        measurable_const measurable_const
  let t : ℝ := 1 / 2
  have hsub : { p | 3 * nu / 2 < cnt p } ⊆
      { p | ENNReal.ofReal (Real.exp (t * (3 * nu / 2))) ≤ ENNReal.ofReal (Real.exp (t * cnt p)) } :=
    fun p hp => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_of_lt hp) (by norm_num)))
  have hmkv := MeasureTheory.mul_meas_ge_le_lintegral (μ := dda_rggMeasure n)
    (f := fun p => ENNReal.ofReal (Real.exp (t * cnt p)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hcnt_meas)))
    (ENNReal.ofReal (Real.exp (t * (3 * nu / 2))))
  have h1 := (mul_le_mul_right (MeasureTheory.measure_mono hsub) _).trans
    (hmkv.trans (dda_rgg_mgf_bound n M hM c t))
  have hmul := mul_le_mul_right h1 (ENNReal.ofReal (Real.exp (-(t * (3 * nu / 2)))))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hmul
  refine hmul.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hexph : Real.exp (1 / 2 : ℝ) ≤ 1.65 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (1.65 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    exact le_of_sq_le_sq hsq (by norm_num)
  have hprod := mul_le_mul_of_nonneg_left hexph hnu_nn
  dsimp [t]; linarith

lemma dda_rgg_cell_bad_prob (n M : ℕ) (hM : 1 ≤ M) (c : Fin M × Fin M) :
    let cell : Set (ℝ × ℝ) :=
      Set.Ico ((c.1.val : ℝ) / M) (((c.1.val : ℝ) + 1) / M) ×ˢ
      Set.Ico ((c.2.val : ℝ) / M) (((c.2.val : ℝ) + 1) / M)
    let cnt : (Fin n → ℝ × ℝ) → ℝ := fun p => ∑ i : Fin n, if p i ∈ cell then (1 : ℝ) else 0
    let nu : ℝ := (n : ℝ) / (M : ℝ) ^ 2
    dda_rggMeasure n { p | cnt p < nu / 2 ∨ 3 * nu / 2 < cnt p } ≤
      ENNReal.ofReal (2 * Real.exp (-nu / 10)) := by
  intro cell cnt nu
  have hnu_nn : 0 ≤ nu := by dsimp [nu]; positivity
  have hlow := dda_rgg_cell_low_prob n M hM c
  have hup := dda_rgg_cell_up_prob n M hM c
  have hunion : { p | cnt p < nu / 2 ∨ 3 * nu / 2 < cnt p } =
      { p | cnt p < nu / 2 } ∪ { p | 3 * nu / 2 < cnt p } := rfl
  rw [hunion]
  calc dda_rggMeasure n ({ p | cnt p < nu / 2 } ∪ { p | 3 * nu / 2 < cnt p })
      ≤ dda_rggMeasure n { p | cnt p < nu / 2 } + dda_rggMeasure n { p | 3 * nu / 2 < cnt p } :=
        MeasureTheory.measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-nu / 8)) + ENNReal.ofReal (Real.exp (-nu / 10)) :=
        add_le_add hlow hup
    _ ≤ ENNReal.ofReal (Real.exp (-nu / 10)) + ENNReal.ofReal (Real.exp (-nu / 10)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))) le_rfl
    _ = ENNReal.ofReal (2 * Real.exp (-nu / 10)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring

lemma dda_rgg_edge_cs {n : ℕ} (s1 s2 : Finset (Fin n)) (d x : Fin n → ℝ)
    {nu : ℝ} (hnu_pos : 0 < nu) (hd_nn : ∀ i, 0 ≤ d i) (hd_ub : ∀ i, d i ≤ 122 * nu)
    (hw1_lb : nu ^ 2 / 8 ≤ ∑ i ∈ s1, d i) (hw2_lb : nu ^ 2 / 8 ≤ ∑ j ∈ s2, d j) :
    ((∑ i ∈ s1, d i * x i) / (∑ i ∈ s1, d i) - (∑ j ∈ s2, d j * x j) / (∑ j ∈ s2, d j)) ^ 2 ≤
      (952576 / nu ^ 2) * ∑ i ∈ s1, ∑ j ∈ s2, (x i - x j) ^ 2 := by
  let w1 := ∑ i ∈ s1, d i
  let w2 := ∑ j ∈ s2, d j
  have hw1_pos : 0 < w1 := lt_of_lt_of_le (by positivity) hw1_lb
  have hw2_pos : 0 < w2 := lt_of_lt_of_le (by positivity) hw2_lb
  have hdiff_eq : (∑ i ∈ s1, d i * x i) / w1 - (∑ j ∈ s2, d j * x j) / w2 =
      (∑ i ∈ s1, ∑ j ∈ s2, d i * d j * (x i - x j)) / (w1 * w2) := by
    have hA : ∑ i ∈ s1, ∑ j ∈ s2, (d i * x i) * d j = (∑ i ∈ s1, d i * x i) * w2 := by
      calc _ = ∑ i ∈ s1, (d i * x i) * w2 := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hB : ∑ i ∈ s1, ∑ j ∈ s2, d i * (d j * x j) = w1 * (∑ j ∈ s2, d j * x j) := by
      calc _ = ∑ i ∈ s1, d i * (∑ j ∈ s2, d j * x j) := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hnum : ∑ i ∈ s1, ∑ j ∈ s2, d i * d j * (x i - x j) =
        (∑ i ∈ s1, d i * x i) * w2 - w1 * (∑ j ∈ s2, d j * x j) := by
      rw [← hA, ← hB, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hnum]; field_simp [hw1_pos.ne', hw2_pos.ne']
  change ((∑ i ∈ s1, d i * x i) / w1 - (∑ j ∈ s2, d j * x j) / w2) ^ 2 ≤ _
  rw [hdiff_eq, div_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s1 ×ˢ s2)
    (fun pr => Real.sqrt (d pr.1 * d pr.2))
    (fun pr => Real.sqrt (d pr.1 * d pr.2) * (x pr.1 - x pr.2))
  have hl : ∑ pr ∈ s1 ×ˢ s2,
      Real.sqrt (d pr.1 * d pr.2) * (Real.sqrt (d pr.1 * d pr.2) * (x pr.1 - x pr.2)) =
      ∑ i ∈ s1, ∑ j ∈ s2, d i * d j * (x i - x j) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg (hd_nn i) (hd_nn j))]
  have hwt : ∑ pr ∈ s1 ×ˢ s2, Real.sqrt (d pr.1 * d pr.2) ^ 2 = w1 * w2 := by
    rw [Finset.sum_product]
    calc ∑ i ∈ s1, ∑ j ∈ s2, Real.sqrt (d i * d j) ^ 2
        = ∑ i ∈ s1, ∑ j ∈ s2, d i * d j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Real.sq_sqrt (mul_nonneg (hd_nn i) (hd_nn j))
      _ = ∑ i ∈ s1, d i * w2 := Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = w1 * w2 := (Finset.sum_mul _ _ _).symm
  have hr : ∑ pr ∈ s1 ×ˢ s2, (Real.sqrt (d pr.1 * d pr.2) * (x pr.1 - x pr.2)) ^ 2 ≤
      (122 * nu) ^ 2 * ∑ i ∈ s1, ∑ j ∈ s2, (x i - x j) ^ 2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hd_nn i) (hd_nn j))]
    have hdd : d i * d j ≤ (122 * nu) ^ 2 :=
      (mul_le_mul (hd_ub i) (hd_ub j) (hd_nn j) (by positivity)).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right hdd (sq_nonneg _)
  rw [hl, hwt] at hcs
  have hpw : 0 < w1 * w2 := mul_pos hw1_pos hw2_pos
  have hnum_bd : (∑ i ∈ s1, ∑ j ∈ s2, d i * d j * (x i - x j)) ^ 2 ≤
      (w1 * w2) * ((122 * nu) ^ 2 * ∑ i ∈ s1, ∑ j ∈ s2, (x i - x j) ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_left hr hpw.le)
  have hden_ge : nu ^ 4 / 64 ≤ w1 * w2 :=
    (show nu ^ 4 / 64 = (nu ^ 2 / 8) * (nu ^ 2 / 8) by ring) ▸
      mul_le_mul hw1_lb hw2_lb (by positivity) hw1_pos.le
  have hS_nn : 0 ≤ ∑ i ∈ s1, ∑ j ∈ s2, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ i ∈ s1, ∑ j ∈ s2, d i * d j * (x i - x j)) ^ 2 / (w1 * w2) ^ 2
      ≤ ((122 * nu) ^ 2 * ∑ i ∈ s1, ∑ j ∈ s2, (x i - x j) ^ 2) / (w1 * w2) := by
        rw [sq (w1 * w2), div_le_div_iff₀ (mul_pos hpw hpw) hpw]
        exact (mul_le_mul_of_nonneg_right hnum_bd hpw.le).trans_eq (by ring)
    _ ≤ ((122 * nu) ^ 2 * ∑ i ∈ s1, ∑ j ∈ s2, (x i - x j) ^ 2) / (nu ^ 4 / 64) :=
        div_le_div_of_nonneg_left (mul_nonneg (by positivity) hS_nn) (by positivity) hden_ge
    _ = (952576 / nu ^ 2) * ∑ i ∈ s1, ∑ j ∈ s2, (x i - x j) ^ 2 := by
        field_simp [hnu_pos.ne']; ring

-- === MODULE: M09_Part.lean ===
private lemma dda_rgg_poincare {n M : ℕ} (hM : 2 ≤ M)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {nu : ℝ} (hnu_pos : 0 < nu)
    (cellIdx : Fin n → Fin (M * M))
    (hVc_card : ∀ q : Fin (M * M),
      nu / 2 ≤ ((Finset.univ.filter (fun i : Fin n => cellIdx i = q)).card : ℝ) ∧
      ((Finset.univ.filter (fun i : Fin n => cellIdx i = q)).card : ℝ) ≤ 3 * nu / 2)
    (hdeg_b : ∀ i : Fin n, nu / 4 ≤ (G.degree i : ℝ) ∧ (G.degree i : ℝ) ≤ 122 * nu)
    (hadj_same_or_nbr : ∀ i j : Fin n, i ≠ j →
      (cellIdx i = cellIdx j ∨ (dda_kGrid M 1).Adj (cellIdx i) (cellIdx j)) → G.Adj i j)
    (x : Fin n → ℝ) (hzero : ∑ i : Fin n, (G.degree i : ℝ) * x i = 0) :
    (1 / (2 * (10 : ℝ) ^ 12 * (M : ℝ) ^ 2)) * ∑ i : Fin n, (G.degree i : ℝ) * (x i) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i - x j) ^ 2 else 0) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let Vc : Fin (M * M) → Finset (Fin n) := fun q => Finset.univ.filter (fun i => cellIdx i = q)
  let d : Fin n → ℝ := fun i => (G.degree i : ℝ)
  let w : Fin (M * M) → ℝ := fun q => ∑ i ∈ Vc q, d i
  let y : Fin (M * M) → ℝ := fun q => (∑ i ∈ Vc q, d i * x i) / w q
  have hw_b : ∀ q : Fin (M * M), nu ^ 2 / 8 ≤ w q ∧ w q ≤ 183 * nu ^ 2 := by
    intro q
    have ⟨hc1, hc2⟩ := hVc_card q
    constructor
    · calc nu ^ 2 / 8 = (nu / 2) * (nu / 4) := by ring
        _ ≤ ((Vc q).card : ℝ) * (nu / 4) := mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ = ∑ _i ∈ Vc q, (nu / 4) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ w q := Finset.sum_le_sum fun i _ => (hdeg_b i).1
    · calc w q ≤ ∑ _i ∈ Vc q, (122 * nu) := Finset.sum_le_sum fun i _ => (hdeg_b i).2
        _ = ((Vc q).card : ℝ) * (122 * nu) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * nu / 2) * (122 * nu) := mul_le_mul_of_nonneg_right hc2 (by positivity)
        _ = 183 * nu ^ 2 := by ring
  have hw_pos : ∀ q : Fin (M * M), 0 < w q := fun q => lt_of_lt_of_le (by positivity) (hw_b q).1
  have hpart : ∀ g : Fin n → ℝ, ∑ i : Fin n, g i = ∑ q : Fin (M * M), ∑ i ∈ Vc q, g i := by
    intro g
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp [Vc]
    · intro q1 _ q2 _ hne
      change Disjoint (Vc q1) (Vc q2)
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hdecomp : ∑ i : Fin n, d i * (x i) ^ 2 =
      (∑ q : Fin (M * M), ∑ i ∈ Vc q, d i * (x i - y q) ^ 2) +
      ∑ q : Fin (M * M), w q * (y q) ^ 2 := by
    rw [hpart (fun i => d i * (x i) ^ 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hsq : ∑ i ∈ Vc q, d i * (x i - y q) ^ 2 =
        (∑ i ∈ Vc q, d i * (x i) ^ 2) - 2 * y q * (∑ i ∈ Vc q, d i * x i) + w q * (y q) ^ 2 := by
      have ht : ∀ i : Fin n, d i * (x i - y q) ^ 2 =
          d i * (x i) ^ 2 - 2 * y q * (d i * x i) + d i * (y q) ^ 2 := fun _ => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ i ∈ Vc q, d i * (y q) ^ 2 = w q * (y q) ^ 2 := (Finset.sum_mul _ _ _).symm
      rw [h1]
    have hsum_dx : ∑ i ∈ Vc q, d i * x i = w q * y q := by dsimp [y]; field_simp [(hw_pos q).ne']
    rw [hsq, hsum_dx]; ring
  have hwithin : ∑ q : Fin (M * M), ∑ i ∈ Vc q, d i * (x i - y q) ^ 2 ≤
      119072 * ((1 / 2 : ℝ) * ∑ q : Fin (M * M), ∑ i ∈ Vc q, ∑ j ∈ Vc q, (x i - x j) ^ 2) := by
    have hcell : ∀ q : Fin (M * M), ∑ i ∈ Vc q, d i * (x i - y q) ^ 2 ≤
        59536 * ∑ i ∈ Vc q, ∑ j ∈ Vc q, (x i - x j) ^ 2 := by
      intro q
      have hident : 2 * w q * ∑ i ∈ Vc q, d i * (x i - y q) ^ 2 =
          ∑ i ∈ Vc q, ∑ j ∈ Vc q, d i * d j * (x i - x j) ^ 2 := by
        have ht : ∀ i j : Fin n, d i * d j * (x i - x j) ^ 2 =
            (d i * (x i - y q) ^ 2) * d j + d i * (d j * (x j - y q) ^ 2) -
            2 * ((d i * (x i - y q)) * (d j * (x j - y q))) := fun _ _ => by ring
        have hA : ∑ i ∈ Vc q, ∑ j ∈ Vc q, (d i * (x i - y q) ^ 2) * d j =
            (∑ i ∈ Vc q, d i * (x i - y q) ^ 2) * w q := by
          calc _ = ∑ i ∈ Vc q, (d i * (x i - y q) ^ 2) * w q :=
                Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ = _ := (Finset.sum_mul _ _ _).symm
        have hB : ∑ i ∈ Vc q, ∑ j ∈ Vc q, d i * (d j * (x j - y q) ^ 2) =
            w q * ∑ j ∈ Vc q, d j * (x j - y q) ^ 2 := by
          calc _ = ∑ i ∈ Vc q, d i * ∑ j ∈ Vc q, d j * (x j - y q) ^ 2 :=
                Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ = _ := (Finset.sum_mul _ _ _).symm
        have hzero_q : ∑ i ∈ Vc q, d i * (x i - y q) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          have hsd : ∑ i ∈ Vc q, d i * x i = w q * y q := by dsimp [y]; field_simp [(hw_pos q).ne']
          change ∑ i ∈ Vc q, d i * x i - w q * y q = 0
          rw [hsd, sub_self]
        have hC : ∑ i ∈ Vc q, ∑ j ∈ Vc q, (d i * (x i - y q)) * (d j * (x j - y q)) = 0 := by
          calc _ = ∑ i ∈ Vc q, (d i * (x i - y q)) * ∑ j ∈ Vc q, d j * (x j - y q) :=
                Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ = 0 := by simp [hzero_q]
        have hsum_eq : ∑ i ∈ Vc q, ∑ j ∈ Vc q, d i * d j * (x i - x j) ^ 2 =
            (∑ i ∈ Vc q, ∑ j ∈ Vc q, (d i * (x i - y q) ^ 2) * d j) +
            (∑ i ∈ Vc q, ∑ j ∈ Vc q, d i * (d j * (x j - y q) ^ 2)) -
            2 * (∑ i ∈ Vc q, ∑ j ∈ Vc q, (d i * (x i - y q)) * (d j * (x j - y q))) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => ht i j
        rw [hsum_eq, hA, hB, hC]; ring
      have hub : ∑ i ∈ Vc q, ∑ j ∈ Vc q, d i * d j * (x i - x j) ^ 2 ≤
          (122 * nu) ^ 2 * ∑ i ∈ Vc q, ∑ j ∈ Vc q, (x i - x j) ^ 2 := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hdd : d i * d j ≤ (122 * nu) ^ 2 :=
          (mul_le_mul (hdeg_b i).2 (hdeg_b j).2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
        exact mul_le_mul_of_nonneg_right hdd (sq_nonneg _)
      have hwl : nu ^ 2 / 4 ≤ 2 * w q := by linarith [(hw_b q).1]
      have hnn : 0 ≤ ∑ i ∈ Vc q, d i * (x i - y q) ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have h1 : (nu ^ 2 / 4) * ∑ i ∈ Vc q, d i * (x i - y q) ^ 2 ≤
          (122 * nu) ^ 2 * ∑ i ∈ Vc q, ∑ j ∈ Vc q, (x i - x j) ^ 2 :=
        (mul_le_mul_of_nonneg_right hwl hnn).trans (by rw [hident]; exact hub)
      have h2 : (122 * nu) ^ 2 = 59536 * (nu ^ 2 / 4) := by ring
      rw [h2] at h1
      have hqpos : 0 < nu ^ 2 / 4 := by positivity
      exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) hqpos
    calc ∑ q : Fin (M * M), ∑ i ∈ Vc q, d i * (x i - y q) ^ 2
        ≤ ∑ q : Fin (M * M), 59536 * ∑ i ∈ Vc q, ∑ j ∈ Vc q, (x i - x j) ^ 2 :=
          Finset.sum_le_sum fun q _ => hcell q
      _ = 119072 * ((1 / 2 : ℝ) * ∑ q : Fin (M * M), ∑ i ∈ Vc q, ∑ j ∈ Vc q, (x i - x j) ^ 2) := by
          rw [← Finset.mul_sum]; ring
  have hbetween : ∑ q : Fin (M * M), w q * (y q) ^ 2 ≤
      1766761758720 * (M : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * ∑ q1 : Fin (M * M), ∑ q2 : Fin (M * M),
          if (dda_kGrid M 1).Adj q1 q2 then ∑ i ∈ Vc q1, ∑ j ∈ Vc q2, (x i - x j) ^ 2 else 0) := by
    let g : Fin (M * M) → ℝ := fun q => ((dda_kGrid M 1).degree q : ℝ)
    have hg_ge : ∀ q : Fin (M * M), (2 : ℝ) ≤ g q := fun q => by
      dsimp [g]; exact_mod_cast (dda_kGrid_deg_bounds hM le_rfl (by omega : 1 < M) q).1
    have hWg_pos : 0 < ∑ q : Fin (M * M), g q := by
      have h0 := hg_ge ⟨0, by nlinarith⟩
      have h0p : 0 < g ⟨0, by nlinarith⟩ := by linarith
      exact lt_of_lt_of_le h0p
        (Finset.single_le_sum (f := g) (fun q _ => by linarith [hg_ge q])
          (Finset.mem_univ (⟨0, by nlinarith⟩ : Fin (M * M))))
    let mug : ℝ := (∑ q : Fin (M * M), g q * y q) / ∑ q : Fin (M * M), g q
    have hwy_zero : ∑ q : Fin (M * M), w q * y q = 0 := by
      have heq : ∀ q, w q * y q = ∑ i ∈ Vc q, d i * x i := fun q => by
        dsimp [y]; field_simp [(hw_pos q).ne']
      simp_rw [heq]; rw [← hpart (fun i => d i * x i)]; exact hzero
    have hshift : ∑ q : Fin (M * M), w q * (y q) ^ 2 ≤ ∑ q : Fin (M * M), w q * (y q - mug) ^ 2 := by
      have hexp : ∑ q : Fin (M * M), w q * (y q - mug) ^ 2 =
          ∑ q : Fin (M * M), w q * (y q) ^ 2 - 2 * mug * ∑ q : Fin (M * M), w q * y q +
          mug ^ 2 * ∑ q : Fin (M * M), w q := by
        have ht : ∀ q, w q * (y q - mug) ^ 2 =
            w q * (y q) ^ 2 - 2 * mug * (w q * y q) + mug ^ 2 * w q := fun _ => by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, hwy_zero]
      have hnn : 0 ≤ mug ^ 2 * ∑ q : Fin (M * M), w q :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun q _ => (hw_pos q).le)
      linarith
    have hmean_g : ∑ q : Fin (M * M), g q * (y q - mug) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      dsimp [mug]; field_simp [hWg_pos.ne']; ring
    have hcmp_w : ∑ q : Fin (M * M), w q * (y q - mug) ^ 2 ≤
        92 * nu ^ 2 * ∑ q : Fin (M * M), g q * (y q - mug) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      have h1 : w q ≤ 92 * nu ^ 2 * g q :=
        calc w q ≤ 183 * nu ^ 2 := (hw_b q).2
          _ ≤ 92 * nu ^ 2 * 2 := by linarith [sq_nonneg nu]
          _ ≤ 92 * nu ^ 2 * g q := mul_le_mul_of_nonneg_left (hg_ge q) (by positivity)
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (by ring)
    have hgrid_p := dda_kGrid_poincare (m := M) (k := 1) hM le_rfl (by omega : 1 ^ 2 ≤ M)
      (fun q => y q - mug) hmean_g
    simp only [Nat.cast_one, one_pow, mul_one] at hgrid_p
    have hgrid_p' : ∑ q : Fin (M * M), g q * (y q - mug) ^ 2 ≤
        20160 * (M : ℝ) ^ 2 * ((1 / 2 : ℝ) * ∑ q1 : Fin (M * M), ∑ q2 : Fin (M * M),
          if (dda_kGrid M 1).Adj q1 q2 then (y q1 - y q2) ^ 2 else 0) := by
      have hmul := mul_le_mul_of_nonneg_left hgrid_p (show 0 ≤ 20160 * (M : ℝ) ^ 2 by positivity)
      have hcancel : 20160 * (M : ℝ) ^ 2 * (1 / 20160 / (M : ℝ) ^ 2) = 1 := by field_simp [hM_pos.ne']
      have hsub : ∀ q1 q2, ((y q1 - mug) - (y q2 - mug)) ^ 2 = (y q1 - y q2) ^ 2 := fun _ _ => by ring
      simp_rw [hsub] at hmul
      calc ∑ q : Fin (M * M), g q * (y q - mug) ^ 2
          = 20160 * (M : ℝ) ^ 2 * (1 / 20160 / (M : ℝ) ^ 2 * ∑ q : Fin (M * M), g q * (y q - mug) ^ 2) := by
            rw [← mul_assoc, hcancel, one_mul]
        _ ≤ _ := hmul
    have hedge : ∀ q1 q2 : Fin (M * M), (y q1 - y q2) ^ 2 ≤
        (952576 / nu ^ 2) * ∑ i ∈ Vc q1, ∑ j ∈ Vc q2, (x i - x j) ^ 2 := fun q1 q2 =>
      dda_rgg_edge_cs (Vc q1) (Vc q2) d x hnu_pos (fun i => Nat.cast_nonneg _)
        (fun i => (hdeg_b i).2) (hw_b q1).1 (hw_b q2).1
    have hsum_e : ∑ q1 : Fin (M * M), ∑ q2 : Fin (M * M),
        (if (dda_kGrid M 1).Adj q1 q2 then (y q1 - y q2) ^ 2 else 0) ≤
        (952576 / nu ^ 2) * ∑ q1 : Fin (M * M), ∑ q2 : Fin (M * M),
          if (dda_kGrid M 1).Adj q1 q2 then ∑ i ∈ Vc q1, ∑ j ∈ Vc q2, (x i - x j) ^ 2 else 0 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q1 _ => Finset.sum_le_sum fun q2 _ => ?_
      split_ifs
      · exact hedge q1 q2
      · simp
    calc ∑ q : Fin (M * M), w q * (y q) ^ 2
        ≤ ∑ q : Fin (M * M), w q * (y q - mug) ^ 2 := hshift
      _ ≤ 92 * nu ^ 2 * ∑ q : Fin (M * M), g q * (y q - mug) ^ 2 := hcmp_w
      _ ≤ 92 * nu ^ 2 * (20160 * (M : ℝ) ^ 2 * ((1 / 2 : ℝ) * ∑ q1 : Fin (M * M), ∑ q2 : Fin (M * M),
            if (dda_kGrid M 1).Adj q1 q2 then (y q1 - y q2) ^ 2 else 0)) :=
          mul_le_mul_of_nonneg_left hgrid_p' (by positivity)
      _ ≤ 92 * nu ^ 2 * (20160 * (M : ℝ) ^ 2 * ((1 / 2 : ℝ) * ((952576 / nu ^ 2) *
            ∑ q1 : Fin (M * M), ∑ q2 : Fin (M * M),
              if (dda_kGrid M 1).Adj q1 q2 then ∑ i ∈ Vc q1, ∑ j ∈ Vc q2, (x i - x j) ^ 2 else 0))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsum_e (by norm_num)
      _ = _ := by field_simp [hnu_pos.ne']; ring
  have hE_comb :
      (∑ q : Fin (M * M), ∑ i ∈ Vc q, ∑ j ∈ Vc q, (x i - x j) ^ 2) +
      (∑ q1 : Fin (M * M), ∑ q2 : Fin (M * M),
        if (dda_kGrid M 1).Adj q1 q2 then ∑ i ∈ Vc q1, ∑ j ∈ Vc q2, (x i - x j) ^ 2 else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i - x j) ^ 2 else 0) := by
    have hw_eq : ∑ q : Fin (M * M), ∑ i ∈ Vc q, ∑ j ∈ Vc q, (x i - x j) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (if cellIdx i = cellIdx j then (x i - x j) ^ 2 else 0) := by
      rw [hpart (fun i => ∑ j : Fin n, if cellIdx i = cellIdx j then (x i - x j) ^ 2 else 0)]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i hi => ?_
      have hiq : cellIdx i = q := (Finset.mem_filter.mp hi).2
      simp_rw [hiq, eq_comm (a := q)]
      rw [← Finset.sum_filter]
    have hb_eq : ∑ q1 : Fin (M * M), ∑ q2 : Fin (M * M),
        (if (dda_kGrid M 1).Adj q1 q2 then ∑ i ∈ Vc q1, ∑ j ∈ Vc q2, (x i - x j) ^ 2 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (if (dda_kGrid M 1).Adj (cellIdx i) (cellIdx j) then (x i - x j) ^ 2 else 0) := by
      rw [hpart (fun i => ∑ j : Fin n,
        if (dda_kGrid M 1).Adj (cellIdx i) (cellIdx j) then (x i - x j) ^ 2 else 0)]
      refine Finset.sum_congr rfl fun q1 _ => ?_
      have h1 : ∑ i ∈ Vc q1, ∑ j : Fin n,
          (if (dda_kGrid M 1).Adj (cellIdx i) (cellIdx j) then (x i - x j) ^ 2 else 0) =
          ∑ i ∈ Vc q1, ∑ q2 : Fin (M * M),
            ∑ j ∈ Vc q2, (if (dda_kGrid M 1).Adj q1 q2 then (x i - x j) ^ 2 else 0) :=
        Finset.sum_congr rfl fun i hi => by
          have hiq : cellIdx i = q1 := (Finset.mem_filter.mp hi).2
          rw [hpart (fun j => if (dda_kGrid M 1).Adj (cellIdx i) (cellIdx j) then (x i - x j) ^ 2 else 0)]
          refine Finset.sum_congr rfl fun q2 _ => Finset.sum_congr rfl fun j hj => by
            rw [hiq, (Finset.mem_filter.mp hj).2]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q2 _ => ?_
      split_ifs
      · simp
      · simp
    rw [hw_eq, hb_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h1 : cellIdx i = cellIdx j
    · have hnot : ¬ (dda_kGrid M 1).Adj (cellIdx i) (cellIdx j) := by
        rw [h1]; exact (dda_kGrid M 1).loopless.1 _
      by_cases hij : i = j
      · simp [hij, hnot]
      · have hadj : G.Adj i j := hadj_same_or_nbr i j hij (Or.inl h1)
        simp [h1, hnot, hadj]
    · by_cases h2 : (dda_kGrid M 1).Adj (cellIdx i) (cellIdx j)
      · have hij : i ≠ j := fun h => h1 (congr_arg cellIdx h)
        have hadj : G.Adj i j := hadj_same_or_nbr i j hij (Or.inr h2)
        simp [h1, h2, hadj]
      · simp only [h1, h2, ↓reduceIte, add_zero]
        split_ifs <;> positivity
  have hM2_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ M ^ 2)
  have hEw_nn : 0 ≤ (1 / 2 : ℝ) * ∑ q : Fin (M * M), ∑ i ∈ Vc q, ∑ j ∈ Vc q, (x i - x j) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hEb_nn : 0 ≤ (1 / 2 : ℝ) * ∑ q1 : Fin (M * M), ∑ q2 : Fin (M * M),
      if (dda_kGrid M 1).Adj q1 q2 then ∑ i ∈ Vc q1, ∑ j ∈ Vc q2, (x i - x j) ^ 2 else 0 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact le_rfl)
  have htot : ∑ i : Fin n, d i * (x i) ^ 2 ≤
      2 * (10 : ℝ) ^ 12 * (M : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (if G.Adj i j then (x i - x j) ^ 2 else 0)) := by
    have h1 : 119072 * ((1 / 2 : ℝ) * ∑ q : Fin (M * M), ∑ i ∈ Vc q, ∑ j ∈ Vc q, (x i - x j) ^ 2) ≤
        2 * (10 : ℝ) ^ 12 * (M : ℝ) ^ 2 *
          ((1 / 2 : ℝ) * ∑ q : Fin (M * M), ∑ i ∈ Vc q, ∑ j ∈ Vc q, (x i - x j) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hEw_nn
    have h2 : 1766761758720 * (M : ℝ) ^ 2 *
          ((1 / 2 : ℝ) * ∑ q1 : Fin (M * M), ∑ q2 : Fin (M * M),
            if (dda_kGrid M 1).Adj q1 q2 then ∑ i ∈ Vc q1, ∑ j ∈ Vc q2, (x i - x j) ^ 2 else 0) ≤
        2 * (10 : ℝ) ^ 12 * (M : ℝ) ^ 2 *
          ((1 / 2 : ℝ) * ∑ q1 : Fin (M * M), ∑ q2 : Fin (M * M),
            if (dda_kGrid M 1).Adj q1 q2 then ∑ i ∈ Vc q1, ∑ j ∈ Vc q2, (x i - x j) ^ 2 else 0) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (1766761758720 : ℝ) ≤ 2 * (10 : ℝ) ^ 12) (sq_nonneg _))
        hEb_nn
    have h3 := mul_le_mul_of_nonneg_left hE_comb (show 0 ≤ (10 : ℝ) ^ 12 * (M : ℝ) ^ 2 by positivity)
    linarith [hdecomp, hwithin, hbetween, h1, h2, h3]
  have hmul := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (2 * (10 : ℝ) ^ 12 * (M : ℝ) ^ 2) by positivity)
  have hC_ne : (2 * (10 : ℝ) ^ 12 * (M : ℝ) ^ 2) ≠ 0 := by positivity
  have hcancel : 1 / (2 * (10 : ℝ) ^ 12 * (M : ℝ) ^ 2) * (2 * (10 : ℝ) ^ 12 * (M : ℝ) ^ 2) = 1 :=
    one_div_mul_cancel hC_ne
  exact hmul.trans_eq (by rw [← mul_assoc, hcancel, one_mul])

lemma dda_rgg_good_gap {n M : ℕ} (hn : 2 ≤ n) (hM : 2 ≤ M) {r : ℝ}
    (hr_pos : 0 < r) (hr_lb : Real.sqrt 5 / (M : ℝ) ≤ r) (hr_ub : (M : ℝ) ≤ 4 / r)
    (p : Fin n → ℝ × ℝ)
    (hunit : ∀ i : Fin n, (p i).1 ∈ Set.Ico (0 : ℝ) 1 ∧ (p i).2 ∈ Set.Ico (0 : ℝ) 1)
    (hcnt : ∀ c : Fin M × Fin M,
      let cell : Set (ℝ × ℝ) :=
        Set.Ico ((c.1.val : ℝ) / M) (((c.1.val : ℝ) + 1) / M) ×ˢ
        Set.Ico ((c.2.val : ℝ) / M) (((c.2.val : ℝ) + 1) / M)
      let N_c : ℝ := ((Finset.univ.filter (fun i : Fin n => p i ∈ cell)).card : ℝ)
      let nu : ℝ := (n : ℝ) / (M : ℝ) ^ 2
      nu / 2 ≤ N_c ∧ N_c ≤ 3 * nu / 2)
    (hnu_ge4 : 4 ≤ (n : ℝ) / (M : ℝ) ^ 2) :
    (dda_rgg p r).Connected ∧
      r ^ 2 / (4 * (10 : ℝ) ^ 16) ≤ 1 - dda_sigma2 hn (dda_lazyStoch (dda_rgg p r)) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let G := dda_rgg p r
  let nu : ℝ := (n : ℝ) / (M : ℝ) ^ 2
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hnu_pos : 0 < nu := lt_of_lt_of_le (by norm_num) hnu_ge4
  -- Cell assignment for each vertex
  let cx : Fin n → Fin M := fun i =>
    ⟨Nat.floor ((p i).1 * (M : ℝ)), by
      have h1 : (p i).1 * (M : ℝ) < (M : ℝ) := by nlinarith [(hunit i).1.2]
      exact (Nat.floor_lt (mul_nonneg (hunit i).1.1 hM_pos.le)).mpr h1⟩
  let cy : Fin n → Fin M := fun i =>
    ⟨Nat.floor ((p i).2 * (M : ℝ)), by
      have h1 : (p i).2 * (M : ℝ) < (M : ℝ) := by nlinarith [(hunit i).2.2]
      exact (Nat.floor_lt (mul_nonneg (hunit i).2.1 hM_pos.le)).mpr h1⟩
  let cellIdx : Fin n → Fin (M * M) := fun i =>
    ⟨(cx i).val * M + (cy i).val, by nlinarith [(cx i).isLt, (cy i).isLt]⟩
  let cellSet : Fin M × Fin M → Set (ℝ × ℝ) := fun c =>
    Set.Ico ((c.1.val : ℝ) / M) (((c.1.val : ℝ) + 1) / M) ×ˢ
    Set.Ico ((c.2.val : ℝ) / M) (((c.2.val : ℝ) + 1) / M)
  have hmem_cell : ∀ (i : Fin n) (c : Fin M × Fin M),
      p i ∈ cellSet c ↔ cx i = c.1 ∧ cy i = c.2 := by
    intro i c
    have h1 : ∀ (u : ℝ) (hu : 0 ≤ u) (a : Fin M),
        u ∈ Set.Ico ((a.val : ℝ) / M) (((a.val : ℝ) + 1) / M) ↔ Nat.floor (u * (M : ℝ)) = a.val := by
      intro u hu a
      rw [Set.mem_Ico, div_le_iff₀ hM_pos, lt_div_iff₀ hM_pos]
      constructor
      · intro h
        have h1 : a.val ≤ Nat.floor (u * (M : ℝ)) := Nat.le_floor h.1
        have h2 : Nat.floor (u * (M : ℝ)) < a.val + 1 :=
          (Nat.floor_lt (mul_nonneg hu hM_pos.le)).mpr (by push_cast; exact h.2)
        omega
      · intro h
        rw [← h]
        exact ⟨Nat.floor_le (mul_nonneg hu hM_pos.le), by linarith [Nat.lt_floor_add_one (u * (M : ℝ))]⟩
    constructor
    · intro hp
      exact ⟨Fin.ext ((h1 (p i).1 (hunit i).1.1 c.1).mp hp.1),
             Fin.ext ((h1 (p i).2 (hunit i).2.1 c.2).mp hp.2)⟩
    · intro ⟨hx, hy⟩
      exact ⟨(h1 (p i).1 (hunit i).1.1 c.1).mpr (congr_arg Fin.val hx),
             (h1 (p i).2 (hunit i).2.1 c.2).mpr (congr_arg Fin.val hy)⟩
  let Vc : Fin (M * M) → Finset (Fin n) := fun q => Finset.univ.filter (fun i => cellIdx i = q)
  have hdiv_mod : ∀ a b : ℕ, b < M → (a * M + b) / M = a ∧ (a * M + b) % M = b := fun a b hb =>
    ⟨by rw [mul_comm, Nat.mul_add_div (by omega : 0 < M), Nat.div_eq_of_lt hb, add_zero],
     by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩
  have hVc_card : ∀ q : Fin (M * M), nu / 2 ≤ ((Vc q).card : ℝ) ∧ ((Vc q).card : ℝ) ≤ 3 * nu / 2 := by
    intro q
    let c : Fin M × Fin M := (⟨q.val / M, Nat.div_lt_of_lt_mul q.isLt⟩, ⟨q.val % M, Nat.mod_lt _ (by omega)⟩)
    have hfilt : Vc q = Finset.univ.filter (fun i : Fin n => p i ∈ cellSet c) := by
      ext i; simp only [Vc, Finset.mem_filter, Finset.mem_univ, true_and, hmem_cell]
      constructor
      · intro h
        have hv := congr_arg Fin.val h; dsimp [cellIdx] at hv
        have ⟨hd, hm⟩ := hdiv_mod (cx i).val (cy i).val (cy i).isLt
        exact ⟨Fin.ext (by rw [← hd, hv]), Fin.ext (by rw [← hm, hv])⟩
      · intro ⟨hx, hy⟩
        apply Fin.ext; dsimp [cellIdx, c]
        rw [congr_arg Fin.val hx, congr_arg Fin.val hy, Nat.div_add_mod' q.val M]
    rw [hfilt]; exact hcnt c
  have hVc_nonempty : ∀ q : Fin (M * M), (Vc q).Nonempty := fun q => by
    have h := (hVc_card q).1
    exact Finset.card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < nu / 2) h))
  have hcoord_in : ∀ i : Fin n,
      ((cx i).val : ℝ) / M ≤ (p i).1 ∧ (p i).1 < ((cx i).val + 1 : ℝ) / M ∧
      ((cy i).val : ℝ) / M ≤ (p i).2 ∧ (p i).2 < ((cy i).val + 1 : ℝ) / M := by
    intro i
    have hm := (hmem_cell i (cx i, cy i)).mpr ⟨rfl, rfl⟩
    exact ⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩
  -- Same cell (distinct) or adjacent grid cells implies G.Adj
  have hadj_same_or_nbr : ∀ i j : Fin n, i ≠ j →
      (cellIdx i = cellIdx j ∨ (dda_kGrid M 1).Adj (cellIdx i) (cellIdx j)) → G.Adj i j := by
    intro i j hne hrel
    have hcoord_eq : cellIdx i = cellIdx j → cx i = cx j ∧ cy i = cy j := by
      intro h; have hv := congr_arg Fin.val h; dsimp [cellIdx] at hv
      have ⟨hd1, hm1⟩ := hdiv_mod (cx i).val (cy i).val (cy i).isLt
      have ⟨hd2, hm2⟩ := hdiv_mod (cx j).val (cy j).val (cy j).isLt
      exact ⟨Fin.ext (by rw [← hd1, hv, hd2]), Fin.ext (by rw [← hm1, hv, hm2])⟩
    have hdist_le : ∀ (k_d : ℕ) (a b : ℕ) (u v : ℝ),
        (a : ℝ) / M ≤ u → u < ((a : ℝ) + 1) / M →
        (b : ℝ) / M ≤ v → v < ((b : ℝ) + 1) / M →
        Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ k_d → |u - v| ≤ ((k_d : ℝ) + 1) / M := by
      intro k_d a b u v ha1 ha2 hb1 hb2 hab
      have hdiff : |(a : ℝ) - (b : ℝ)| ≤ (k_d : ℝ) := by
        have heq : |(a : ℝ) - (b : ℝ)| = (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) := by
          rw [show (a : ℝ) - (b : ℝ) = (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) by push_cast; ring,
              ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [heq]; exact_mod_cast hab
      have habs := abs_le.mp hdiff
      rw [abs_le]; constructor
      · have h1 : -(((k_d : ℝ) + 1) / M) ≤ ((a : ℝ) - ((b : ℝ) + 1)) / M := by
          rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith [habs.1]) hM_pos.le
        rw [sub_div] at h1; linarith
      · have h1 : (((a : ℝ) + 1) - (b : ℝ)) / M ≤ ((k_d : ℝ) + 1) / M :=
          div_le_div_of_nonneg_right (by linarith [habs.2]) hM_pos.le
        rw [sub_div] at h1; linarith
    have ⟨hx1, hx2, hy1, hy2⟩ := hcoord_in i
    have ⟨hx1', hx2', hy1', hy2'⟩ := hcoord_in j
    have h5 : (5 : ℝ) / (M : ℝ) ^ 2 ≤ r ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hr_lb 2
      rwa [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at this
    refine ⟨hne, ?_⟩
    rcases hrel with hsame | hadjG
    · obtain ⟨hcx, hcy⟩ := hcoord_eq hsame
      have hdx : |(p i).1 - (p j).1| ≤ (1 : ℝ) / M := by
        have h := hdist_le 0 (cx i).val (cx j).val (p i).1 (p j).1 hx1 hx2 hx1' hx2'
          (by rw [congr_arg Fin.val hcx]; simp)
        simpa using h
      have hdy : |(p i).2 - (p j).2| ≤ (1 : ℝ) / M := by
        have h := hdist_le 0 (cy i).val (cy j).val (p i).2 (p j).2 hy1 hy2 hy1' hy2'
          (by rw [congr_arg Fin.val hcy]; simp)
        simpa using h
      have hxsq : ((p i).1 - (p j).1) ^ 2 ≤ (1 / (M : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
      have hysq : ((p i).2 - (p j).2) ^ 2 ≤ (1 / (M : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
      linarith [show (1 / (M : ℝ)) ^ 2 + (1 / (M : ℝ)) ^ 2 ≤ 5 / (M : ℝ) ^ 2 by
        rw [div_pow, one_pow, show (5 : ℝ) / (M : ℝ) ^ 2 = 5 * (1 / (M : ℝ) ^ 2) by ring]
        linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) ^ 2 by positivity]]
    · rcases hadjG with ⟨hr_eq, _, hd⟩ | ⟨hc_eq, _, hd⟩
      · have ⟨hd1, hm1⟩ := hdiv_mod (cx i).val (cy i).val (cy i).isLt
        have ⟨hd2, hm2⟩ := hdiv_mod (cx j).val (cy j).val (cy j).isLt
        dsimp [cellIdx] at hr_eq; rw [hd1, hd2] at hr_eq
        change Int.natAbs (((((cx i).val * M + (cy i).val) % M : ℕ) : ℤ) -
          ((((cx j).val * M + (cy j).val) % M : ℕ) : ℤ)) ≤ 1 at hd
        rw [hm1, hm2] at hd
        have hdx : |(p i).1 - (p j).1| ≤ (1 : ℝ) / M := by
          have h := hdist_le 0 (cx i).val (cx j).val (p i).1 (p j).1 hx1 hx2 hx1' hx2'
            (by rw [hr_eq]; simp)
          simpa using h
        have hdy : |(p i).2 - (p j).2| ≤ (2 : ℝ) / M := by
          have h := hdist_le 1 (cy i).val (cy j).val (p i).2 (p j).2 hy1 hy2 hy1' hy2' hd
          norm_num at h ⊢; exact h
        have hxsq : ((p i).1 - (p j).1) ^ 2 ≤ (1 / (M : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
        have hysq : ((p i).2 - (p j).2) ^ 2 ≤ (2 / (M : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
        linarith [show (1 / (M : ℝ)) ^ 2 + (2 / (M : ℝ)) ^ 2 = 5 / (M : ℝ) ^ 2 by ring]
      · have ⟨hd1, hm1⟩ := hdiv_mod (cx i).val (cy i).val (cy i).isLt
        have ⟨hd2, hm2⟩ := hdiv_mod (cx j).val (cy j).val (cy j).isLt
        dsimp [cellIdx] at hc_eq; rw [hm1, hm2] at hc_eq
        change Int.natAbs (((((cx i).val * M + (cy i).val) / M : ℕ) : ℤ) -
          ((((cx j).val * M + (cy j).val) / M : ℕ) : ℤ)) ≤ 1 at hd
        rw [hd1, hd2] at hd
        have hdx : |(p i).1 - (p j).1| ≤ (2 : ℝ) / M := by
          have h := hdist_le 1 (cx i).val (cx j).val (p i).1 (p j).1 hx1 hx2 hx1' hx2' hd
          norm_num at h ⊢; exact h
        have hdy : |(p i).2 - (p j).2| ≤ (1 : ℝ) / M := by
          have h := hdist_le 0 (cy i).val (cy j).val (p i).2 (p j).2 hy1 hy2 hy1' hy2'
            (by rw [hc_eq]; simp)
          simpa using h
        have hxsq : ((p i).1 - (p j).1) ^ 2 ≤ (2 / (M : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
        have hysq : ((p i).2 - (p j).2) ^ 2 ≤ (1 / (M : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
        linarith [show (2 / (M : ℝ)) ^ 2 + (1 / (M : ℝ)) ^ 2 = 5 / (M : ℝ) ^ 2 by ring]
  -- Connectivity of G follows from connectivity of dda_kGrid M 1
  have hconn : G.Connected := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hgrid := dda_kGrid_conn hM (le_refl 1)
    have hlift : ∀ {q1 q2 : Fin (M * M)}, (dda_kGrid M 1).Walk q1 q2 →
        ∀ i ∈ Vc q1, ∀ j ∈ Vc q2, G.Reachable i j := by
      intro q1 q2 w
      induction w with
      | nil =>
        intro i hi j hj
        by_cases heq : i = j
        · subst heq; exact SimpleGraph.Reachable.refl i
        · have hi' : cellIdx i = _ := (Finset.mem_filter.mp hi).2
          have hj' : cellIdx j = _ := (Finset.mem_filter.mp hj).2
          exact (hadj_same_or_nbr i j heq (Or.inl (hi'.trans hj'.symm))).reachable
      | @cons a b c hadj _ ih =>
        intro i hi j hj
        obtain ⟨k, hk⟩ := hVc_nonempty b
        have hi' : cellIdx i = a := (Finset.mem_filter.mp hi).2
        have hk' : cellIdx k = b := (Finset.mem_filter.mp hk).2
        have hne : i ≠ k := fun h => hadj.ne (by rw [← hi', ← hk', h])
        have hstep : G.Adj i k := hadj_same_or_nbr i k hne (Or.inr (by rwa [hi', hk']))
        exact hstep.reachable.trans (ih k hk j hj)
    refine ⟨fun i j => hlift (hgrid.preconnected (cellIdx i) (cellIdx j)).some i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩
  -- Degree bounds: nu / 4 <= deg i <= 122 * nu
  have hdeg_b : ∀ i : Fin n, nu / 4 ≤ (G.degree i : ℝ) ∧ (G.degree i : ℝ) ≤ 122 * nu := by
    intro i
    constructor
    · have hsub : (Vc (cellIdx i)).erase i ⊆ G.neighborFinset i := by
        intro j hj
        rw [Finset.mem_erase] at hj
        rw [SimpleGraph.mem_neighborFinset]
        exact hadj_same_or_nbr i j hj.1.symm (Or.inl (Finset.mem_filter.mp hj.2).2.symm)
      have hcard : (Vc (cellIdx i)).card - 1 ≤ G.degree i := by
        calc (Vc (cellIdx i)).card - 1
            = ((Vc (cellIdx i)).erase i).card :=
              (Finset.card_erase_of_mem (s := Vc (cellIdx i))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)).symm
          _ ≤ G.degree i := Finset.card_le_card hsub
      have hc_lb := (hVc_card (cellIdx i)).1
      have hcast : ((Vc (cellIdx i)).card : ℝ) - 1 ≤ (G.degree i : ℝ) := by
        have hpos : 1 ≤ (Vc (cellIdx i)).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        have := (Nat.cast_le (α := ℝ)).mpr hcard
        rwa [Nat.cast_sub hpos, Nat.cast_one] at this
      linarith
    · let nbrCells : Finset (Fin (M * M)) := Finset.univ.filter fun q =>
        Int.natAbs (((q.val / M : ℕ) : ℤ) - ((cx i).val : ℤ)) ≤ 4 ∧
        Int.natAbs (((q.val % M : ℕ) : ℤ) - ((cy i).val : ℤ)) ≤ 4
      have hsub : G.neighborFinset i ⊆ nbrCells.biUnion Vc := by
        intro j hj
        rw [SimpleGraph.mem_neighborFinset] at hj
        refine Finset.mem_biUnion.mpr ⟨cellIdx j, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        simp only [nbrCells, Finset.mem_filter, Finset.mem_univ, true_and]
        have ⟨hd1, hm1⟩ := hdiv_mod (cx j).val (cy j).val (cy j).isLt
        have hcd1 : (cellIdx j).val / M = (cx j).val := hd1
        have hcm1 : (cellIdx j).val % M = (cy j).val := hm1
        rw [hcd1, hcm1]
        have ⟨hx1, hx2, hy1, hy2⟩ := hcoord_in i
        have ⟨hx1', hx2', hy1', hy2'⟩ := hcoord_in j
        have hfar : ∀ (a b : ℕ) (u v : ℝ),
            (a : ℝ) / M ≤ u → u < ((a : ℝ) + 1) / M →
            (b : ℝ) / M ≤ v → v < ((b : ℝ) + 1) / M →
            5 ≤ Int.natAbs ((a : ℤ) - (b : ℤ)) → r < |u - v| := by
          intro a b u v ha1 ha2 hb1 hb2 h5
          have h4M : r ≤ 4 / (M : ℝ) := (le_div_iff₀ hM_pos).mpr (by
            have := (le_div_iff₀ hr_pos).mp hr_ub; linarith)
          by_cases hab : b ≤ a
          · have hba : (b : ℝ) + 5 ≤ (a : ℝ) := by exact_mod_cast (by omega : b + 5 ≤ a)
            have : (4 : ℝ) / M < u - v := by
              have h1 : ((b : ℝ) + 1) / M ≤ (a : ℝ) / M - 4 / M := by
                rw [← sub_div]; apply div_le_div_of_nonneg_right (by linarith) hM_pos.le
              linarith
            exact lt_of_le_of_lt h4M (lt_of_lt_of_le this (le_abs_self _))
          · have hba : (a : ℝ) + 5 ≤ (b : ℝ) := by exact_mod_cast (by omega : a + 5 ≤ b)
            have : (4 : ℝ) / M < v - u := by
              have h1 : ((a : ℝ) + 1) / M ≤ (b : ℝ) / M - 4 / M := by
                rw [← sub_div]; apply div_le_div_of_nonneg_right (by linarith) hM_pos.le
              linarith
            exact lt_of_le_of_lt h4M (lt_of_lt_of_le this (by rw [abs_sub_comm]; exact le_abs_self _))
        constructor
        · by_contra hgt; push_neg at hgt
          have h := hfar (cx j).val (cx i).val (p j).1 (p i).1 hx1' hx2' hx1 hx2 hgt
          have hsq : r ^ 2 < ((p i).1 - (p j).1) ^ 2 := by
            rw [← sq_abs ((p i).1 - (p j).1), abs_sub_comm]
            exact pow_lt_pow_left₀ h hr_pos.le (by norm_num)
          nlinarith [hj.2, sq_nonneg ((p i).2 - (p j).2)]
        · by_contra hgt; push_neg at hgt
          have h := hfar (cy j).val (cy i).val (p j).2 (p i).2 hy1' hy2' hy1 hy2 hgt
          have hsq : r ^ 2 < ((p i).2 - (p j).2) ^ 2 := by
            rw [← sq_abs ((p i).2 - (p j).2), abs_sub_comm]
            exact pow_lt_pow_left₀ h hr_pos.le (by norm_num)
          nlinarith [hj.2, sq_nonneg ((p i).1 - (p j).1)]
      have hnc_card : nbrCells.card ≤ 81 := by
        let box : Finset (ℤ × ℤ) := Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4
        have hbox_card : box.card = 81 := by decide
        have hinj : ∀ q ∈ nbrCells,
            (((q.val / M : ℕ) : ℤ) - ((cx i).val : ℤ),
             ((q.val % M : ℕ) : ℤ) - ((cy i).val : ℤ)) ∈ box := by
          intro q hq
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hq).2
          refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩ <;> omega
        have hcard_le : nbrCells.card ≤ box.card :=
          Finset.card_le_card_of_injOn _ hinj fun q1 _ q2 _ heq => by
            have h1 := congr_arg Prod.fst heq
            have h2 := congr_arg Prod.snd heq
            dsimp at h1 h2
            have hd : q1.val / M = q2.val / M := by omega
            have hm : q1.val % M = q2.val % M := by omega
            exact Fin.ext (by rw [← Nat.div_add_mod' q1.val M, ← Nat.div_add_mod' q2.val M, hd, hm])
        omega
      have hcard_r : (G.degree i : ℝ) ≤ (nbrCells.card : ℝ) * (3 * nu / 2) := by
        have h1 : G.degree i ≤ ∑ q ∈ nbrCells, (Vc q).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        calc (G.degree i : ℝ) ≤ ∑ q ∈ nbrCells, ((Vc q).card : ℝ) := by exact_mod_cast h1
          _ ≤ ∑ _q ∈ nbrCells, (3 * nu / 2) := Finset.sum_le_sum fun q _ => (hVc_card q).2
          _ = (nbrCells.card : ℝ) * (3 * nu / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      have h81 : (nbrCells.card : ℝ) ≤ 81 := by exact_mod_cast hnc_card
      nlinarith
  -- Cell-averaged Poincare inequality on G using dda_kGrid M 1
  have hpoin := dda_rgg_poincare hM G hnu_pos cellIdx hVc_card hdeg_b hadj_same_or_nbr
  -- Combine Laplacian eigenvalue bound with lazy walk spectral gap
  have hdeg := dda_deg_pos_of_conn hn hconn
  have hlam := dda_lap_lam_nm1_ge_of_poincare hn G hdeg hpoin
  have hlazy := dda_lazyStoch_sigma2_le hn G hconn
  have hdmin_ge : nu / 4 ≤ dda_dmin (by omega) G := by
    obtain ⟨v0, _, hv0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun v : Fin n => G.degree v)
    unfold dda_dmin; rw [hv0]; exact (hdeg_b v0).1
  have hdmax_le : dda_dmax G ≤ 122 * nu := by
    obtain ⟨v0, _, hv0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun v : Fin n => G.degree v)
    unfold dda_dmax
    rw [← Finset.sup'_eq_sup Finset.univ_nonempty (fun v : Fin n => G.degree v), hv0]
    exact (hdeg_b v0).2
  have hratio : (1 / 984 : ℝ) ≤ dda_dmin (by omega) G / (2 * (dda_dmax G + 1)) := by
    have hden_pos : 0 < 2 * (dda_dmax G + 1) := by unfold dda_dmax; positivity
    rw [div_le_div_iff₀ (by norm_num) hden_pos]; linarith
  have hlam_r : r ^ 2 / (32 * (10 : ℝ) ^ 12) ≤
      (dda_normLap_herm G).eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ := by
    have hM2_ub : (M : ℝ) ^ 2 ≤ 16 / r ^ 2 := by
      have := pow_le_pow_left₀ hM_pos.le hr_ub 2
      rwa [div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] at this
    have h1 : r ^ 2 / (32 * (10 : ℝ) ^ 12) ≤ 1 / (2 * (10 : ℝ) ^ 12 * (M : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hM2_ub (sq_pos_of_pos hr_pos).le
      field_simp [hr_pos.ne'] at hmul
      linarith
    exact h1.trans hlam
  have hprod := mul_le_mul hratio hlam_r (by positivity) (by
    have : 0 ≤ dda_dmin (by omega) G := by unfold dda_dmin; positivity
    have : 0 ≤ dda_dmax G := by unfold dda_dmax; positivity
    positivity)
  refine ⟨hconn, ?_⟩
  linarith [hlazy, hprod, (show r ^ 2 / (4 * (10 : ℝ) ^ 16) ≤
    (1 / 984 : ℝ) * (r ^ 2 / (32 * (10 : ℝ) ^ 12)) by
    have : 0 ≤ r ^ 2 := sq_nonneg _; linarith)]

-- === MODULE: M10_Part.lean ===
theorem prove_claim_6 : claim_6 := by
  intro eps c0 heps hc0
  let c_gap : ℝ := min (1 / 4) (c0 ^ 2 / (4 * (10 : ℝ) ^ 16))
  have hc_gap_pos : 0 < c_gap := lt_min (by norm_num) (by positivity)
  let C : ℝ := 8 / Real.sqrt c_gap
  let N0 : ℕ := max 3 (Nat.ceil (Real.exp ((64 / c0 ^ 2) ^ (1 / eps))))
  let N1 : ℕ := max N0 (Nat.ceil (Real.exp ((320 / c0 ^ 2) ^ (1 / eps))))
  let eta : ℕ → ℝ := fun n =>
    if n < N0 then 1
    else min 1 (2 * (n : ℝ) * Real.exp (-(c0 ^ 2 / 160) * (Real.log (n : ℝ)) ^ (1 + eps)))
  refine ⟨C, eta, by positivity, ?_, ?_⟩
  · -- Prove eta n -> 0 using squeeze theorem against 2 / n for n >= N1
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => ?_) ?_
      (tendsto_const_div_atTop_nhds_zero_nat 2)
    · dsimp [eta]; split_ifs
      · norm_num
      · exact le_min zero_le_one (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop N1] with n hn
      have hN0_le : N0 ≤ n := le_trans (le_max_left _ _) hn
      have hnotlt : ¬ (n < N0) := Nat.not_lt.mpr hN0_le
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left _ _) hN0_le)
      have hn_pos : (0 : ℝ) < n := by linarith
      have hlog_ge : (320 / c0 ^ 2) ^ (1 / eps) ≤ Real.log (n : ℝ) := by
        have h1 : Real.exp ((320 / c0 ^ 2) ^ (1 / eps)) ≤ (n : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (le_max_right _ _) hn))
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rwa [Real.log_exp] at h2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hpow_ge : 320 / c0 ^ 2 ≤ (Real.log (n : ℝ)) ^ eps := by
        have h1 := Real.rpow_le_rpow (by positivity) hlog_ge heps.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel heps.ne', Real.rpow_one] at h1
        exact h1
      have hexp_le : -(c0 ^ 2 / 160) * (Real.log (n : ℝ)) ^ (1 + eps) ≤ -2 * Real.log (n : ℝ) := by
        have hfac : (Real.log (n : ℝ)) ^ (1 + eps) = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ eps := by
          rw [Real.rpow_add hlog_pos, Real.rpow_one]
        rw [hfac]
        have h2 : 2 ≤ (c0 ^ 2 / 160) * (Real.log (n : ℝ)) ^ eps := by
          have hm := mul_le_mul_of_nonneg_left hpow_ge (show 0 ≤ c0 ^ 2 / 160 by positivity)
          have heq : c0 ^ 2 / 160 * (320 / c0 ^ 2) = 2 := by field_simp [hc0.ne']; norm_num
          linarith
        nlinarith
      have hbd : 2 * (n : ℝ) * Real.exp (-(c0 ^ 2 / 160) * (Real.log (n : ℝ)) ^ (1 + eps)) ≤ 2 / (n : ℝ) := by
        calc 2 * (n : ℝ) * Real.exp (-(c0 ^ 2 / 160) * (Real.log (n : ℝ)) ^ (1 + eps))
            ≤ 2 * (n : ℝ) * Real.exp (-2 * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
          _ = 2 * (n : ℝ) * (Real.exp (Real.log (n : ℝ)) ^ 2)⁻¹ := by
              rw [show -2 * Real.log (n : ℝ) = -(2 * Real.log (n : ℝ)) by ring, Real.exp_neg,
                  show (2 : ℝ) * Real.log (n : ℝ) = (2 : ℕ) * Real.log (n : ℝ) by norm_num,
                  Real.exp_nat_mul]
          _ = 2 / (n : ℝ) := by rw [Real.exp_log hn_pos]; field_simp [hn_pos.ne']
      dsimp [eta]; simp only [hnotlt, ↓reduceIte]
      exact (min_le_right _ _).trans hbd
  · -- Main uniform statement for all n >= 2 and r >= c0 * sqrt((log n)^(1+eps)/n)
    intro n hn r hr
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    haveI : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      ⟨by
        rw [MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
        norm_num⟩
    haveI : MeasureTheory.IsProbabilityMeasure
        ((MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)).prod
          (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1))) := dda_rgg_unit_prob
    haveI : MeasureTheory.IsProbabilityMeasure (dda_rggMeasure n) := by
      unfold dda_rggMeasure; exact inferInstance
    -- Helper turning G.Connected + gap lower bound into the full Theorem 2 corollary conclusion
    have hfinish : ∀ (p : Fin n → ℝ × ℝ),
        (dda_rgg p r).Connected →
        c_gap * Real.log (n : ℝ) / (n : ℝ) ≤ 1 - dda_sigma2 hn (dda_lazyStoch (dda_rgg p r)) →
        let G := dda_rgg p r
        let P := dda_lazyStoch G
        G.Connected ∧ dda_sigma2 hn P < 1 ∧
        ∀ (d : ℕ)
          (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
          (X : Set (EuclideanSpace ℝ (Fin d)))
          (psi : EuclideanSpace ℝ (Fin d) → ℝ)
          (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          dda_IsProxSetup nrm X psi grad_psi →
          ∀ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L R : ℝ), 0 < L → 0 < R →
          (∀ i, ConvexOn ℝ Set.univ (f i)) →
          (∀ i, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ L * nrm (a - b)) →
          (∀ i, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ L) →
          ∀ (alpha : ℕ → ℝ),
            (∀ t : ℕ, 1 ≤ t → alpha t = R * Real.sqrt (1 - dda_sigma2 hn P) /
              (4 * L * Real.sqrt (t : ℝ))) →
          ∀ (x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)),
            dda_IsDDARunFrom1 X psi f P alpha x z g →
            ∀ (T : ℕ), 1 ≤ T →
            ∀ x_star ∈ X, psi x_star ≤ R ^ 2 →
            ∀ i : Fin n,
              dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star ≤
                C * (R * L / Real.sqrt T) *
                  (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log ((T : ℝ) * (n : ℝ))) := by
      intro p hconn hgap
      have hsig_lt : dda_sigma2 hn (dda_lazyStoch (dda_rgg p r)) < 1 := by
        have : 0 < c_gap * Real.log (n : ℝ) / (n : ℝ) := by positivity
        linarith
      refine ⟨hconn, hsig_lt, ?_⟩
      intro d nrm X psi grad_psi hp f L R hL hR hconv hlip hsg alpha halpha x z g hrun T hT x_star hx_star hpsi_le i
      have hthm := prove_claim_3 n d hn nrm X psi grad_psi hp f L R hL hR hconv hlip hsg
        (dda_lazyStoch (dda_rgg p r)) (dda_lazyStoch_ds _) hsig_lt alpha halpha x z g hrun T hT x_star hx_star hpsi_le i
      have hlog_le : Real.log ((T : ℝ) * Real.sqrt (n : ℝ)) ≤ Real.log ((T : ℝ) * (n : ℝ)) := by
        apply Real.log_le_log (mul_pos (Nat.cast_pos.mpr hT) (Real.sqrt_pos.mpr hn_pos))
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [Real.sqrt_le_iff]; refine ⟨Nat.cast_nonneg _, ?_⟩
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      have hlog_nn : 0 ≤ Real.log ((T : ℝ) * Real.sqrt (n : ℝ)) := Real.log_nonneg (by
        have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
        have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [Real.le_sqrt zero_le_one hn_pos.le]; norm_cast; omega
        nlinarith)
      have hinv : 1 / Real.sqrt (1 - dda_sigma2 hn (dda_lazyStoch (dda_rgg p r))) ≤
          (1 / Real.sqrt c_gap) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
        have hg_pos : 0 < 1 - dda_sigma2 hn (dda_lazyStoch (dda_rgg p r)) := by linarith
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hg_pos)]
        have hsq : (1 : ℝ) ^ 2 ≤
            ((1 / Real.sqrt c_gap) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) *
              Real.sqrt (1 - dda_sigma2 hn (dda_lazyStoch (dda_rgg p r)))) ^ 2 := by
          rw [one_pow, mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hc_gap_pos.le,
              Real.sq_sqrt (div_nonneg hn_pos.le hlog_pos.le), Real.sq_sqrt hg_pos.le]
          have hmul := mul_le_mul_of_nonneg_left hgap
            (show 0 ≤ (1 / c_gap) * ((n : ℝ) / Real.log (n : ℝ)) by positivity)
          have hcancel : (1 / c_gap) * ((n : ℝ) / Real.log (n : ℝ)) *
              (c_gap * Real.log (n : ℝ) / (n : ℝ)) = 1 := by
            field_simp [hc_gap_pos.ne', hlog_pos.ne', hn_pos.ne']
          linarith
        exact le_of_sq_le_sq hsq (by positivity)
      calc dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star
          ≤ 8 * (R * L / Real.sqrt T) *
              (Real.log ((T : ℝ) * Real.sqrt (n : ℝ)) / Real.sqrt (1 - dda_sigma2 hn (dda_lazyStoch (dda_rgg p r)))) := hthm
        _ ≤ 8 * (R * L / Real.sqrt T) *
              (Real.log ((T : ℝ) * (n : ℝ)) * ((1 / Real.sqrt c_gap) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_eq_mul_one_div]
            exact mul_le_mul hlog_le hinv (by positivity) (le_trans hlog_nn hlog_le)
        _ = C * (R * L / Real.sqrt T) *
              (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log ((T : ℝ) * (n : ℝ))) := by
            dsimp [C]; ring
    by_cases hn_small : n < N0
    · refine ⟨∅, MeasurableSet.empty, ?_, fun _ hp => False.elim hp⟩
      dsimp [eta]; simp [hn_small]
    · have hN0_le : N0 ≤ n := Nat.not_lt.mp hn_small
      have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hN0_le
      have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
        have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        have h1 : (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        rw [h1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      have hunit_meas : MeasurableSet (Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :=
        MeasurableSet.univ_pi fun _ => measurableSet_Ico.prod measurableSet_Ico
      have hunit_prob : dda_rggMeasure n (Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) = 1 := by
        unfold dda_rggMeasure
        rw [MeasureTheory.Measure.pi_pi]
        refine Finset.prod_eq_one fun _ _ => ?_
        rw [MeasureTheory.Measure.prod_prod]
        simp only [MeasureTheory.Measure.restrict_apply measurableSet_Ico, Set.inter_self, Real.volume_Ico]
        norm_num
      by_cases hbig : Real.sqrt 2 ≤ r
      · -- Complete graph regime: G = K_n on [0,1)^n
        let S : Set (Fin n → ℝ × ℝ) := Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
        refine ⟨S, hunit_meas, ?_, fun p hp => ?_⟩
        · rw [hunit_prob, ENNReal.toReal_one]
          have heta_nn : 0 ≤ eta n := by
            dsimp [eta]; simp only [hn_small, ↓reduceIte]; exact le_min zero_le_one (by positivity)
          linarith
        · have hK : ∀ i j : Fin n, i ≠ j → (dda_rgg p r).Adj i j := by
            intro i j hne
            have hi := hp i (Set.mem_univ i); have hj := hp j (Set.mem_univ j)
            refine ⟨hne, ?_⟩
            have h1 : |(p i).1 - (p j).1| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [hi.1.1, hi.1.2, hj.1.1, hj.1.2]
            have h2 : |(p i).2 - (p j).2| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [hi.2.1, hi.2.2, hj.2.1, hj.2.2]
            have hsq1 : ((p i).1 - (p j).1) ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg ((p i).1 - (p j).1)]
            have hsq2 : ((p i).2 - (p j).2) ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg ((p i).2 - (p j).2)]
            have hr2 : (2 : ℝ) ≤ r ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hbig 2; rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
            linarith
          have hconn : (dda_rgg p r).Connected := by
            haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
            refine ⟨fun i j => if h : i = j then h ▸ SimpleGraph.Reachable.refl i else (hK i j h).reachable⟩
          have hdeg_eq : ∀ i : Fin n, (dda_rgg p r).degree i = n - 1 := by
            intro i
            have heq : (dda_rgg p r).neighborFinset i = Finset.univ.erase i := by
              ext j; rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
              exact ⟨fun h => ⟨h.1.symm, Finset.mem_univ j⟩, fun h => hK i j h.1.symm⟩
            rw [SimpleGraph.degree, heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
          have hpoin : ∀ x : Fin n → ℝ, ∑ i : Fin n, ((dda_rgg p r).degree i : ℝ) * x i = 0 →
              (1 : ℝ) * ∑ i : Fin n, ((dda_rgg p r).degree i : ℝ) * (x i) ^ 2 ≤
                (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (if (dda_rgg p r).Adj i j then (x i - x j) ^ 2 else 0) := by
            intro x hz
            have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hxz : ∑ i : Fin n, x i = 0 := by
              simp_rw [hdeg_eq, ← Finset.mul_sum] at hz
              exact (mul_eq_zero.mp hz).resolve_left hnm1.ne'
            have hE : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
                (if (dda_rgg p r).Adj i j then (x i - x j) ^ 2 else 0) =
                (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
              have hpair : ∀ i j : Fin n,
                  (if (dda_rgg p r).Adj i j then (x i - x j) ^ 2 else 0) = (x i - x j) ^ 2 := by
                intro i j; by_cases h : i = j
                · simp [h]
                · simp [hK i j h]
              simp_rw [hpair, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
              have hA : ∑ i : Fin n, ∑ _j : Fin n, (x i) ^ 2 = (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
              have hB : ∑ _i : Fin n, ∑ j : Fin n, (x j) ^ 2 = (n : ℝ) * ∑ j : Fin n, (x j) ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]
              have hC : ∑ i : Fin n, ∑ j : Fin n, 2 * x i * x j = 0 := by
                have : ∀ i : Fin n, ∑ j : Fin n, 2 * x i * x j = 2 * x i * ∑ j : Fin n, x j :=
                  fun i => (Finset.mul_sum _ _ _).symm
                simp_rw [this, hxz, mul_zero, Finset.sum_const_zero]
              linarith
            rw [hE, one_mul]; simp_rw [hdeg_eq, ← Finset.mul_sum]
            have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
            exact mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hlam := dda_lap_lam_nm1_ge_of_poincare hn (dda_rgg p r) (dda_deg_pos_of_conn hn hconn) hpoin
          have hlazy := dda_lazyStoch_sigma2_le hn (dda_rgg p r) hconn
          have hdmin : dda_dmin (by omega) (dda_rgg p r) = ((n - 1 : ℕ) : ℝ) := by
            obtain ⟨v0, _, hv0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun v : Fin n => (dda_rgg p r).degree v)
            unfold dda_dmin; rw [hv0, hdeg_eq v0]
          have hdmax : dda_dmax (dda_rgg p r) = ((n - 1 : ℕ) : ℝ) := by
            obtain ⟨v0, _, hv0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun v : Fin n => (dda_rgg p r).degree v)
            unfold dda_dmax
            rw [← Finset.sup'_eq_sup Finset.univ_nonempty (fun v : Fin n => (dda_rgg p r).degree v), hv0, hdeg_eq v0]
          have hratio : (1 / 4 : ℝ) ≤ dda_dmin (by omega) (dda_rgg p r) / (2 * (dda_dmax (dda_rgg p r) + 1)) := by
            rw [hdmin, hdmax, show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp]
            rw [div_le_div_iff₀ (by norm_num) (by linarith)]
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          have hlog_div_le : Real.log (n : ℝ) / (n : ℝ) ≤ 1 := by
            rw [div_le_one hn_pos]; linarith [Real.log_le_sub_one_of_pos hn_pos]
          have hgap : c_gap * Real.log (n : ℝ) / (n : ℝ) ≤ 1 - dda_sigma2 hn (dda_lazyStoch (dda_rgg p r)) := by
            have h1 : (1 / 4 : ℝ) ≤ 1 - dda_sigma2 hn (dda_lazyStoch (dda_rgg p r)) := by
              have hprod := mul_le_mul hratio hlam zero_le_one (by linarith)
              linarith [hlazy, hprod]
            have h2 : c_gap * (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 4 := by
              calc c_gap * (Real.log (n : ℝ) / (n : ℝ))
                  ≤ (1 / 4 : ℝ) * 1 := mul_le_mul (min_le_left _ _) hlog_div_le (by positivity) (by norm_num)
                _ = 1 / 4 := mul_one _
            linarith [show c_gap * Real.log (n : ℝ) / (n : ℝ) = c_gap * (Real.log (n : ℝ) / (n : ℝ)) by ring]
          exact hfinish p hconn hgap
      · -- Sub-diameter regime: r < sqrt 2, discretize [0,1)^2 into M x M cells
        have hr_lt : r < Real.sqrt 2 := lt_of_not_ge hbig
        have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
        let M : ℕ := Nat.ceil (Real.sqrt 5 / r)
        have hM_ge2 : 2 ≤ M := by
          have h1 : (1 : ℝ) < Real.sqrt 5 / r := by
            rw [one_lt_div hr_pos]
            exact lt_trans hr_lt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
          exact Nat.lt_of_lt_of_le (by norm_num) ((Nat.lt_ceil.mpr h1) |> Nat.succ_le_of_lt)
        have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
        have hr_lb : Real.sqrt 5 / (M : ℝ) ≤ r := by
          have hceil : Real.sqrt 5 / r ≤ (M : ℝ) := Nat.le_ceil _
          rw [div_le_iff₀ hM_pos]; rwa [div_le_iff₀ hr_pos, mul_comm] at hceil
        have hr_ub : (M : ℝ) ≤ 4 / r := by
          have h1 : (M : ℝ) < Real.sqrt 5 / r + 1 := Nat.ceil_lt_add_one (by positivity)
          have h2 : (1 : ℝ) < Real.sqrt 2 / r := (one_lt_div hr_pos).mpr hr_lt
          have h3 : Real.sqrt 5 + Real.sqrt 2 ≤ 4 := by
            have hsq : (Real.sqrt 5 + Real.sqrt 2) ^ 2 ≤ (4 : ℝ) ^ 2 := by
              rw [add_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              have h10 : Real.sqrt 5 * Real.sqrt 2 = Real.sqrt 10 := by
                rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5) 2]; norm_num
              rw [show 2 * Real.sqrt 5 * Real.sqrt 2 = 2 * Real.sqrt 10 by rw [← h10]; ring]
              have hsq10 : Real.sqrt 10 ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
              linarith
            exact le_of_sq_le_sq hsq (by norm_num)
          calc (M : ℝ) ≤ Real.sqrt 5 / r + Real.sqrt 2 / r := by linarith
            _ = (Real.sqrt 5 + Real.sqrt 2) / r := (add_div _ _ _).symm
            _ ≤ 4 / r := div_le_div_of_nonneg_right h3 hr_pos.le
        let nu : ℝ := (n : ℝ) / (M : ℝ) ^ 2
        have hnu_lb : (c0 ^ 2 / 16) * (Real.log (n : ℝ)) ^ (1 + eps) ≤ nu := by
          have hM2_ub : (M : ℝ) ^ 2 ≤ 16 / r ^ 2 := by
            have := pow_le_pow_left₀ hM_pos.le hr_ub 2
            rwa [div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] at this
          have hr2_lb : c0 ^ 2 * (Real.log (n : ℝ)) ^ (1 + eps) / (n : ℝ) ≤ r ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hr 2
            rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc] at this
            exact this
          calc (c0 ^ 2 / 16) * (Real.log (n : ℝ)) ^ (1 + eps)
              = (n : ℝ) / (16 / (c0 ^ 2 * (Real.log (n : ℝ)) ^ (1 + eps) / (n : ℝ))) := by
                field_simp [hn_pos.ne', hc0.ne', (Real.rpow_pos_of_pos hlog_pos (1 + eps)).ne']
            _ ≤ (n : ℝ) / (16 / r ^ 2) :=
                div_le_div_of_nonneg_left hn_pos.le (by positivity)
                  (div_le_div_of_nonneg_left (by norm_num) (by positivity) hr2_lb)
            _ ≤ (n : ℝ) / (M : ℝ) ^ 2 :=
                div_le_div_of_nonneg_left hn_pos.le (sq_pos_of_pos hM_pos) hM2_ub
        have hnu_ge4 : 4 ≤ nu := by
          have hlog_ge : (64 / c0 ^ 2) ^ (1 / eps) ≤ Real.log (n : ℝ) := by
            have h1 : Real.exp ((64 / c0 ^ 2) ^ (1 / eps)) ≤ (n : ℝ) :=
              le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (le_max_right _ _) hN0_le))
            have h2 := Real.log_le_log (Real.exp_pos _) h1
            rwa [Real.log_exp] at h2
          have hpow_ge : 64 / c0 ^ 2 ≤ (Real.log (n : ℝ)) ^ eps := by
            have h1 := Real.rpow_le_rpow (by positivity) hlog_ge heps.le
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel heps.ne', Real.rpow_one] at h1
            exact h1
          have hfac : (Real.log (n : ℝ)) ^ (1 + eps) = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ eps := by
            rw [Real.rpow_add hlog_pos, Real.rpow_one]
          have hge64 : 64 / c0 ^ 2 ≤ (Real.log (n : ℝ)) ^ (1 + eps) := by
            rw [hfac]; nlinarith [hlog_ge1, hpow_ge, (show 0 ≤ 64 / c0 ^ 2 by positivity)]
          have hm := mul_le_mul_of_nonneg_left hge64 (show 0 ≤ c0 ^ 2 / 16 by positivity)
          have heq : c0 ^ 2 / 16 * (64 / c0 ^ 2) = 4 := by field_simp [hc0.ne']; norm_num
          linarith [hnu_lb]
        have hM2_le_n : M * M ≤ n := by
          have h1 : (M : ℝ) ^ 2 ≤ (n : ℝ) := by
            have := (le_div_iff₀ (sq_pos_of_pos hM_pos)).mp hnu_ge4; linarith
          have h2 : M ^ 2 ≤ n := by exact_mod_cast h1
          rwa [sq] at h2
        let cellSet : Fin M × Fin M → Set (ℝ × ℝ) := fun c =>
          Set.Ico ((c.1.val : ℝ) / M) (((c.1.val : ℝ) + 1) / M) ×ˢ
          Set.Ico ((c.2.val : ℝ) / M) (((c.2.val : ℝ) + 1) / M)
        let cnt : Fin M × Fin M → (Fin n → ℝ × ℝ) → ℝ := fun c p =>
          ∑ i : Fin n, if p i ∈ cellSet c then (1 : ℝ) else 0
        let U : Set (Fin n → ℝ × ℝ) := Set.univ.pi fun _ : Fin n => Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
        let badC : Fin M × Fin M → Set (Fin n → ℝ × ℝ) := fun c =>
          { p | cnt c p < nu / 2 ∨ 3 * nu / 2 < cnt c p }
        let Bad : Set (Fin n → ℝ × ℝ) := Uᶜ ∪ ⋃ c ∈ (Finset.univ : Finset (Fin M × Fin M)), badC c
        have hBad_meas : MeasurableSet Bad := by
          refine hunit_meas.compl.union (MeasurableSet.biUnion (Finset.countable_toSet _) fun c _ => ?_)
          have hcm : Measurable (cnt c) := Finset.measurable_sum Finset.univ fun i _ =>
            Measurable.ite (measurable_pi_apply i (measurableSet_Ico.prod measurableSet_Ico))
              measurable_const measurable_const
          exact show MeasurableSet ({ p | cnt c p < nu / 2 } ∪ { p | 3 * nu / 2 < cnt c p }) from
            (measurableSet_lt hcm measurable_const).union (measurableSet_lt measurable_const hcm)
        have hBad_prob : dda_rggMeasure n Bad ≤
            ENNReal.ofReal (2 * (n : ℝ) * Real.exp (-(c0 ^ 2 / 160) * (Real.log (n : ℝ)) ^ (1 + eps))) := by
          have hUc : dda_rggMeasure n Uᶜ = 0 := by
            rw [MeasureTheory.measure_compl hunit_meas (MeasureTheory.measure_ne_top _ _),
                MeasureTheory.measure_univ, hunit_prob, tsub_self]
          calc dda_rggMeasure n Bad
              ≤ dda_rggMeasure n Uᶜ +
                  ∑ c ∈ (Finset.univ : Finset (Fin M × Fin M)), dda_rggMeasure n (badC c) :=
                (MeasureTheory.measure_union_le _ _).trans
                  (add_le_add le_rfl (MeasureTheory.measure_biUnion_finset_le _ _))
            _ = ∑ c ∈ (Finset.univ : Finset (Fin M × Fin M)), dda_rggMeasure n (badC c) := by
                rw [hUc, zero_add]
            _ ≤ ∑ _c ∈ (Finset.univ : Finset (Fin M × Fin M)), ENNReal.ofReal (2 * Real.exp (-nu / 10)) :=
                Finset.sum_le_sum fun c _ => dda_rgg_cell_bad_prob n M (by omega) c
            _ = ENNReal.ofReal (((M * M : ℕ) : ℝ) * (2 * Real.exp (-nu / 10))) := by
                rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
                congr 1
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ENNReal.ofReal (2 * (n : ℝ) * Real.exp (-(c0 ^ 2 / 160) * (Real.log (n : ℝ)) ^ (1 + eps))) := by
                apply ENNReal.ofReal_le_ofReal
                have h1 : ((M * M : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hM2_le_n
                have h2 : Real.exp (-nu / 10) ≤
                    Real.exp (-(c0 ^ 2 / 160) * (Real.log (n : ℝ)) ^ (1 + eps)) :=
                  Real.exp_le_exp.mpr (by linarith [hnu_lb])
                nlinarith [Real.exp_pos (-nu / 10)]
        refine ⟨Badᶜ, hBad_meas.compl, ?_, fun p hp => ?_⟩
        · have hcomp : (dda_rggMeasure n Badᶜ).toReal = 1 - (dda_rggMeasure n Bad).toReal := by
            rw [MeasureTheory.measure_compl hBad_meas (MeasureTheory.measure_ne_top _ _),
                MeasureTheory.measure_univ,
                ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one ENNReal.one_ne_top,
                ENNReal.toReal_one]
          have hbad_r : (dda_rggMeasure n Bad).toReal ≤ eta n := by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_prob
            rw [ENNReal.toReal_ofReal (by positivity)] at h1
            have h2 : (dda_rggMeasure n Bad).toReal ≤ 1 := by
              have hle1 : dda_rggMeasure n Bad ≤ 1 := MeasureTheory.prob_le_one
              simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1
            dsimp [eta]; simp only [hn_small, ↓reduceIte]; exact le_min h2 h1
          linarith
        · have hpU : p ∈ U := by
            by_contra h; exact hp (Or.inl h)
          have hunit_p : ∀ i : Fin n, (p i).1 ∈ Set.Ico (0 : ℝ) 1 ∧ (p i).2 ∈ Set.Ico (0 : ℝ) 1 :=
            fun i => hpU i (Set.mem_univ i)
          have hcnt_p : ∀ c : Fin M × Fin M,
              nu / 2 ≤ ((Finset.univ.filter (fun i : Fin n => p i ∈ cellSet c)).card : ℝ) ∧
              ((Finset.univ.filter (fun i : Fin n => p i ∈ cellSet c)).card : ℝ) ≤ 3 * nu / 2 := by
            intro c
            have hnot : ¬ (cnt c p < nu / 2 ∨ 3 * nu / 2 < cnt c p) :=
              fun h => hp (Or.inr (Set.mem_biUnion (Finset.mem_univ c) h))
            push_neg at hnot
            have hsum_eq : cnt c p = ((Finset.univ.filter (fun i : Fin n => p i ∈ cellSet c)).card : ℝ) := by
              dsimp [cnt]; simp [Finset.sum_boole]
            rwa [← hsum_eq]
          obtain ⟨hconn, hgap_r⟩ := dda_rgg_good_gap hn hM_ge2 hr_pos hr_lb hr_ub p hunit_p hcnt_p hnu_ge4
          have hpow_ge : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 + eps) := by
            have := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (show (1 : ℝ) ≤ 1 + eps by linarith)
            rwa [Real.rpow_one] at this
          have hr2_lb : c0 ^ 2 * Real.log (n : ℝ) / (n : ℝ) ≤ r ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity) hr 2
            rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc] at h1
            have h2 := mul_le_mul_of_nonneg_left hpow_ge (show 0 ≤ c0 ^ 2 / (n : ℝ) by positivity)
            rw [show c0 ^ 2 / (n : ℝ) * Real.log (n : ℝ) = c0 ^ 2 * Real.log (n : ℝ) / (n : ℝ) by ring,
                show c0 ^ 2 / (n : ℝ) * (Real.log (n : ℝ)) ^ (1 + eps) =
                  c0 ^ 2 * (Real.log (n : ℝ)) ^ (1 + eps) / (n : ℝ) by ring] at h2
            exact h2.trans h1
          have hgap : c_gap * Real.log (n : ℝ) / (n : ℝ) ≤ 1 - dda_sigma2 hn (dda_lazyStoch (dda_rgg p r)) := by
            have h1 : (c0 ^ 2 / (4 * (10 : ℝ) ^ 16)) * (Real.log (n : ℝ) / (n : ℝ)) ≤ r ^ 2 / (4 * (10 : ℝ) ^ 16) := by
              have := div_le_div_of_nonneg_right hr2_lb (by norm_num : (0 : ℝ) ≤ 4 * (10 : ℝ) ^ 16)
              rwa [show c0 ^ 2 * Real.log (n : ℝ) / (n : ℝ) / (4 * (10 : ℝ) ^ 16) =
                (c0 ^ 2 / (4 * (10 : ℝ) ^ 16)) * (Real.log (n : ℝ) / (n : ℝ)) by ring] at this
            have h2 : c_gap * (Real.log (n : ℝ) / (n : ℝ)) ≤
                (c0 ^ 2 / (4 * (10 : ℝ) ^ 16)) * (Real.log (n : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            linarith [hgap_r, h1, h2, show c_gap * Real.log (n : ℝ) / (n : ℝ) = c_gap * (Real.log (n : ℝ) / (n : ℝ)) by ring]
          exact hfinish p hconn hgap

/-! ### Claim 11: Corollary 1 (d) (Expanders with bounded degree ratio) -/

/-- Corollary 1 (d) (Section 3.2): Convergence rate on expanders with bounded degree ratio. -/
def claim_7 : Prop :=
  ∀ (C_d gamma0 : ℝ), 1 ≤ C_d → 0 < gamma0 →
    ∃ C : ℝ, 0 < C ∧
    ∀ (n d : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      dda_dmax G ≤ C_d * dda_dmin (by omega) G →
      gamma0 ≤ (dda_normLap_herm G).eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ →
      ∀ (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
        (X : Set (EuclideanSpace ℝ (Fin d)))
        (psi : EuclideanSpace ℝ (Fin d) → ℝ)
        (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        dda_IsProxSetup nrm X psi grad_psi →
        ∀ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L R : ℝ), 0 < L → 0 < R →
        (∀ i, ConvexOn ℝ Set.univ (f i)) →
        (∀ i, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ L * nrm (a - b)) →
        (∀ i, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ L) →
        let P := dda_lazyStoch G
        ∀ (alpha : ℕ → ℝ),
          (∀ t : ℕ, 1 ≤ t → alpha t = R * Real.sqrt (1 - dda_sigma2 hn P) /
            (4 * L * Real.sqrt (t : ℝ))) →
        ∀ (x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)),
          dda_IsDDARunFrom1 X psi f P alpha x z g →
          ∀ (T : ℕ), 1 ≤ T →
          ∀ x_star ∈ X, psi x_star ≤ R ^ 2 →
          ∀ i : Fin n,
            dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star ≤
              C * (R * L / Real.sqrt T) * Real.log ((T : ℝ) * (n : ℝ))

theorem prove_claim_7 : claim_7 := by
  intro C_d gamma0 hCd hgamma
  refine ⟨16 * Real.sqrt (C_d / gamma0), by positivity, ?_⟩
  intro n d hn G _ hconn hratio hgap_L nrm X psi grad_psi hp f L R hL hR hconv hlip hsg P alpha halpha x z g hrun T hT x_star hx_star hpsi_le i
  have hdeg := dda_deg_pos_of_conn hn hconn
  have hdmin_ge : (1 : ℝ) ≤ dda_dmin (by omega) G := by
    unfold dda_dmin
    exact_mod_cast (Finset.le_inf' _ _ fun j _ => hdeg j)
  have hsig_le := dda_lazyStoch_sigma2_le hn G hconn
  have hgap_lb : gamma0 / (4 * C_d) ≤ 1 - dda_sigma2 hn P := by
    have h1 : dda_dmax G + 1 ≤ 2 * C_d * dda_dmin (by omega) G := by nlinarith
    have h2 : 1 / (4 * C_d) ≤ dda_dmin (by omega) G / (2 * (dda_dmax G + 1)) := by
      have hd_pos : 0 < dda_dmax G + 1 := by unfold dda_dmax; positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hdmin_nn : 0 ≤ dda_dmin (by omega) G := by unfold dda_dmin; positivity
    have hdmax_pos : 0 < 2 * (dda_dmax G + 1) := by unfold dda_dmax; positivity
    have h3 : (1 / (4 * C_d)) * gamma0 ≤
        dda_dmin (by omega) G / (2 * (dda_dmax G + 1)) *
          (dda_normLap_herm G).eigenvalues₀ ⟨n - 2, by rw [Fintype.card_fin]; omega⟩ :=
      mul_le_mul h2 hgap_L hgamma.le (div_nonneg hdmin_nn hdmax_pos.le)
    linarith [hsig_le, h3, (show (1 / (4 * C_d)) * gamma0 = gamma0 / (4 * C_d) by ring)]
  have hsig_lt : dda_sigma2 hn P < 1 := by linarith [div_pos hgamma (by positivity : (0 : ℝ) < 4 * C_d)]
  have hconv_thm := prove_claim_3 n d hn nrm X psi grad_psi hp f L R hL hR hconv hlip hsg P
    (dda_lazyStoch_ds G) hsig_lt alpha halpha x z g hrun T hT x_star hx_star hpsi_le i
  have hlog_le : Real.log ((T : ℝ) * Real.sqrt n) ≤ Real.log ((T : ℝ) * (n : ℝ)) := by
    apply Real.log_le_log (mul_pos (Nat.cast_pos.mpr hT) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [Real.sqrt_le_iff]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hinv_le : 1 / Real.sqrt (1 - dda_sigma2 hn P) ≤ 2 * Real.sqrt (C_d / gamma0) := by
    have hCd_nn : 0 ≤ C_d := by linarith
    have hg_pos : 0 < 1 - dda_sigma2 hn P := by linarith
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hg_pos)]
    have hsq : (1 : ℝ) ^ 2 ≤ (2 * Real.sqrt (C_d / gamma0) * Real.sqrt (1 - dda_sigma2 hn P)) ^ 2 := by
      rw [one_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hg_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hgap_lb (show 0 ≤ 4 * (C_d / gamma0) by positivity)
      have heq : 4 * (C_d / gamma0) * (gamma0 / (4 * C_d)) = 1 := by
        field_simp [hgamma.ne', (by linarith : C_d ≠ 0)]
      linarith
    have hnn : 0 ≤ 2 * Real.sqrt (C_d / gamma0) * Real.sqrt (1 - dda_sigma2 hn P) := by positivity
    exact le_of_sq_le_sq hsq hnn
  have hlog_nn : 0 ≤ Real.log ((T : ℝ) * Real.sqrt n) :=
    Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have h2 : (1 : ℝ) ≤ Real.sqrt n := by rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; norm_cast; omega
      nlinarith)
  calc dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star
      ≤ 8 * (R * L / Real.sqrt T) * (Real.log ((T : ℝ) * Real.sqrt n) / Real.sqrt (1 - dda_sigma2 hn P)) := hconv_thm
    _ ≤ 8 * (R * L / Real.sqrt T) * (Real.log ((T : ℝ) * (n : ℝ)) * (2 * Real.sqrt (C_d / gamma0))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_eq_mul_one_div]
        exact mul_le_mul hlog_le hinv_le (by positivity) (le_trans hlog_nn hlog_le)
    _ = 16 * Real.sqrt (C_d / gamma0) * (R * L / Real.sqrt T) * Real.log ((T : ℝ) * (n : ℝ)) := by ring

/-! ### Claim 12: Proposition 1 (Tightness of spectral gap scaling) -/

/-- Proposition 1 (Section 3.2): Lower bound T = Omega(1 / (1 - sigma_2(P))) on lazy walk P = (I + P_n(G))/2. -/
def aux_claim_12 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    let P := dda_lazyStoch G
    ∀ (c : ℝ), 0 < c → c ≤ 1 / 3 →
    ∀ (alpha : ℕ → ℝ), (∀ t, 0 < alpha t) → Antitone alpha →
    let X : Set (EuclideanSpace ℝ (Fin 1)) := { x | |x 0| ≤ 1 }
    let psi : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (1 / 2 : ℝ) * (x 0) ^ 2
    ∃ (f : Fin n → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin 1))
      (x_star : EuclideanSpace ℝ (Fin 1)),
      (∀ i, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i a b, |f i a - f i b| ≤ (c + 1) * ‖a - b‖) ∧
      dda_IsDDARun X psi f P alpha x z g ∧
      x_star ∈ X ∧
      (∀ y ∈ X, dda_avgFun f x_star ≤ dda_avgFun f y) ∧
      ∀ (T : ℕ), 1 ≤ T → (T : ℝ) < 1 / (1 - dda_sigma2 hn P) →
        ∃ i : Fin n, c ≤ dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star

-- === MODULE: M11_Part.lean ===
theorem aux_prove_claim_12 : aux_claim_12 := by
  intro n hn G _ hconn P c hc hc3 alpha hpos _hanti X psi
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdeg := dda_deg_pos_of_conn hn hconn
  have hP_ds : dda_IsDoublyStochastic P := dda_lazyStoch_ds G
  have hP_herm : P.IsHermitian := dda_lazyStoch_herm G
  have hP_psd : ∀ v : Fin n → ℝ, 0 ≤ ∑ i : Fin n, v i * (P.mulVec v) i := by
    intro v
    have heigs := dda_normLap_eig_bounds hn G hdeg
    have hrel := dda_modStoch_eig_rel G hdeg v
    have hlazy : ∑ i : Fin n, v i * (P.mulVec v) i =
        (1 / 2 : ℝ) * (∑ i : Fin n, (v i) ^ 2 + ∑ i : Fin n, v i * ((dda_modStoch G).mulVec v) i) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [P, dda_lazyStoch, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => Real.sqrt (G.degree i) * v i)
    have hlam_ub := dda_herm_quad_le_max (by omega) (dda_normLap_herm G) y
    have hlam1_le : (dda_normLap_herm G).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ ≤ 2 :=
      (heigs.1 _).2
    have hy_le : ∑ i : Fin n, (y i) ^ 2 ≤ dda_dmax G * ∑ i : Fin n, (v i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [y, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (dda_deg_le_dmax G i) (sq_nonneg _)
    have hd_pos : 0 < dda_dmax G + 1 := by unfold dda_dmax; positivity
    have hq_le : ∑ i : Fin n, y i * ((dda_normLap G).mulVec y) i ≤
        2 * (dda_dmax G + 1) * ∑ i : Fin n, (v i) ^ 2 := by
      have hy_nn : 0 ≤ ∑ i : Fin n, (y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hv_nn : 0 ≤ ∑ i : Fin n, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hq_le hd_pos.le
    dsimp only at hrel
    rw [one_div_mul_eq_div] at hrel
    have hmod_ge : -∑ i : Fin n, (v i) ^ 2 ≤ ∑ i : Fin n, v i * ((dda_modStoch G).mulVec v) i := by
      rw [hrel]
      have : (2 * (dda_dmax G + 1) * ∑ i : Fin n, (v i) ^ 2) / (dda_dmax G + 1) =
          2 * ∑ i : Fin n, (v i) ^ 2 := by field_simp [hd_pos.ne']
      linarith
    linarith
  -- Find an eigenvector v of P with eigenvalue sigma_2(P) orthogonal to 1
  have hP_eig_bd : ∀ k : Fin (Fintype.card (Fin n)), 0 ≤ hP_herm.eigenvalues₀ k ∧ hP_herm.eigenvalues₀ k ≤ 1 := by
    intro k
    let ek := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k
    let bk := hP_herm.eigenvectorBasis ek
    have hbn : ∑ i : Fin n, (bk i) ^ 2 = 1 := dda_basis_sum_sq hP_herm ek
    have hq : ∑ i : Fin n, bk i * (P.mulVec bk) i = hP_herm.eigenvalues₀ k := by
      rw [dda_basis_quad_eq hP_herm ek, dda_eig_at hP_herm]
    constructor
    · rw [← hq]; exact hP_psd bk
    · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => bk i) (fun i => P.mulVec bk i)
      have hl2 := dda_ds_l2_le hP_ds bk
      rw [hbn, one_mul] at hcs
      have hsq : hP_herm.eigenvalues₀ k ^ 2 ≤ 1 := by rw [← hq]; nlinarith
      nlinarith
  have hP_eig0 : hP_herm.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ = 1 := by
    apply le_antisymm (hP_eig_bd _).2
    let oneV : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    have hq := dda_herm_quad_le_max (by omega) hP_herm oneV
    rw [dda_ds_mul_ones hP_ds] at hq
    have hp : 0 < ∑ _i : Fin n, (1 : ℝ) ^ 2 := by simp; omega
    have heq : ∑ i : Fin n, oneV i * oneV i = ∑ i : Fin n, (oneV i) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [heq] at hq; nlinarith
  let lam2 := hP_herm.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩
  have hexists_ve : ∃ ve : EuclideanSpace ℝ (Fin n),
      P.mulVec ve = lam2 • ve ∧ ∑ i : Fin n, ve i = 0 ∧ 0 < ∑ i : Fin n, (ve i) ^ 2 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let k0 := e ⟨0, by rw [Fintype.card_fin]; omega⟩
    let k1 := e ⟨1, by rw [Fintype.card_fin]; omega⟩
    let b0 := hP_herm.eigenvectorBasis k0
    let b1 := hP_herm.eigenvectorBasis k1
    let oneV : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    have hne : k0 ≠ k1 := by
      intro h; have := congr_arg (fun k => (e.symm k).val) h; simp [k0, k1] at this
    have he0 : hP_herm.eigenvalues k0 = 1 := (dda_eig_at hP_herm _).trans hP_eig0
    have he1 : hP_herm.eigenvalues k1 = lam2 := dda_eig_at hP_herm _
    by_cases h11 : lam2 = 1
    · obtain ⟨c0, c1, horth, hpos⟩ := dda_exists_orth_in_span2 oneV b0 b1
        (hP_herm.eigenvectorBasis.orthonormal.1 k0)
        (hP_herm.eigenvectorBasis.orthonormal.1 k1)
        (hP_herm.eigenvectorBasis.orthonormal.2 hne)
      refine ⟨c0 • b0 + c1 • b1, ?_, ?_, hpos⟩
      · have h0 := hP_herm.mulVec_eigenvectorBasis k0; rw [he0, ← h11] at h0
        have h1 := hP_herm.mulVec_eigenvectorBasis k1; rw [he1] at h1
        change P.mulVec (c0 • b0.ofLp + c1 • b1.ofLp) = lam2 • (c0 • b0.ofLp + c1 • b1.ofLp)
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h0, h1]
        rw [smul_add, smul_comm c0 lam2, smul_comm c1 lam2]
      · simpa [oneV, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using horth
    · refine ⟨b1, ?_, ?_, ?_⟩
      · have h1 := hP_herm.mulVec_eigenvectorBasis k1; rwa [he1] at h1
      · have hlt : lam2 < 1 := lt_of_le_of_ne (hP_eig_bd _).2 h11
        have h1 : inner ℝ oneV (P.toEuclideanLin b1) = lam2 * inner ℝ oneV b1 := by
          have hm : P.toEuclideanLin b1 = lam2 • b1 := by
            ext i
            have := hP_herm.mulVec_eigenvectorBasis k1; rw [he1] at this
            simpa [Matrix.toLpLin_apply] using congr_fun this i
          rw [hm, real_inner_smul_right]
        have h2 : inner ℝ oneV (P.toEuclideanLin b1) = inner ℝ oneV b1 :=
          dda_inner_ones_mulVec hP_ds b1
        have horth : inner ℝ oneV b1 = 0 := by nlinarith
        simpa [oneV, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using horth
      · rw [dda_basis_sum_sq hP_herm k1]; norm_num
  obtain ⟨ve, hve_eig0, hve_sum, hve_pos⟩ := hexists_ve
  have hlam2_eq_sig : dda_sigma2 hn P = lam2 := by
    apply le_antisymm
    · refine dda_sigma2_symm_eq hn hP_ds hP_herm (hP_eig_bd _).1 ?_
      intro v hv
      let oneV : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
      have hone_ne : oneV ≠ 0 := by
        intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, by omega⟩; norm_num [oneV] at this
      have hone_eig : P.mulVec oneV =
          (hP_herm.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩) • oneV := by
        rw [hP_eig0, one_smul]; exact dda_ds_mul_ones hP_ds
      rw [abs_of_nonneg (hP_psd v)]
      exact dda_herm_quad_le_second hn hP_herm hone_ne hone_eig hv
    · have hc := dda_ds_orth_contraction hn hP_ds ve hve_sum
      rw [hve_eig0] at hc
      have hl : ∑ i : Fin n, (lam2 • (ve : Fin n → ℝ)) i ^ 2 = lam2 ^ 2 * ∑ i : Fin n, (ve i) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [mul_pow]
      rw [hl] at hc
      have hsq : lam2 ^ 2 ≤ dda_sigma2 hn P ^ 2 := by nlinarith
      nlinarith [dda_sigma2_nonneg hn P, (hP_eig_bd ⟨1, by rw [Fintype.card_fin]; omega⟩).1]
  have hve_eig : P.mulVec ve = dda_sigma2 hn P • ve := by rwa [hlam2_eq_sig]
  have hve_ne : ve ≠ 0 := by
    intro h0; rw [h0] at hve_pos; simp at hve_pos
  -- Normalize w := ve / max |ve_i|, flipping sign so some i0 has w i0 = -1
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |ve i|)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hM_pos : 0 < |ve i0| := by
    by_contra hle; push Not at hle
    have hzero : ve = 0 := by
      ext i
      have : |ve i| ≤ 0 := le_trans (hi0_max i (Finset.mem_univ i)) hle
      exact abs_nonpos_iff.mp this
    exact hve_ne hzero
  let sgn : ℝ := if ve i0 < 0 then 1 else -1
  let w : Fin n → ℝ := fun i => (sgn / |ve i0|) * ve i
  have hw_i0 : w i0 = -1 := by
    dsimp [w, sgn]; split_ifs with hlt
    · rw [abs_of_neg hlt]; field_simp [hlt.ne]
    · push Not at hlt
      have hpos : 0 < ve i0 := lt_of_le_of_ne hlt (fun h => by rw [← h, abs_zero] at hM_pos; linarith)
      rw [abs_of_pos hpos]; field_simp [hpos.ne']
  have hw_abs : ∀ i : Fin n, |w i| ≤ 1 := by
    intro i; dsimp [w]
    rw [abs_mul, abs_div, abs_of_pos hM_pos]
    have hs1 : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    rw [hs1, one_div_mul_eq_div, div_le_one hM_pos]
    exact hi0_max i (Finset.mem_univ i)
  have hw_sum : ∑ i : Fin n, w i = 0 := by
    simp only [w, ← Finset.mul_sum, hve_sum, mul_zero]
  have hw_eig : P.mulVec w = dda_sigma2 hn P • w := by
    funext i
    have hi := congr_fun hve_eig i
    simp only [w, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi ⊢
    calc ∑ j : Fin n, P i j * (sgn / |ve i0| * ve j)
        = (sgn / |ve i0|) * ∑ j : Fin n, P i j * ve j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = dda_sigma2 hn P * (sgn / |ve i0| * ve i) := by rw [hi]; ring
  -- Construct hard problem: f_i(x) = (c + w_i) * x_0 on X = [-1, 1], x* = -1
  let f : Fin n → EuclideanSpace ℝ (Fin 1) → ℝ := fun i a => (c + w i) * a 0
  let g : ℕ → Fin n → EuclideanSpace ℝ (Fin 1) := fun _ i => EuclideanSpace.single 0 (c + w i)
  let s : ℝ := dda_sigma2 hn P
  let zval : ℕ → Fin n → ℝ := fun t i =>
    c * ((t - 1 : ℕ) : ℝ) + (∑ r ∈ Finset.range (t - 1), s ^ r) * w i
  let z : ℕ → Fin n → EuclideanSpace ℝ (Fin 1) := fun t i => EuclideanSpace.single 0 (zval t i)
  let x : ℕ → Fin n → EuclideanSpace ℝ (Fin 1) := fun t i =>
    EuclideanSpace.single 0 (max (-1) (min 1 (-(alpha (t - 1) * zval t i))))
  let x_star : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
  have hs0 : ∀ r : ℝ, (EuclideanSpace.single (0 : Fin 1) r) 0 = r :=
    fun r => by simp [EuclideanSpace.single]
  have hf_avg : ∀ a : EuclideanSpace ℝ (Fin 1), dda_avgFun f a = c * a 0 := by
    intro a; unfold dda_avgFun
    simp only [f, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, hw_sum, add_zero]
    field_simp [hn_pos.ne']
  refine ⟨f, x, z, g, x_star, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨convex_univ, fun a _ b _ u v _ _ _ => ?_⟩
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  · intro i a b
    simp only [f, ← mul_sub, abs_mul]
    have h1 : |c + w i| ≤ c + 1 := by
      have := abs_add_le c (w i)
      rw [abs_of_pos hc] at this; linarith [hw_abs i]
    have h2 : |a 0 - b 0| ≤ ‖a - b‖ := by
      have := PiLp.norm_apply_le (a - b) (0 : Fin 1)
      simpa [Real.norm_eq_abs] using this
    exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; ext j; fin_cases j; simp [z, zval, hs0]
    · intro t _ i a
      simp only [f, g]
      have hinn : inner ℝ (EuclideanSpace.single (0 : Fin 1) (c + w i)) (a - x t i) =
          (c + w i) * (a 0 - (x t i) 0) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hs0]; ring
      linarith
    · intro t ht i; ext j; fin_cases j
      change (z (t + 1) i) 0 = (∑ l : Fin n, P i l • z t l) 0 + (g t i) 0
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [z, g, PiLp.smul_apply, smul_eq_mul, hs0]
      have hpow_w : ∀ r : ℕ, ∑ l : Fin n, P i l * (s ^ r * w l) = s ^ (r + 1) * w i := by
        intro r
        have hw_i := congr_fun hw_eig i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hw_i
        calc ∑ l : Fin n, P i l * (s ^ r * w l)
            = s ^ r * ∑ l : Fin n, P i l * w l := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = s ^ r * (s * w i) := by rw [hw_i]
          _ = s ^ (r + 1) * w i := by ring
      simp only [zval, Nat.add_sub_cancel, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hP_ds.2.1 i, one_mul]
      have hsum_w : ∑ l : Fin n, P i l * ((∑ r ∈ Finset.range (t - 1), s ^ r) * w l) =
          (∑ r ∈ Finset.range (t - 1), s ^ (r + 1)) * w i := by
        calc ∑ l : Fin n, P i l * ((∑ r ∈ Finset.range (t - 1), s ^ r) * w l)
            = ∑ l : Fin n, ∑ r ∈ Finset.range (t - 1), P i l * (s ^ r * w l) :=
              Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ r ∈ Finset.range (t - 1), ∑ l : Fin n, P i l * (s ^ r * w l) := Finset.sum_comm
          _ = ∑ r ∈ Finset.range (t - 1), s ^ (r + 1) * w i :=
              Finset.sum_congr rfl fun r _ => hpow_w r
          _ = _ := (Finset.sum_mul _ _ _).symm
      have hsum_w' : (∑ x : Fin n, P i x * (∑ x ∈ Finset.range (t - 1), s ^ x)) * w i =
          (∑ x ∈ Finset.range (t - 1), s ^ x) * w i := by
        rw [← Finset.sum_mul, hP_ds.2.1 i, one_mul]
      have hfull : ∑ x : Fin n, P i x * ((∑ r ∈ Finset.range (t - 1), s ^ r) * w x) =
          (∑ r ∈ Finset.range (t - 1), s ^ (r + 1)) * w i := hsum_w
      have ht_cast : (t : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show t = t - 1 + 1 by omega)
      have hrange : ∑ r ∈ Finset.range t, s ^ r = 1 + ∑ r ∈ Finset.range (t - 1), s ^ (r + 1) := by
        have := Finset.sum_range_succ' (fun r => s ^ r) (t - 1)
        rw [show t - 1 + 1 = t by omega, pow_zero] at this
        linarith
      have hsimp : ∑ l : Fin n, P i l * (c * ((t - 1 : ℕ) : ℝ) + (∑ r ∈ Finset.range (t - 1), s ^ r) * w l) =
          c * ((t - 1 : ℕ) : ℝ) + (∑ r ∈ Finset.range (t - 1), s ^ (r + 1)) * w i := by
        calc _ = (∑ l : Fin n, P i l) * (c * ((t - 1 : ℕ) : ℝ)) +
              ∑ l : Fin n, P i l * ((∑ r ∈ Finset.range (t - 1), s ^ r) * w l) := by
                rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [hP_ds.2.1 i, one_mul, hsum_w]
      have hsum_eq : ∑ l : Fin n, P i l * zval t l =
          c * ((t - 1 : ℕ) : ℝ) + (∑ r ∈ Finset.range (t - 1), s ^ (r + 1)) * w i := hsimp
      rw [ht_cast, hrange]; dsimp only [zval] at hsum_eq ⊢
      linarith [hsum_eq, hsum_w, hsum_w']
    · intro t ht i
      have ha : 0 < alpha (t - 1) := hpos (t - 1)
      let pval := max (-1 : ℝ) (min 1 (-(alpha (t - 1) * zval t i)))
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [X, Set.mem_ofPred_eq, x, hs0, pval]
        rw [abs_le]; constructor
        · exact le_max_left _ _
        · exact max_le (by norm_num) (min_le_left _ _)
      · have hinn : ∀ a : EuclideanSpace ℝ (Fin 1),
            inner ℝ (z t i) a + psi a / alpha (t - 1) =
              ((a 0 + alpha (t - 1) * zval t i) ^ 2 - (alpha (t - 1) * zval t i) ^ 2) /
                (2 * alpha (t - 1)) := by
          intro a
          have h1 : inner ℝ (z t i) a = zval t i * a 0 := by
            simp [z, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hs0]; ring
          rw [h1]; dsimp [psi]; field_simp [ha.ne']; ring
        rw [hinn (x t i), hinn y]
        apply div_le_div_of_nonneg_right _ (by linarith)
        have hsq_le : (pval + alpha (t - 1) * zval t i) ^ 2 ≤ (y 0 + alpha (t - 1) * zval t i) ^ 2 := by
          let u := -(alpha (t - 1) * zval t i)
          have hye : -1 ≤ y 0 ∧ y 0 ≤ 1 := abs_le.mp (show |y 0| ≤ 1 from hy)
          rw [show pval + alpha (t - 1) * zval t i = pval - u by dsimp [u]; ring,
            show y 0 + alpha (t - 1) * zval t i = y 0 - u by dsimp [u]; ring]
          dsimp [pval, u]
          by_cases h1 : u ≤ -1
          · rw [min_eq_right (by linarith), max_eq_left h1]; nlinarith [hye.1]
          · by_cases h2 : 1 ≤ u
            · rw [min_eq_left h2, max_eq_right (by norm_num)]; nlinarith [hye.2]
            · push Not at h1 h2
              rw [min_eq_right h2.le, max_eq_right h1.le]; nlinarith [sq_nonneg (y 0 - u)]
        simp only [x, hs0]; linarith
  · simp [X, x_star, hs0]
  · intro y hy; rw [hf_avg, hf_avg, hs0]
    have hye : -1 ≤ y 0 ∧ y 0 ≤ 1 := abs_le.mp (show |y 0| ≤ 1 from hy)
    nlinarith [hye.1]
  · intro T hT hT_lt
    refine ⟨i0, ?_⟩
    have hgap_pos : 0 < 1 - s := by
      by_contra hle; push Not at hle
      have : 1 / (1 - s) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hle
      have : (1 : ℝ) ≤ T := by exact_mod_cast hT
      linarith
    have hgeom : ∀ k : ℕ, (1 - s) * ∑ r ∈ Finset.range k, s ^ r = 1 - s ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have hz_nonpos : ∀ t ∈ Finset.Icc 1 T, zval t i0 ≤ 0 := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
      let k := t - 1
      have hku : (k : ℝ) * (1 - s) ≤ 1 := by
        have h1 : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show k ≤ T by omega)
        have h2 : (T : ℝ) * (1 - s) < 1 := by rwa [lt_div_iff₀ hgap_pos] at hT_lt
        nlinarith
      have hsk_le : s ^ k ≤ Real.exp (-((k : ℝ) * (1 - s))) := by
        have h1 : s ≤ Real.exp (-(1 - s)) := by
          have := Real.add_one_le_exp (-(1 - s)); linarith
        have h2 := pow_le_pow_left₀ (dda_sigma2_nonneg hn P) h1 k
        rwa [← Real.exp_nat_mul, show (k : ℝ) * -(1 - s) = -((k : ℝ) * (1 - s)) by ring] at h2
      have hexp_le : Real.exp (-((k : ℝ) * (1 - s))) ≤ 1 - (1 - Real.exp (-1)) * ((k : ℝ) * (1 - s)) := by
        have hu0 : 0 ≤ (k : ℝ) * (1 - s) := by positivity
        have hcv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
          (show 0 ≤ 1 - (k : ℝ) * (1 - s) by linarith) hu0 (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hcv
        linarith
      have he1 : (1 / 3 : ℝ) ≤ 1 - Real.exp (-1) := by
        have h := Real.exp_one_gt_d9
        have : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
        rw [this]
        have : (Real.exp 1)⁻¹ ≤ 2 / 3 := by
          rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
        linarith
      have hlb : c * (k : ℝ) * (1 - s) ≤ 1 - s ^ k := by
        have h1 : c * ((k : ℝ) * (1 - s)) ≤ (1 / 3 : ℝ) * ((k : ℝ) * (1 - s)) :=
          mul_le_mul_of_nonneg_right hc3 (mul_nonneg (Nat.cast_nonneg _) hgap_pos.le)
        have h2 : (1 / 3 : ℝ) * ((k : ℝ) * (1 - s)) ≤ (1 - Real.exp (-1)) * ((k : ℝ) * (1 - s)) :=
          mul_le_mul_of_nonneg_right he1 (mul_nonneg (Nat.cast_nonneg _) hgap_pos.le)
        linarith
      have hsum_ge : c * (k : ℝ) ≤ ∑ r ∈ Finset.range k, s ^ r := by
        have hg := hgeom k; nlinarith
      simp only [zval, hw_i0]; linarith
    have hx_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ (x t i0) 0 := by
      intro t ht; simp only [x, hs0]
      have hz := hz_nonpos t ht
      have hprod : 0 ≤ -(alpha (t - 1) * zval t i0) := by
        have := mul_nonpos_of_nonneg_of_nonpos (hpos (t - 1)).le hz; linarith
      exact le_trans (le_min zero_le_one hprod) (le_max_right _ _)
    have havg_nn : 0 ≤ (dda_runAvg x T i0) 0 := by
      change 0 ≤ ((1 / (T : ℝ)) • ∑ t ∈ Finset.Icc 1 T, x t i0) 0
      rw [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
      exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg hx_nn)
    rw [hf_avg, hf_avg, hs0]; nlinarith

/-! ### Stage D: Theorem 3 (stochastic communication) and Theorem 4 (verbatim statement) -/

/-- Distributed dual averaging run with time-varying communication matrices P(t). -/
def dda_IsDDARunTV {n d : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (alpha : ℕ → ℝ)
    (x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, z 1 i = 0) ∧
  (∀ t, 1 ≤ t → ∀ i, dda_IsSubgrad (f i) (x t i) (g t i)) ∧
  (∀ t, 1 ≤ t → ∀ i, z (t + 1) i = (∑ j : Fin n, P t i j • z t j) + g t i) ∧
  (∀ t, 1 ≤ t → ∀ i, dda_IsProj X psi (z t i) (alpha (t - 1)) (x t i))

/-- Product Phi(t, s) = P(t) * P(t-1) * ... * P(s) for s <= t, identity for s > t. -/
def dda_phiMat {n : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (t s : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if h : s ≤ t then
    if s = t then P t else P t * dda_phiMat P (t - 1) s
  else 1
termination_by t + 1 - s

private lemma dda_phiMat_eq_one {n : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ) {t s : ℕ}
    (h : t < s) : dda_phiMat P t s = 1 := by
  rw [dda_phiMat]; simp [Nat.not_le.mpr h]

lemma dda_phiMat_self {n : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    dda_phiMat P t t = P t := by
  rw [dda_phiMat]; simp

lemma dda_phiMat_succ_left {n : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ) {t s : ℕ}
    (h : s ≤ t) : dda_phiMat P (t + 1) s = P (t + 1) * dda_phiMat P t s := by
  rw [dda_phiMat]
  have hle : s ≤ t + 1 := by omega
  have hne : s ≠ t + 1 := by omega
  simp [hle, hne]

lemma dda_phiMat_split {n : ℕ} (P : ℕ → Matrix (Fin n) (Fin n) ℝ) {t s0 s : ℕ}
    (h1 : s ≤ s0) (h2 : s0 ≤ t) :
    dda_phiMat P t s = dda_phiMat P t (s0 + 1) * dda_phiMat P s0 s := by
  induction t with
  | zero =>
    have hs0 : s0 = 0 := by omega
    subst hs0; rw [dda_phiMat_eq_one P (by omega : 0 < 1), one_mul]
  | succ k ih =>
    by_cases hk : s0 = k + 1
    · subst hk; rw [dda_phiMat_eq_one P (by omega : k + 1 < k + 2), one_mul]
    · by_cases hk2 : s0 = k
      · subst hk2; rw [dda_phiMat_self, dda_phiMat_succ_left P h1]
      · have hle : s0 ≤ k := by omega
        have hlt : s0 + 1 ≤ k := by omega
        rw [dda_phiMat_succ_left P (by omega : s ≤ k), ih hle,
            dda_phiMat_succ_left P hlt, Matrix.mul_assoc]

lemma dda_ds_one {n : ℕ} : dda_IsDoublyStochastic (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨fun i j => by simp [Matrix.one_apply]; split_ifs <;> norm_num,
   fun i => by simp [Matrix.one_apply],
   fun j => by simp [Matrix.one_apply]⟩

lemma dda_ds_phiMat {n : ℕ} {P : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ r, dda_IsDoublyStochastic (P r)) (t s : ℕ) :
    dda_IsDoublyStochastic (dda_phiMat P t s) := by
  by_cases h : s ≤ t
  · induction t with
    | zero =>
      have hs0 : s = 0 := by omega
      subst hs0; rw [dda_phiMat_self]; exact hP 0
    | succ k ih =>
      by_cases hs : s = k + 1
      · subst hs; rw [dda_phiMat_self]; exact hP (k + 1)
      · rw [dda_phiMat_succ_left P (by omega)]
        exact dda_ds_mul (hP (k + 1)) (ih (by omega))
  · rw [dda_phiMat_eq_one P (by omega)]; exact dda_ds_one

lemma dda_zBar_eq_sum_TV {n d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ r, dda_IsDoublyStochastic (P r))
    {alpha : ℕ → ℝ}
    {x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hrun : dda_IsDDARunTV X psi f P alpha x z g)
    {t : ℕ} (ht : 1 ≤ t) :
    dda_zBar z t = ∑ s ∈ Finset.Ico 1 t, (1 / (n : ℝ)) • ∑ j : Fin n, g s j := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp [dda_zBar, hrun.1]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hstep : dda_zBar z (k + 1) = dda_zBar z k + (1 / (n : ℝ)) • ∑ j : Fin n, g k j := by
        unfold dda_zBar
        have hsum : ∑ i : Fin n, z (k + 1) i = (∑ j : Fin n, z k j) + ∑ j : Fin n, g k j := by
          calc ∑ i : Fin n, z (k + 1) i
              = ∑ i : Fin n, ((∑ j : Fin n, P k i j • z k j) + g k i) :=
                Finset.sum_congr rfl fun i _ => hrun.2.2.1 k hk1 i
            _ = (∑ i : Fin n, ∑ j : Fin n, P k i j • z k j) + ∑ i : Fin n, g k i :=
                Finset.sum_add_distrib
            _ = (∑ j : Fin n, ∑ i : Fin n, P k i j • z k j) + ∑ i : Fin n, g k i := by
                rw [Finset.sum_comm]
            _ = (∑ j : Fin n, (∑ i : Fin n, P k i j) • z k j) + ∑ i : Fin n, g k i := by
                congr 1; exact Finset.sum_congr rfl fun j _ => (Finset.sum_smul).symm
            _ = (∑ j : Fin n, z k j) + ∑ i : Fin n, g k i := by
                congr 1; exact Finset.sum_congr rfl fun j _ => by rw [(hP k).2.2 j, one_smul]
        rw [hsum, smul_add]
      rw [hstep, ih hk1, show Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) by
        ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      abel

lemma dda_z_unroll_TV {n d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {alpha : ℕ → ℝ}
    {x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hrun : dda_IsDDARunTV X psi f P alpha x z g)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    z t i = ∑ s ∈ Finset.Ico 1 t, ∑ l : Fin n, (dda_phiMat P (t - 1) (s + 1)) i l • g s l := by
  induction t generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp [hrun.1 i]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      rw [hrun.2.2.1 k hk1 i, show Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) by
        ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel]
      have hlast : ∑ l : Fin n, (dda_phiMat P k (k + 1)) i l • g k l = g k i := by
        rw [dda_phiMat_eq_one P (by omega : k < k + 1)]; simp [Matrix.one_apply]
      rw [hlast, add_comm]; congr 1
      calc ∑ j : Fin n, P k i j • z k j
          = ∑ j : Fin n, P k i j • ∑ s ∈ Finset.Ico 1 k,
              ∑ l : Fin n, (dda_phiMat P (k - 1) (s + 1)) j l • g s l :=
            Finset.sum_congr rfl fun j _ => by rw [ih hk1 j]
        _ = ∑ s ∈ Finset.Ico 1 k, ∑ j : Fin n, P k i j •
              ∑ l : Fin n, (dda_phiMat P (k - 1) (s + 1)) j l • g s l := by
            simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
        _ = ∑ s ∈ Finset.Ico 1 k, ∑ l : Fin n,
              (∑ j : Fin n, P k i j * (dda_phiMat P (k - 1) (s + 1)) j l) • g s l := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => (Finset.sum_smul).symm
        _ = ∑ s ∈ Finset.Ico 1 k, ∑ l : Fin n, (dda_phiMat P k (s + 1)) i l • g s l := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hsl : s < k := (Finset.mem_Ico.mp hs).2
            have heq : dda_phiMat P k (s + 1) = P k * dda_phiMat P (k - 1) (s + 1) := by
              by_cases hsk : s + 1 = k
              · rw [hsk, dda_phiMat_self, dda_phiMat_eq_one P (by omega : k - 1 < k), mul_one]
              · have h := dda_phiMat_succ_left P (t := k - 1) (s := s + 1) (by omega)
                rwa [Nat.sub_add_cancel hk1] at h
            rw [heq]; exact Finset.sum_congr rfl fun l _ => by simp [Matrix.mul_apply]

lemma dda_master_TV {n d : ℕ} (hn : 1 ≤ n)
    {nrm : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {psi : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : dda_IsProxSetup nrm X psi grad_psi)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hlip : ∀ i, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ L * nrm (a - b))
    (hsg : ∀ i, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ L)
    {P : ℕ → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ r, dda_IsDoublyStochastic (P r))
    {alpha : ℕ → ℝ} (hpos : ∀ t, 0 < alpha t) (hanti : Antitone alpha)
    {x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)}
    (hrun : dda_IsDDARunTV X psi f P alpha x z g)
    {T : ℕ} (hT : 1 ≤ T)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ X) (i : Fin n) :
    dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star ≤
      psi x_star / ((T : ℝ) * alpha T) +
      (L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
      (2 * L / ((n : ℝ) * (T : ℝ))) *
        ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
          alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) +
      (L / (T : ℝ)) *
        ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hdnorm := dda_dualNorm_isNorm hp.1
  let gbar : ℕ → EuclideanSpace ℝ (Fin d) := fun s => (1 / (n : ℝ)) • ∑ j : Fin n, g s j
  have hex : ∀ t : ℕ, ∃ w, dda_IsProj X psi (dda_zBar z t) (alpha (t - 1)) w :=
    fun t => dda_proj_exists hp (dda_zBar z t) (hpos (t - 1))
  let y : ℕ → EuclideanSpace ℝ (Fin d) := fun t => (hex t).choose
  have hy : ∀ t, 1 ≤ t → dda_IsProj X psi (dda_zBar z t) (alpha (t - 1)) (y t) :=
    fun t _ => (hex t).choose_spec
  have hg_norm : ∀ s, 1 ≤ s → ∀ j : Fin n, dda_dualNorm nrm (g s j) ≤ L :=
    fun s hs j => hsg j (x s j) (hrun.2.2.2 s hs j).1 (g s j) (hrun.2.1 s hs j)
  have hgbar_norm : ∀ s, 1 ≤ s → dda_dualNorm nrm (gbar s) ≤ L := fun s hs => by
    calc dda_dualNorm nrm (gbar s)
        = (1 / (n : ℝ)) * dda_dualNorm nrm (∑ j : Fin n, g s j) := by
          simp only [gbar, hdnorm.2.2.1, abs_of_pos (one_div_pos.mpr hn_pos)]
      _ ≤ (1 / (n : ℝ)) * ∑ j : Fin n, dda_dualNorm nrm (g s j) :=
          mul_le_mul_of_nonneg_left (dda_norm_sum_le hdnorm _ _) (one_div_nonneg.mpr hn_pos.le)
      _ ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, L :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hg_norm s hs j)
            (one_div_nonneg.mpr hn_pos.le)
      _ = L := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn_pos.ne']
  have hproj_gbar : ∀ t : ℕ, dda_IsProj X psi (∑ s ∈ Finset.Ico 1 (t + 1), gbar s) (alpha t) (y (t + 1)) := by
    intro t
    have h := hy (t + 1) (Nat.succ_pos t)
    simp only [Nat.add_sub_cancel] at h
    rwa [dda_zBar_eq_sum_TV hP hrun (Nat.succ_pos t)] at h
  have hftrl := aux_prove_claim_2 d nrm X psi grad_psi hp alpha hpos hanti gbar y hproj_gbar T hT x_star hx_star
  have hsum_y : ∑ t ∈ Finset.Icc 1 T, (dda_avgFun f (y t) - dda_avgFun f x_star) ≤
      psi x_star / alpha T + (L ^ 2 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
      (2 * L / (n : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
        alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) := by
    have hstep : ∀ t ∈ Finset.Icc 1 T,
        dda_avgFun f (y t) - dda_avgFun f x_star ≤
          inner ℝ (gbar t) (y t - x_star) +
          (2 * L / (n : ℝ)) * ∑ j : Fin n, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have hterm : ∀ j : Fin n, f j (y t) - f j x_star ≤
          inner ℝ (g t j) (y t - x_star) +
          2 * L * (alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j)) := by
        intro j
        have hsub : f j (x t j) - f j x_star ≤ inner ℝ (g t j) (x t j - x_star) := by
          have hsg := hrun.2.1 t ht1 j x_star
          rw [show x_star - x t j = -(x t j - x_star) by abel, inner_neg_right] at hsg
          linarith
        have hlip1 := (abs_le.mp (hlip j (y t) (hy t ht1).1 (x t j) (hrun.2.2.2 t ht1 j).1)).2
        have hcs := dda_inner_le_dualNorm_mul hp.1 (g t j) (y t - x t j)
        have hdx : nrm (y t - x t j) ≤ alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) :=
          dda_proj_lipschitz_aux hp (hpos (t - 1)) (hy t ht1) (hrun.2.2.2 t ht1 j)
        have hgx : inner ℝ (g t j) (x t j - x_star) =
            inner ℝ (g t j) (y t - x_star) - inner ℝ (g t j) (y t - x t j) := by
          rw [← inner_sub_right]; congr 1; abel
        have hg_le := hg_norm t ht1 j
        have hprod1 : L * nrm (y t - x t j) ≤ L * (alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j)) :=
          mul_le_mul_of_nonneg_left hdx hL
        have hprod2 : -inner ℝ (g t j) (y t - x t j) ≤ L * (alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j)) := by
          have := neg_le_abs (inner ℝ (g t j) (y t - x t j))
          have habs : |inner ℝ (g t j) (y t - x t j)| ≤ dda_dualNorm nrm (g t j) * nrm (y t - x t j) := by
            rw [abs_le]; constructor
            · have hc2 := dda_inner_le_dualNorm_mul hp.1 (g t j) (-(y t - x t j))
              rw [inner_neg_right, dda_norm_neg hp.1] at hc2; linarith
            · exact hcs
          have hm := mul_le_mul hg_le hdx (hp.1.1 _) hL
          linarith
        linarith
      have havg_s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at havg_s
      have hmul := mul_le_mul_of_nonneg_left havg_s (one_div_nonneg.mpr hn_pos.le)
      have hL_eq : (1 / (n : ℝ)) * (∑ j : Fin n, f j (y t) - ∑ j : Fin n, f j x_star) =
          dda_avgFun f (y t) - dda_avgFun f x_star := by unfold dda_avgFun; ring
      have hG_eq : (1 / (n : ℝ)) * ∑ j : Fin n, inner ℝ (g t j) (y t - x_star) =
          inner ℝ (gbar t) (y t - x_star) := by
        simp only [gbar, real_inner_smul_left, sum_inner]
      have hR_eq : (1 / (n : ℝ)) * (2 * L * ∑ j : Fin n, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j)) =
          (2 * L / (n : ℝ)) * ∑ j : Fin n, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) := by ring
      linarith
    have hsum1 := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    have hgrad_sum : (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (gbar t) ^ 2 ≤
        (L ^ 2 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) := by
      have : ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (gbar t) ^ 2 ≤
          L ^ 2 * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht => ?_
        rw [mul_comm (L ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (dda_dualNorm_nonneg hp.1 _) (hgbar_norm t (Finset.mem_Icc.mp ht).1) 2)
          (hpos (t - 1)).le
      linarith
    linarith
  let yhat : EuclideanSpace ℝ (Fin d) := (1 / (T : ℝ)) • ∑ t ∈ Finset.Icc 1 T, y t
  have hconv_j : dda_avgFun f yhat - dda_avgFun f x_star ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (dda_avgFun f (y t) - dda_avgFun f x_star) := by
    have hj := (dda_avgFun_convex hn hconv).map_sum_le
      (t := Finset.Icc 1 T) (w := fun _ => (1 / (T : ℝ))) (p := y)
      (fun _ _ => one_div_nonneg.mpr hT_pos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hT_pos.ne'])
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.smul_sum, ← Finset.mul_sum] at hj
    have hconst : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (dda_avgFun f (y t) - dda_avgFun f x_star) =
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, dda_avgFun f (y t) - dda_avgFun f x_star := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, mul_sub]
      field_simp [hT_pos.ne']
    linarith
  have htrans : dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star ≤
      dda_avgFun f yhat - dda_avgFun f x_star +
      (L / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i) := by
    have hconv_run : dda_runAvg x T i ∈ X := by
      have hcard : (Finset.Icc 1 T).card = T := by simp
      simpa [dda_runAvg, Finset.smul_sum] using hp.2.2.1.sum_mem (t := Finset.Icc 1 T)
        (w := fun _ => (1 / (T : ℝ))) (z := fun t => x t i)
        (fun _ _ => one_div_nonneg.mpr hT_pos.le)
        (by simp [Finset.sum_const, hcard, nsmul_eq_mul, hT_pos.ne'])
        (fun t ht => (hrun.2.2.2 t (Finset.mem_Icc.mp ht).1 i).1)
    have hyhat_mem : yhat ∈ X := by
      have hcard : (Finset.Icc 1 T).card = T := by simp
      simpa [yhat, Finset.smul_sum] using hp.2.2.1.sum_mem (t := Finset.Icc 1 T)
        (w := fun _ => (1 / (T : ℝ))) (z := y)
        (fun _ _ => one_div_nonneg.mpr hT_pos.le)
        (by simp [Finset.sum_const, hcard, nsmul_eq_mul, hT_pos.ne'])
        (fun t ht => (hy t (Finset.mem_Icc.mp ht).1).1)
    have h1 := (abs_le.mp (dda_avgFun_lip_on hn hlip hconv_run hyhat_mem)).2
    have hsub : dda_runAvg x T i - yhat = (1 / (T : ℝ)) • ∑ t ∈ Finset.Icc 1 T, (x t i - y t) := by
      simp only [dda_runAvg, yhat, ← smul_sub, ← Finset.sum_sub_distrib]
    have h2 : nrm (dda_runAvg x T i - yhat) ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i) := by
      rw [hsub, hp.1.2.2.1, abs_of_pos (one_div_pos.mpr hT_pos)]
      refine mul_le_mul_of_nonneg_left (le_trans (dda_norm_sum_le hp.1 _ _) (Finset.sum_le_sum fun t ht => ?_))
        (one_div_nonneg.mpr hT_pos.le)
      have h := dda_proj_lipschitz_aux hp (hpos (t - 1)) (hrun.2.2.2 t (Finset.mem_Icc.mp ht).1 i) (hy t (Finset.mem_Icc.mp ht).1)
      rwa [dda_norm_sub_comm hdnorm (z t i) (dda_zBar z t)] at h
    have h3 := mul_le_mul_of_nonneg_left h2 hL
    linarith [h1, h3, (show L * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i)) =
      (L / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t i) by ring)]
  have hmul_y := mul_le_mul_of_nonneg_left hsum_y (one_div_nonneg.mpr hT_pos.le)
  linarith [htrans, hconv_j, hmul_y, (show (1 / (T : ℝ)) * (psi x_star / alpha T +
      (L ^ 2 / 2 : ℝ) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
      (2 * L / (n : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j)) =
      psi x_star / ((T : ℝ) * alpha T) + (L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
      (2 * L / ((n : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n, alpha (t - 1) * dda_dualNorm nrm (dda_zBar z t - z t j) by ring)]

/-- Claim 13: Theorem 3 (Stochastic communication with i.i.d. symmetric doubly stochastic P(t)). -/
def claim_8 : Prop :=
  ∀ {Omega : Type*} [MeasurableSpace Omega]
    (mu : MeasureTheory.Measure Omega) [MeasureTheory.IsProbabilityMeasure mu]
    (n d : ℕ) (hn : 2 ≤ n)
    (P : ℕ → Omega → Matrix (Fin n) (Fin n) ℝ),
    (∀ t, Measurable (P t)) →
    (∀ t omega, dda_IsDoublyStochastic (P t omega) ∧ (P t omega).IsHermitian) →
    ProbabilityTheory.iIndepFun P mu →
    (∀ t, ProbabilityTheory.IdentDistrib (P t) (P 0) mu mu) →
    let E_sq : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun a b => ∫ omega, ((P 0 omega)ᴴ * P 0 omega) a b ∂mu
    ∀ (hE_herm : E_sq.IsHermitian),
      hE_herm.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ < 1 →
      let lam2 := hE_herm.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩
      ∀ (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
        (X : Set (EuclideanSpace ℝ (Fin d)))
        (psi : EuclideanSpace ℝ (Fin d) → ℝ)
        (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        dda_IsProxSetup nrm X psi grad_psi →
        ∀ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ), 0 ≤ L →
        (∀ i, ConvexOn ℝ Set.univ (f i)) →
        (∀ i, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ L * nrm (a - b)) →
        (∀ i, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ L) →
        ∀ (alpha : ℕ → ℝ), (∀ t, 0 < alpha t) → Antitone alpha →
        ∀ (x z g : Omega → ℕ → Fin n → EuclideanSpace ℝ (Fin d)),
          (∀ omega, dda_IsDDARunTV X psi f (fun t => P t omega) alpha (x omega) (z omega) (g omega)) →
          ∀ (T : ℕ), 1 ≤ T →
          ∀ x_star ∈ X, ∀ i : Fin n,
            (mu { omega |
              dda_avgFun f (dda_runAvg (x omega) T i) - dda_avgFun f x_star ≤
                psi x_star / ((T : ℝ) * alpha T) +
                (L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
                (3 * L ^ 2 / (T : ℝ)) *
                  (6 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / (1 - lam2) +
                    1 / ((T : ℝ) * Real.sqrt (n : ℝ)) + 2) *
                  ∑ t ∈ Finset.Icc 1 T, alpha t }).toReal ≥ 1 - 1 / (T : ℝ)

lemma dda_mat_entry_measurable {n : ℕ} {Omega : Type*} [MeasurableSpace Omega]
    {P : Omega → Matrix (Fin n) (Fin n) ℝ} (hP : Measurable P) (a b : Fin n) :
    Measurable (fun omega => P omega a b) :=
  hP.eval_matrix

lemma dda_integrable_sum {α ι : Type*} [MeasurableSpace α]
    {mu : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) mu) :
    MeasureTheory.Integrable (fun a => ∑ i ∈ s, f i a) mu := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a :=
      funext fun a => Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma dda_integral_sum {α ι : Type*} [MeasurableSpace α]
    {mu : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) mu) :
    ∫ a, (∑ i ∈ s, f i a) ∂mu = ∑ i ∈ s, ∫ a, f i a ∂mu := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a :=
      funext fun a => Finset.sum_insert hi
    rw [h1, MeasureTheory.integral_add (hf i (Finset.mem_insert_self i s))
      (dda_integrable_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

-- === MODULE: M12_Part.lean ===
lemma dda_tv_l2_contract {Omega : Type*} [MeasurableSpace Omega]
    {mu : MeasureTheory.Measure Omega} [MeasureTheory.IsProbabilityMeasure mu]
    {n : ℕ} (hn : 2 ≤ n)
    {P : ℕ → Omega → Matrix (Fin n) (Fin n) ℝ}
    (hPm : ∀ r, Measurable (P r))
    (hPds : ∀ r omega, dda_IsDoublyStochastic (P r omega) ∧ (P r omega).IsHermitian)
    (hInd : ProbabilityTheory.iIndepFun P mu)
    (hIdent : ∀ r, ProbabilityTheory.IdentDistrib (P r) (P 0) mu mu)
    {E_sq : Matrix (Fin n) (Fin n) ℝ}
    (hE_def : E_sq = Matrix.of fun a b => ∫ omega, ((P 0 omega)ᴴ * P 0 omega) a b ∂mu)
    (hE_herm : E_sq.IsHermitian)
    (hE_eig0 : hE_herm.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ = 1)
    (hE_ones : E_sq.mulVec (WithLp.toLp 2 (fun _ => (1 : ℝ))) = WithLp.toLp 2 (fun _ => (1 : ℝ)))
    (v0 : Fin n → ℝ) (hv0_sum : ∑ i : Fin n, v0 i = 0)
    (Q : ℕ → ℕ) (hQ_inj : Function.Injective Q) (len : ℕ) :
    let lam2 := hE_herm.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩
    ∫ omega, ∑ i : Fin n, ((dda_phiMat (fun r => P (Q r) omega) (len - 1) 0).mulVec v0 i) ^ 2 ∂mu ≤
      lam2 ^ len * ∑ i : Fin n, (v0 i) ^ 2 := by
  intro lam2
  have hds_entry_le : ∀ {A : Matrix (Fin n) (Fin n) ℝ}, dda_IsDoublyStochastic A →
      ∀ a b : Fin n, 0 ≤ A a b ∧ A a b ≤ 1 := fun hA a b =>
    ⟨hA.1 a b, by
      rw [← hA.2.1 a]
      exact Finset.single_le_sum (fun j _ => hA.1 a j) (Finset.mem_univ b)⟩
  have hPsq_int : ∀ r a b, MeasureTheory.Integrable (fun omega => ((P r omega)ᴴ * P r omega) a b) mu := by
    intro r a b
    refine MeasureTheory.Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun omega => ?_)
    · have hm : Measurable (fun omega => ((P r omega)ᴴ * P r omega) a b) := by
        change Measurable fun omega => ∑ l : Fin n, P r omega l a * P r omega l b
        exact Finset.measurable_sum Finset.univ fun l _ =>
          (dda_mat_entry_measurable (hPm r) l a).mul (dda_mat_entry_measurable (hPm r) l b)
      exact hm.aestronglyMeasurable
    · have hds_sq := dda_ds_mul (dda_ds_transpose (hPds r omega).1) (hPds r omega).1
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      have hb := hds_entry_le hds_sq a b
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
  have hPsq_eq : ∀ r a b, ∫ omega, ((P r omega)ᴴ * P r omega) a b ∂mu = E_sq a b := by
    intro r a b
    rw [hE_def, Matrix.of_apply]
    let gsq : Matrix (Fin n) (Fin n) ℝ → ℝ := fun A => (Aᴴ * A) a b
    have hgm : Measurable gsq := by
      change Measurable fun A : Matrix (Fin n) (Fin n) ℝ => ∑ l : Fin n, A l a * A l b
      exact Finset.measurable_sum Finset.univ fun l _ =>
        (Matrix.measurable_apply (i := l) (j := a)).mul
          (Matrix.measurable_apply (i := l) (j := b))
    exact ((hIdent r).comp hgm).integral_eq
  -- Helper: bound for any len >= 0 via exact induction
  suffices hgen : ∀ k : ℕ,
      let M_fn : Omega → Matrix (Fin n) (Fin n) ℝ := fun omega =>
        if k = 0 then 1 else dda_phiMat (fun r => P (Q r) omega) (k - 1) 0
      ∫ omega, ∑ i : Fin n, ((M_fn omega).mulVec v0 i) ^ 2 ∂mu ≤
        lam2 ^ k * ∑ i : Fin n, (v0 i) ^ 2 by
    cases len with
    | zero =>
      have h0 := hgen 0
      dsimp at h0
      simp only [Nat.zero_sub, pow_zero, one_mul, Matrix.one_mulVec] at h0 ⊢
      have hds0 := hPds (Q 0)
      have hstep : ∀ omega, ∑ i : Fin n, ((dda_phiMat (fun r => P (Q r) omega) 0 0).mulVec v0 i) ^ 2 ≤
          ∑ i : Fin n, (v0 i) ^ 2 := fun omega => by
        rw [dda_phiMat_self]; exact dda_ds_l2_le (hds0 omega).1 v0
      have h1_int : MeasureTheory.Integrable
          (fun omega => ∑ i : Fin n, ((dda_phiMat (fun r => P (Q r) omega) 0 0).mulVec v0 i) ^ 2) mu := by
        refine MeasureTheory.Integrable.of_bound ?_ (∑ i : Fin n, (v0 i) ^ 2)
          (Filter.Eventually.of_forall fun omega => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            exact hstep omega)
        have hm : Measurable (fun omega => ∑ i : Fin n, ((P (Q 0) omega).mulVec v0 i) ^ 2) :=
          Finset.measurable_sum Finset.univ fun i _ =>
            (Finset.measurable_sum Finset.univ fun j _ =>
              (dda_mat_entry_measurable (hPm (Q 0)) i j).mul measurable_const).pow_const 2
        simpa only [dda_phiMat_self] using hm.aestronglyMeasurable
      exact (MeasureTheory.integral_mono h1_int (MeasureTheory.integrable_const _) hstep).trans
        (by simp)
    | succ k =>
      have hk := hgen (k + 1)
      simpa using hk
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    let S : Finset ℕ := (Finset.range k).image Q
    let Tset : Finset ℕ := {Q k}
    have hdisj : Disjoint Tset S := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Tset, Finset.mem_singleton] at hx1
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx2
      have := hQ_inj hx1.symm
      exact (Nat.ne_of_lt (Finset.mem_range.mp hr)) this.symm
    have hvk_meas_fac : ∃ H : (S → Matrix (Fin n) (Fin n) ℝ) → (Fin n → ℝ),
        Measurable H ∧
        ∀ omega, H (fun r => P r.1 omega) =
          (if k = 0 then (1 : Matrix (Fin n) (Fin n) ℝ)
           else dda_phiMat (fun r => P (Q r) omega) (k - 1) 0).mulVec v0 := by
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨fun _ => v0, measurable_const, fun _ => by simp⟩
      · have hsub : ∀ r : ℕ, 0 ≤ r → r ≤ k - 1 → Q r ∈ S := fun r _ hr2 =>
          Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩
        -- Build matrix product directly from tuple over S
        have hmat : ∃ G : (S → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin n) (Fin n) ℝ,
            Measurable G ∧
            ∀ omega, G (fun r => P r.1 omega) = dda_phiMat (fun r => P (Q r) omega) (k - 1) 0 := by
          have hbuild : ∀ m : ℕ, m ≤ k - 1 →
              ∃ G : (S → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin n) (Fin n) ℝ,
                Measurable G ∧
                ∀ omega, G (fun r => P r.1 omega) = dda_phiMat (fun r => P (Q r) omega) m 0 := by
            intro m hm
            induction m with
            | zero =>
              refine ⟨fun f => f ⟨Q 0, hsub 0 le_rfl (by omega)⟩, measurable_pi_apply _, fun omega => ?_⟩
              exact (dda_phiMat_self (fun r => P (Q r) omega) 0).symm
            | succ m ihm =>
              obtain ⟨G0, hG0m, hG0eq⟩ := ihm (by omega)
              let cur : (S → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin n) (Fin n) ℝ :=
                fun f => f ⟨Q (m + 1), hsub (m + 1) (by omega) (by omega)⟩
              have hcm : Measurable cur := measurable_pi_apply _
              refine ⟨fun f => cur f * G0 f, ?_, fun omega => ?_⟩
              · refine Measurable.of_eval_matrix _ fun i j => ?_
                change Measurable fun f => ∑ l : Fin n, cur f i l * G0 f l j
                exact Finset.measurable_sum Finset.univ fun l _ =>
                  (dda_mat_entry_measurable hcm i l).mul (dda_mat_entry_measurable hG0m l j)
              · dsimp [cur]; rw [hG0eq omega, dda_phiMat_succ_left _ (Nat.zero_le m)]
          exact hbuild (k - 1) le_rfl
        obtain ⟨G, hGm, hGeq⟩ := hmat
        refine ⟨fun f => (G f).mulVec v0, ?_, fun omega => ?_⟩
        · refine Measurable.of_eval fun i => ?_
          exact Finset.measurable_sum Finset.univ fun j _ =>
            (dda_mat_entry_measurable hGm i j).mul measurable_const
        · simp [hk0, hGeq omega]
    obtain ⟨H, hHm, hHeq⟩ := hvk_meas_fac
    let vk : Omega → Fin n → ℝ := fun omega => H (fun r => P r.1 omega)
    have hvk_def : ∀ omega, vk omega =
        (if k = 0 then (1 : Matrix (Fin n) (Fin n) ℝ)
         else dda_phiMat (fun r => P (Q r) omega) (k - 1) 0).mulVec v0 := hHeq
    have hvk_sum : ∀ omega, ∑ i : Fin n, vk omega i = 0 := by
      intro omega; rw [hvk_def omega]
      have hds_M : dda_IsDoublyStochastic
          (if k = 0 then (1 : Matrix (Fin n) (Fin n) ℝ)
           else dda_phiMat (fun r => P (Q r) omega) (k - 1) 0) := by
        split_ifs
        · exact dda_ds_one
        · exact dda_ds_phiMat (fun r => (hPds (Q r) omega).1) _ _
      calc ∑ i : Fin n, (∑ j : Fin n, _ * v0 j)
          = ∑ j : Fin n, (∑ i : Fin n, _) * v0 j := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ j : Fin n, v0 j := Finset.sum_congr rfl fun j _ => by rw [hds_M.2.2 j, one_mul]
        _ = 0 := hv0_sum
    have hvk_norm_le : ∀ omega, ∑ i : Fin n, (vk omega i) ^ 2 ≤ ∑ i : Fin n, (v0 i) ^ 2 := by
      intro omega; rw [hvk_def omega]
      have hds_M : dda_IsDoublyStochastic
          (if k = 0 then (1 : Matrix (Fin n) (Fin n) ℝ)
           else dda_phiMat (fun r => P (Q r) omega) (k - 1) 0) := by
        split_ifs
        · exact dda_ds_one
        · exact dda_ds_phiMat (fun r => (hPds (Q r) omega).1) _ _
      exact dda_ds_l2_le hds_M v0
    have hvk_meas : ∀ a : Fin n, Measurable (fun omega => vk omega a) := fun a =>
      (measurable_pi_apply a).comp (hHm.comp (Measurable.of_eval fun r : S => hPm r.1))
    have hvk_prod_int : ∀ a b : Fin n, MeasureTheory.Integrable (fun omega => vk omega a * vk omega b) mu := by
      intro a b
      refine MeasureTheory.Integrable.of_bound
        ((hvk_meas a).mul (hvk_meas b)).aestronglyMeasurable (∑ i : Fin n, (v0 i) ^ 2)
        (Filter.Eventually.of_forall fun omega => ?_)
      have ha : (vk omega a) ^ 2 ≤ ∑ i : Fin n, (vk omega i) ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ a)
      have hb : (vk omega b) ^ 2 ≤ ∑ i : Fin n, (vk omega i) ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ b)
      have ham : |vk omega a * vk omega b| ≤ ((vk omega a) ^ 2 + (vk omega b) ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (vk omega a + vk omega b), sq_nonneg (vk omega a - vk omega b)]
      rw [Real.norm_eq_abs]; linarith [hvk_norm_le omega]
    have hind_base : ProbabilityTheory.IndepFun
        (fun omega (r : Tset) => P r.1 omega) (fun omega (r : S) => P r.1 omega) mu :=
      hInd.indepFun_finset Tset S hdisj hPm
    have hmul_eq : ∀ a b : Fin n,
        ∫ omega, ((P (Q k) omega)ᴴ * P (Q k) omega) a b * (vk omega a * vk omega b) ∂mu =
          E_sq a b * ∫ omega, vk omega a * vk omega b ∂mu := by
      intro a b
      let fA : (Tset → Matrix (Fin n) (Fin n) ℝ) → ℝ :=
        fun g => ((g ⟨Q k, Finset.mem_singleton_self _⟩)ᴴ * g ⟨Q k, Finset.mem_singleton_self _⟩) a b
      let fB : (S → Matrix (Fin n) (Fin n) ℝ) → ℝ := fun g => H g a * H g b
      have hfAm : Measurable fA := by
        have h1 : fA = fun (g : Tset → Matrix (Fin n) (Fin n) ℝ) =>
            ∑ l : Fin n, (g ⟨Q k, Finset.mem_singleton_self _⟩) l a *
              (g ⟨Q k, Finset.mem_singleton_self _⟩) l b := rfl
        rw [h1]
        exact Finset.measurable_sum Finset.univ fun l _ =>
          (dda_mat_entry_measurable (measurable_pi_apply _) l a).mul
            (dda_mat_entry_measurable (measurable_pi_apply _) l b)
      have hfBm : Measurable fB :=
        ((measurable_pi_apply a).comp hHm).mul ((measurable_pi_apply b).comp hHm)
      have hind_ab : ProbabilityTheory.IndepFun
          (fun omega => ((P (Q k) omega)ᴴ * P (Q k) omega) a b)
          (fun omega => vk omega a * vk omega b) mu :=
        hind_base.comp hfAm hfBm
      have h1 := hind_ab.integral_mul_eq_mul_integral
        (by
          have hm : Measurable (fun omega => ((P (Q k) omega)ᴴ * P (Q k) omega) a b) := by
            change Measurable fun omega => ∑ l : Fin n, P (Q k) omega l a * P (Q k) omega l b
            exact Finset.measurable_sum Finset.univ fun l _ =>
              (dda_mat_entry_measurable (hPm (Q k)) l a).mul (dda_mat_entry_measurable (hPm (Q k)) l b)
          exact hm.aestronglyMeasurable)
        ((hvk_meas a).mul (hvk_meas b)).aestronglyMeasurable
      simpa only [Pi.mul_apply, hPsq_eq (Q k) a b] using h1
    have hstep_eq : ∀ omega,
        ∑ i : Fin n, ((dda_phiMat (fun r => P (Q r) omega) k 0).mulVec v0 i) ^ 2 =
          ∑ a : Fin n, ∑ b : Fin n, ((P (Q k) omega)ᴴ * P (Q k) omega) a b * (vk omega a * vk omega b) := by
      intro omega
      have hmv : (dda_phiMat (fun r => P (Q r) omega) k 0).mulVec v0 = (P (Q k) omega).mulVec (vk omega) := by
        rw [hvk_def omega]
        by_cases hk0 : k = 0
        · subst hk0; simp [dda_phiMat_self]
        · have hsucc := dda_phiMat_succ_left (fun r => P (Q r) omega) (t := k - 1) (s := 0) (Nat.zero_le _)
          rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)] at hsucc
          simp [hk0, hsucc, Matrix.mulVec_mulVec]
      rw [hmv, ← dda_ds_quad_ptp (P (Q k) omega) (vk omega)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hprod_int : ∀ a b : Fin n,
        MeasureTheory.Integrable (fun omega => ((P (Q k) omega)ᴴ * P (Q k) omega) a b * (vk omega a * vk omega b)) mu := by
      intro a b
      have hm1 : Measurable (fun omega => ((P (Q k) omega)ᴴ * P (Q k) omega) a b) := by
        change Measurable fun omega => ∑ l : Fin n, P (Q k) omega l a * P (Q k) omega l b
        exact Finset.measurable_sum Finset.univ fun l _ =>
          (dda_mat_entry_measurable (hPm (Q k)) l a).mul (dda_mat_entry_measurable (hPm (Q k)) l b)
      refine (hvk_prod_int a b).norm.mono' (hm1.mul ((hvk_meas a).mul (hvk_meas b))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun omega => ?_)
      have hds_sq := dda_ds_mul (dda_ds_transpose (hPds (Q k) omega).1) (hPds (Q k) omega).1
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      have hb := hds_entry_le hds_sq a b
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hb.2
    have hnorm_vk_int : MeasureTheory.Integrable (fun omega => ∑ i : Fin n, (vk omega i) ^ 2) mu :=
      dda_integrable_sum Finset.univ fun i _ =>
        by simpa [sq] using hvk_prod_int i i
    have hEquad_int : MeasureTheory.Integrable
        (fun omega => ∑ a : Fin n, vk omega a * (E_sq.mulVec (vk omega)) a) mu := by
      have heq : (fun omega => ∑ a : Fin n, vk omega a * (E_sq.mulVec (vk omega)) a) =
          fun omega => ∑ a : Fin n, ∑ b : Fin n, E_sq a b * (vk omega a * vk omega b) :=
        funext fun omega => Finset.sum_congr rfl fun a _ => by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      rw [heq]
      exact dda_integrable_sum Finset.univ fun a _ =>
        dda_integrable_sum Finset.univ fun b _ =>
          (hvk_prod_int a b).const_mul (E_sq a b)
    have hpt : ∀ omega, ∑ a : Fin n, vk omega a * (E_sq.mulVec (vk omega)) a ≤
        lam2 * ∑ i : Fin n, (vk omega i) ^ 2 := by
      intro omega
      let oneV : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
      let vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (vk omega)
      have hone_ne : oneV ≠ 0 := by
        intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, by omega⟩; norm_num [oneV] at this
      have hone_eig : E_sq.mulVec oneV =
          (hE_herm.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩) • oneV := by
        rw [hE_eig0, one_smul]; exact hE_ones
      have horth : inner ℝ oneV vE = 0 := by
        simp [oneV, vE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hvk_sum omega]
      exact dda_herm_quad_le_second hn hE_herm hone_ne hone_eig horth
    have hlam2_nn : 0 ≤ lam2 := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      let k1 := e ⟨1, by rw [Fintype.card_fin]; omega⟩
      let b1 := hE_herm.eigenvectorBasis k1
      have hq : ∑ a : Fin n, b1 a * (E_sq.mulVec b1) a = lam2 := by
        rw [dda_basis_quad_eq hE_herm k1, dda_eig_at hE_herm]
      rw [← hq]
      have heq : ∑ a : Fin n, b1 a * (E_sq.mulVec b1) a =
          ∫ omega, ∑ i : Fin n, ((P 0 omega).mulVec b1 i) ^ 2 ∂mu := by
        have hl : ∑ a : Fin n, b1 a * (E_sq.mulVec b1) a =
            ∑ a : Fin n, ∑ b : Fin n, E_sq a b * (b1 a * b1 b) :=
          Finset.sum_congr rfl fun a _ => by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
        rw [hl]
        have hr : (fun omega => ∑ i : Fin n, ((P 0 omega).mulVec b1 i) ^ 2) =
            fun omega => ∑ a : Fin n, ∑ b : Fin n, ((P 0 omega)ᴴ * P 0 omega) a b * (b1 a * b1 b) :=
          funext fun omega => by
            rw [← dda_ds_quad_ptp (P 0 omega) b1]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
        rw [hr, dda_integral_sum _ fun a _ =>
          dda_integrable_sum _ fun b _ => (hPsq_int 0 a b).mul_const _]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [dda_integral_sum _ fun b _ => (hPsq_int 0 a b).mul_const _]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [MeasureTheory.integral_mul_const, hPsq_eq 0 a b]
      rw [heq]; exact MeasureTheory.integral_nonneg fun omega => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsimp_lhs : ∫ omega, ∑ i : Fin n,
        ((if k + 1 = 0 then (1 : Matrix (Fin n) (Fin n) ℝ)
          else dda_phiMat (fun r => P (Q r) omega) (k + 1 - 1) 0).mulVec v0 i) ^ 2 ∂mu =
        ∫ omega, ∑ a : Fin n, vk omega a * (E_sq.mulVec (vk omega)) a ∂mu := by
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hstep_eq]
      rw [dda_integral_sum _ fun a _ =>
        dda_integrable_sum _ fun b _ => hprod_int a b]
      calc ∑ a : Fin n, ∫ omega, ∑ b : Fin n,
              ((P (Q k) omega)ᴴ * P (Q k) omega) a b * (vk omega a * vk omega b) ∂mu
          = ∑ a : Fin n, ∑ b : Fin n, E_sq a b * ∫ omega, vk omega a * vk omega b ∂mu :=
            Finset.sum_congr rfl fun a _ => by
              rw [dda_integral_sum _ fun b _ => hprod_int a b]
              exact Finset.sum_congr rfl fun b _ => hmul_eq a b
        _ = ∑ a : Fin n, ∑ b : Fin n, ∫ omega, E_sq a b * (vk omega a * vk omega b) ∂mu :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              (MeasureTheory.integral_const_mul _ _).symm
        _ = ∫ omega, ∑ a : Fin n, ∑ b : Fin n, E_sq a b * (vk omega a * vk omega b) ∂mu := by
            calc ∑ a : Fin n, ∑ b : Fin n, ∫ omega, E_sq a b * (vk omega a * vk omega b) ∂mu
                = ∑ a : Fin n, ∫ omega, ∑ b : Fin n, E_sq a b * (vk omega a * vk omega b) ∂mu :=
                  Finset.sum_congr rfl fun a _ =>
                    (dda_integral_sum _ fun b _ => (hvk_prod_int a b).const_mul _).symm
              _ = ∫ omega, ∑ a : Fin n, ∑ b : Fin n, E_sq a b * (vk omega a * vk omega b) ∂mu :=
                  (dda_integral_sum (Finset.univ : Finset (Fin n))
                    (f := fun a omega => ∑ b : Fin n, E_sq a b * (vk omega a * vk omega b))
                    (fun a _ => dda_integrable_sum _ fun b _ => (hvk_prod_int a b).const_mul _)).symm
        _ = _ := congr_arg (fun f => ∫ omega, f omega ∂mu) <| funext fun omega =>
              Finset.sum_congr rfl fun a _ => by
                simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun b _ => by ring
    calc ∫ omega, ∑ i : Fin n,
            ((if k + 1 = 0 then (1 : Matrix (Fin n) (Fin n) ℝ)
              else dda_phiMat (fun r => P (Q r) omega) (k + 1 - 1) 0).mulVec v0 i) ^ 2 ∂mu
        = ∫ omega, ∑ a : Fin n, vk omega a * (E_sq.mulVec (vk omega)) a ∂mu := hsimp_lhs
      _ ≤ ∫ omega, lam2 * ∑ i : Fin n, (vk omega i) ^ 2 ∂mu :=
          MeasureTheory.integral_mono hEquad_int (hnorm_vk_int.const_mul lam2) hpt
      _ = lam2 * ∫ omega, ∑ i : Fin n, (vk omega i) ^ 2 ∂mu := MeasureTheory.integral_const_mul _ _
      _ ≤ lam2 * (lam2 ^ k * ∑ i : Fin n, (v0 i) ^ 2) := by
          have hvk_eq : (fun omega => ∑ i : Fin n, (vk omega i) ^ 2) =
              fun omega => ∑ i : Fin n,
                ((if k = 0 then (1 : Matrix (Fin n) (Fin n) ℝ)
                  else dda_phiMat (fun r => P (Q r) omega) (k - 1) 0).mulVec v0 i) ^ 2 :=
            funext fun omega => by simp only [hvk_def omega]
          rw [hvk_eq]; exact mul_le_mul_of_nonneg_left ih hlam2_nn
      _ = lam2 ^ (k + 1) * ∑ i : Fin n, (v0 i) ^ 2 := by rw [pow_succ']; ring

-- === MODULE: M13_Part.lean ===
theorem prove_claim_8 : claim_8 := by
  intro Omega _ mu _ n d hn P hPm hPds hInd hIdent E_sq hE_herm hlam2_lt lam2
    nrm X psi grad_psi hp f L hL hconv hlip hsg alpha hpos hanti x z g hrun T hT x_star hx_star i
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  by_cases hT1 : T = 1
  · subst hT1; simp
  have hT2 : 2 ≤ T := by omega
  have hgap_pos : 0 < 1 - lam2 := by linarith
  -- Verify E_sq is doubly stochastic, PSD, E_sq * 1 = 1, eig0 = 1, lam2 >= 0
  have hds_entry_le : ∀ {A : Matrix (Fin n) (Fin n) ℝ}, dda_IsDoublyStochastic A →
      ∀ a b : Fin n, 0 ≤ A a b ∧ A a b ≤ 1 := fun hA a b =>
    ⟨hA.1 a b, by
      rw [← hA.2.1 a]
      exact Finset.single_le_sum (fun j _ => hA.1 a j) (Finset.mem_univ b)⟩
  have hPsq_int : ∀ a b, MeasureTheory.Integrable (fun omega => ((P 0 omega)ᴴ * P 0 omega) a b) mu := by
    intro a b
    refine MeasureTheory.Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun omega => ?_)
    · have hm : Measurable (fun omega => ((P 0 omega)ᴴ * P 0 omega) a b) := by
        change Measurable fun omega => ∑ l : Fin n, P 0 omega l a * P 0 omega l b
        exact Finset.measurable_sum Finset.univ fun l _ =>
          (dda_mat_entry_measurable (hPm 0) l a).mul (dda_mat_entry_measurable (hPm 0) l b)
      exact hm.aestronglyMeasurable
    · have hds_sq := dda_ds_mul (dda_ds_transpose (hPds 0 omega).1) (hPds 0 omega).1
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      have hb := hds_entry_le hds_sq a b
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
  have hE_ds : dda_IsDoublyStochastic E_sq := by
    refine ⟨fun a b => ?_, fun a => ?_, fun b => ?_⟩
    · exact MeasureTheory.integral_nonneg fun omega =>
        (dda_ds_mul (dda_ds_transpose (hPds 0 omega).1) (hPds 0 omega).1).1 a b
    · simp only [E_sq, Matrix.of_apply]
      rw [← dda_integral_sum _ fun b _ => hPsq_int a b]
      have h1 : ∀ omega, ∑ b : Fin n, ((P 0 omega)ᴴ * P 0 omega) a b = 1 := fun omega =>
        (dda_ds_mul (dda_ds_transpose (hPds 0 omega).1) (hPds 0 omega).1).2.1 a
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h1)]
      simp [MeasureTheory.integral_const, MeasureTheory.measureReal_def]
    · simp only [E_sq, Matrix.of_apply]
      rw [← dda_integral_sum _ fun a _ => hPsq_int a b]
      have h1 : ∀ omega, ∑ a : Fin n, ((P 0 omega)ᴴ * P 0 omega) a b = 1 := fun omega =>
        (dda_ds_mul (dda_ds_transpose (hPds 0 omega).1) (hPds 0 omega).1).2.2 b
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h1)]
      simp [MeasureTheory.integral_const, MeasureTheory.measureReal_def]
  have hE_ones : E_sq.mulVec (WithLp.toLp 2 (fun _ => (1 : ℝ))) = WithLp.toLp 2 (fun _ => (1 : ℝ)) :=
    dda_ds_mul_ones hE_ds
  have hE_eig0 : hE_herm.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ = 1 := by
    apply le_antisymm
    · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      let k0 := e ⟨0, by rw [Fintype.card_fin]; omega⟩
      let b0 := hE_herm.eigenvectorBasis k0
      have hq : ∑ a : Fin n, b0 a * (E_sq.mulVec b0) a =
          hE_herm.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
        rw [dda_basis_quad_eq hE_herm k0, dda_eig_at hE_herm]
      have hbn : ∑ a : Fin n, (b0 a) ^ 2 = 1 := dda_basis_sum_sq hE_herm k0
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => b0 a) (fun a => E_sq.mulVec b0 a)
      have hl2 := dda_ds_l2_le hE_ds b0
      rw [hbn, one_mul] at hcs
      have hsq : hE_herm.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ ^ 2 ≤ 1 := by
        rw [← hq]; nlinarith
      nlinarith
    · let oneV : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
      have hq := dda_herm_quad_le_max (by omega) hE_herm oneV
      rw [hE_ones] at hq
      have hp_pos : 0 < ∑ _a : Fin n, (1 : ℝ) ^ 2 := by simp; omega
      have heq : ∑ a : Fin n, oneV a * oneV a = ∑ a : Fin n, (oneV a) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [heq] at hq; nlinarith
  have hlam2_nn : 0 ≤ lam2 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let k1 := e ⟨1, by rw [Fintype.card_fin]; omega⟩
    let b1 := hE_herm.eigenvectorBasis k1
    have hq : ∑ a : Fin n, b1 a * (E_sq.mulVec b1) a = lam2 := by
      rw [dda_basis_quad_eq hE_herm k1, dda_eig_at hE_herm]
    rw [← hq]
    have heq : ∑ a : Fin n, b1 a * (E_sq.mulVec b1) a =
        ∫ omega, ∑ l : Fin n, ((P 0 omega).mulVec b1 l) ^ 2 ∂mu := by
      have hl : ∑ a : Fin n, b1 a * (E_sq.mulVec b1) a =
          ∑ a : Fin n, ∑ b : Fin n, E_sq a b * (b1 a * b1 b) :=
        Finset.sum_congr rfl fun a _ => by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      rw [hl]
      have hr : (fun omega => ∑ l : Fin n, ((P 0 omega).mulVec b1 l) ^ 2) =
          fun omega => ∑ a : Fin n, ∑ b : Fin n, ((P 0 omega)ᴴ * P 0 omega) a b * (b1 a * b1 b) :=
        funext fun omega => by
          rw [← dda_ds_quad_ptp (P 0 omega) b1]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      rw [hr, dda_integral_sum _ fun a _ =>
        dda_integrable_sum _ fun b _ => (hPsq_int a b).mul_const _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dda_integral_sum _ fun b _ => (hPsq_int a b).mul_const _]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [MeasureTheory.integral_mul_const]; rfl
    rw [heq]; exact MeasureTheory.integral_nonneg fun omega => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Choose cutoff m = 0 (if lam2 = 0) or floor(3 * log(T^2 n) / log(lam2^{-1}))
  have hTn2_ge : 1 ≤ (T : ℝ) ^ 2 * (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hlog_nn : 0 ≤ Real.log ((T : ℝ) ^ 2 * (n : ℝ)) := Real.log_nonneg hTn2_ge
  let m : ℕ := if lam2 = 0 then 0 else Nat.floor (3 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / Real.log lam2⁻¹)
  have hm_le : (m : ℝ) ≤ 3 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / (1 - lam2) := by
    by_cases h0 : lam2 = 0
    · simp only [m, h0, ↓reduceIte, Nat.cast_zero, sub_zero, div_one]; linarith
    · simp only [m, h0, ↓reduceIte]
      have hpos : 0 < lam2 := lt_of_le_of_ne hlam2_nn (Ne.symm h0)
      have hinv : 1 - lam2 ≤ Real.log lam2⁻¹ := by
        have := Real.log_le_sub_one_of_pos hpos; rw [Real.log_inv]; linarith
      calc (Nat.floor (3 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / Real.log lam2⁻¹) : ℝ)
          ≤ 3 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / Real.log lam2⁻¹ :=
            Nat.floor_le (div_nonneg (by linarith) (lt_of_lt_of_le hgap_pos hinv).le)
        _ ≤ 3 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / (1 - lam2) :=
            div_le_div_of_nonneg_left (by linarith) hgap_pos hinv
  have hlam_pow_le : lam2 ^ (m + 1) ≤ 1 / ((T : ℝ) ^ 2 * (n : ℝ)) ^ 3 := by
    by_cases h0 : lam2 = 0
    · rw [h0, zero_pow (Nat.succ_ne_zero m)]; positivity
    · have hpos : 0 < lam2 := lt_of_le_of_ne hlam2_nn (Ne.symm h0)
      have hinv : 1 - lam2 ≤ Real.log lam2⁻¹ := by
        have := Real.log_le_sub_one_of_pos hpos; rw [Real.log_inv]; linarith
      have hinv_pos : 0 < Real.log lam2⁻¹ := lt_of_lt_of_le hgap_pos hinv
      have hgt : 3 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / Real.log lam2⁻¹ < ((m + 1 : ℕ) : ℝ) := by
        simp only [m, h0, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      have hmul : 3 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) < ((m + 1 : ℕ) : ℝ) * Real.log lam2⁻¹ := by
        rwa [div_lt_iff₀ hinv_pos] at hgt
      have hl : Real.log (lam2 ^ (m + 1)) ≤ Real.log (1 / ((T : ℝ) ^ 2 * (n : ℝ)) ^ 3) := by
        rw [Real.log_pow, one_div, Real.log_inv, Real.log_pow]
        rw [Real.log_inv] at hmul; push_cast at hmul ⊢; dsimp [lam2] at hmul ⊢; linarith
      exact (Real.log_le_log_iff (pow_pos hpos _) (one_div_pos.mpr (by positivity))).mp hl
  -- Bad event for each (t, j) with t in Icc 1 T, j : Fin n
  let eps : ℝ := 1 / ((T : ℝ) ^ 2 * (n : ℝ))
  have heps_pos : 0 < eps := by positivity
  let v_e : Fin n → Fin n → ℝ := fun j l => (if l = j then (1 : ℝ) else 0) - 1 / (n : ℝ)
  have hve_sum : ∀ j : Fin n, ∑ l : Fin n, v_e j l = 0 := fun j => by
    simp only [v_e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  have hve_norm : ∀ j : Fin n, ∑ l : Fin n, (v_e j l) ^ 2 ≤ 1 := fun j => by
    have h1 : ∑ l : Fin n, (v_e j l) ^ 2 =
        ∑ l : Fin n, (if l = j then (1 : ℝ) else 0) ^ 2 -
        2 / (n : ℝ) * ∑ l : Fin n, (if l = j then (1 : ℝ) else 0) +
        ∑ _l : Fin n, (1 / (n : ℝ)) ^ 2 := by
      simp only [v_e, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    have ha : ∑ l : Fin n, (if l = j then (1 : ℝ) else 0) ^ 2 = 1 := by simp
    have hb : ∑ l : Fin n, (if l = j then (1 : ℝ) else 0) = 1 := by simp
    have hc : ∑ _l : Fin n, (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn_pos.ne']
    rw [h1, ha, hb, hc]
    have h2 : 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  let bad : ℕ × Fin n → Set Omega := fun p =>
    if m + 2 ≤ p.1 then
      { omega | eps ^ 2 ≤ ∑ l : Fin n,
          (((dda_phiMat (fun r => P r omega) (p.1 - 1) (p.1 - 1 - m))ᵀ).mulVec (v_e p.2) l) ^ 2 }
    else ∅
  have hbad_le : ∀ p ∈ Finset.Icc 1 T ×ˢ (Finset.univ : Finset (Fin n)),
      mu.real (bad p) ≤ 1 / ((T : ℝ) ^ 2 * (n : ℝ)) := by
    intro p _
    dsimp [bad]
    split_ifs with hm2
    · let Q : ℕ → ℕ := fun r => if r ≤ m then p.1 - 1 - r else p.1 + r
      have hQ_inj : Function.Injective Q := by
        intro r1 r2 h; dsimp [Q] at h
        split_ifs at h with h1 h2 h2 <;> omega
      have hphi_eq : ∀ omega,
          (dda_phiMat (fun r => P r omega) (p.1 - 1) (p.1 - 1 - m))ᵀ =
          dda_phiMat (fun r => P (Q r) omega) m 0 := by
        intro omega
        have hrev : ∀ k : ℕ, k ≤ m →
            (dda_phiMat (fun r => P r omega) (p.1 - 1) (p.1 - 1 - k))ᵀ =
            dda_phiMat (fun r => P (Q r) omega) k 0 := by
          intro k hk
          induction k with
          | zero =>
            simp only [Nat.sub_zero, dda_phiMat_self, Q, Nat.zero_le, ↓reduceIte]
            have hsym := (hPds (p.1 - 1) omega).2
            rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hsym
            exact hsym
          | succ k ihk =>
            have hsplit := dda_phiMat_split (fun r => P r omega)
              (t := p.1 - 1) (s0 := p.1 - 1 - (k + 1)) (s := p.1 - 1 - (k + 1)) le_rfl (by omega)
            rw [dda_phiMat_self, show p.1 - 1 - (k + 1) + 1 = p.1 - 1 - k by omega] at hsplit
            rw [hsplit, Matrix.transpose_mul, ihk (by omega), dda_phiMat_succ_left _ (Nat.zero_le k)]
            congr 1
            have hsym := (hPds (p.1 - 1 - (k + 1)) omega).2
            rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hsym
            rw [hsym]; simp [Q, hk]
        exact hrev m le_rfl
      have hcon := dda_tv_l2_contract hn hPm hPds hInd hIdent rfl hE_herm hE_eig0 hE_ones
        (v_e p.2) (hve_sum p.2) Q hQ_inj (m + 1)
      simp only [Nat.add_sub_cancel] at hcon
      have hint_f : MeasureTheory.Integrable (fun omega => ∑ l : Fin n,
          (((dda_phiMat (fun r => P (Q r) omega) m 0).mulVec (v_e p.2) l) ^ 2)) mu := by
        refine MeasureTheory.Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun omega => ?_)
        · have hmat : ∃ G : ((Fin (m + 1)) → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin n) (Fin n) ℝ,
              Measurable G ∧
              ∀ omega, G (fun r => P (Q r.1) omega) = dda_phiMat (fun r => P (Q r) omega) m 0 := by
            have hb : ∀ k : ℕ, (hk : k ≤ m) →
                ∃ G : (Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin n) (Fin n) ℝ,
                  Measurable G ∧
                  ∀ omega, G (fun r => P (Q r.1) omega) = dda_phiMat (fun r => P (Q r) omega) k 0 := by
              intro k hk
              induction k with
              | zero =>
                exact ⟨fun f => f ⟨0, Nat.succ_pos m⟩, measurable_pi_apply _,
                  fun omega => (dda_phiMat_self (fun r => P (Q r) omega) 0).symm⟩
              | succ k ihk =>
                obtain ⟨G0, hG0m, hG0eq⟩ := ihk (by omega)
                let cur : (Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin n) (Fin n) ℝ :=
                  fun f => f ⟨k + 1, by omega⟩
                have hcm : Measurable cur := measurable_pi_apply _
                refine ⟨fun f => cur f * G0 f, ?_, fun omega => ?_⟩
                · refine Measurable.of_eval_matrix _ fun a b => ?_
                  change Measurable fun f => ∑ l : Fin n, cur f a l * G0 f l b
                  exact Finset.measurable_sum Finset.univ fun l _ =>
                    (dda_mat_entry_measurable hcm a l).mul (dda_mat_entry_measurable hG0m l b)
                · dsimp [cur]; rw [hG0eq omega, dda_phiMat_succ_left _ (Nat.zero_le k)]
            exact hb m le_rfl
          obtain ⟨G, hGm, hGeq⟩ := hmat
          have hGm' : Measurable (fun omega => dda_phiMat (fun r => P (Q r) omega) m 0) := by
            convert hGm.comp (Measurable.of_eval fun r : Fin (m + 1) => hPm (Q r.1)) using 1
            exact funext fun omega => (hGeq omega).symm
          exact (Finset.measurable_sum Finset.univ fun l _ =>
            (Finset.measurable_sum Finset.univ fun a _ =>
              (dda_mat_entry_measurable hGm' l a).mul measurable_const).pow_const 2).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact (dda_ds_l2_le (dda_ds_phiMat (fun r => (hPds (Q r) omega).1) m 0) (v_e p.2)).trans (hve_norm p.2)
      have hmkv := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun omega => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        hint_f (eps ^ 2)
      have hset_eq : { omega | eps ^ 2 ≤ ∑ l : Fin n,
          (((dda_phiMat (fun r => P r omega) (p.1 - 1) (p.1 - 1 - m))ᵀ).mulVec (v_e p.2) l) ^ 2 } =
          { omega | eps ^ 2 ≤ ∑ l : Fin n,
            ((dda_phiMat (fun r => P (Q r) omega) m 0).mulVec (v_e p.2) l) ^ 2 } := by
        ext omega; simp [hphi_eq omega]
      rw [hset_eq]
      have hRHS_le : ∫ omega, ∑ l : Fin n,
          ((dda_phiMat (fun r => P (Q r) omega) m 0).mulVec (v_e p.2) l) ^ 2 ∂mu ≤
          1 / ((T : ℝ) ^ 2 * (n : ℝ)) ^ 3 :=
        calc _ ≤ lam2 ^ (m + 1) * ∑ l : Fin n, (v_e p.2 l) ^ 2 := hcon
          _ ≤ lam2 ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left (hve_norm p.2) (pow_nonneg hlam2_nn _)
          _ = lam2 ^ (m + 1) := mul_one _
          _ ≤ 1 / ((T : ℝ) ^ 2 * (n : ℝ)) ^ 3 := hlam_pow_le
      have heps2 : 0 < eps ^ 2 := sq_pos_of_pos heps_pos
      have hdiv := div_le_div_of_nonneg_right (hmkv.trans hRHS_le) heps2.le
      have hcancel_l : eps ^ 2 * mu.real { omega | eps ^ 2 ≤ ∑ l : Fin n,
          ((dda_phiMat (fun r => P (Q r) omega) m 0).mulVec (v_e p.2) l) ^ 2 } / eps ^ 2 =
          mu.real { omega | eps ^ 2 ≤ ∑ l : Fin n,
            ((dda_phiMat (fun r => P (Q r) omega) m 0).mulVec (v_e p.2) l) ^ 2 } :=
        mul_div_cancel_left₀ _ heps2.ne'
      have hcancel_r : (1 / ((T : ℝ) ^ 2 * (n : ℝ)) ^ 3) / eps ^ 2 = 1 / ((T : ℝ) ^ 2 * (n : ℝ)) := by
        dsimp [eps]; field_simp [hT_pos.ne', hn_pos.ne']
      linarith
    · simp [MeasureTheory.measureReal_def]; positivity
  -- Union bound over (t, j)
  let Iall := Finset.Icc 1 T ×ˢ (Finset.univ : Finset (Fin n))
  let Bad := ⋃ p ∈ Iall, bad p
  have hBad_meas_le : mu Bad ≤ ENNReal.ofReal (1 / (T : ℝ)) := by
    calc mu Bad ≤ ∑ p ∈ Iall, mu (bad p) := MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ p ∈ Iall, ENNReal.ofReal (mu.real (bad p)) :=
          Finset.sum_congr rfl fun p _ => (ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top mu _)).symm
      _ ≤ ∑ _p ∈ Iall, ENNReal.ofReal (1 / ((T : ℝ) ^ 2 * (n : ℝ))) :=
          Finset.sum_le_sum fun p hp => ENNReal.ofReal_le_ofReal (hbad_le p hp)
      _ = ENNReal.ofReal (∑ _p ∈ Iall, (1 / ((T : ℝ) ^ 2 * (n : ℝ)))) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
      _ = ENNReal.ofReal (1 / (T : ℝ)) := by
          congr 1
          simp only [Iall, Finset.sum_const, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp [hT_pos.ne', hn_pos.ne']
  have hGood_sub : Badᶜ ⊆ { omega |
      dda_avgFun f (dda_runAvg (x omega) T i) - dda_avgFun f x_star ≤
        psi x_star / ((T : ℝ) * alpha T) +
        (L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
        (3 * L ^ 2 / (T : ℝ)) *
          (6 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / (1 - lam2) +
            1 / ((T : ℝ) * Real.sqrt (n : ℝ)) + 2) *
          ∑ t ∈ Finset.Icc 1 T, alpha t } := by
    intro omega homega
    have hnot : ∀ p ∈ Iall, omega ∉ bad p := fun p hp h => homega (Set.mem_biUnion hp h)
    have hdev : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin n,
        dda_dualNorm nrm (dda_zBar (z omega) t - z omega t j) ≤
          L * (6 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / (1 - lam2) +
            1 / ((T : ℝ) * Real.sqrt (n : ℝ)) + 2) := by
      intro t ht j
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
      have hdnorm := dda_dualNorm_isNorm hp.1
      have hg_norm : ∀ s, 1 ≤ s → ∀ l : Fin n, dda_dualNorm nrm (g omega s l) ≤ L :=
        fun s hs l => hsg l (x omega s l) ((hrun omega).2.2.2 s hs l).1 (g omega s l) ((hrun omega).2.1 s hs l)
      have hdiff : dda_zBar (z omega) t - z omega t j =
          ∑ s ∈ Finset.Ico 1 t, ∑ l : Fin n,
            (1 / (n : ℝ) - (dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l) • g omega s l := by
        rw [dda_zBar_eq_sum_TV (fun r => (hPds r omega).1) (hrun omega) ht1,
            dda_z_unroll_TV (hrun omega) ht1 j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => (sub_smul _ _ _).symm
      have hsum_l1 : dda_dualNorm nrm (dda_zBar (z omega) t - z omega t j) ≤
          L * ∑ s ∈ Finset.Ico 1 t, ∑ l : Fin n,
            |(dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ)| := by
        rw [hdiff]
        calc _ ≤ ∑ s ∈ Finset.Ico 1 t, dda_dualNorm nrm (∑ l : Fin n,
                (1 / (n : ℝ) - (dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l) • g omega s l) :=
              dda_norm_sum_le hdnorm _ _
          _ ≤ ∑ s ∈ Finset.Ico 1 t, ∑ l : Fin n,
                |(dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ)| * L :=
              Finset.sum_le_sum fun s hs =>
                (dda_norm_sum_le hdnorm _ _).trans <| Finset.sum_le_sum fun l _ => by
                  rw [hdnorm.2.2.1, abs_sub_comm]
                  exact mul_le_mul_of_nonneg_left (hg_norm s (Finset.mem_Ico.mp hs).1 l) (abs_nonneg _)
          _ = _ := by simp_rw [← Finset.sum_mul, mul_comm _ L]
      have hrow_l1_le : ∑ s ∈ Finset.Ico 1 t, ∑ l : Fin n,
          |(dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ)| ≤
          6 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / (1 - lam2) +
          1 / ((T : ℝ) * Real.sqrt (n : ℝ)) + 2 := by
        have hterm2 : ∀ s : ℕ, ∑ l : Fin n,
            |(dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ)| ≤ 2 := fun s =>
          dda_ds_l1_le_two (by omega) (dda_ds_phiMat (fun r => (hPds r omega).1) _ _) j
        by_cases htm : m + 2 ≤ t
        · let s0 := t - 1 - m
          have hnbad := hnot (t, j) (Finset.mem_product.mpr ⟨ht, Finset.mem_univ j⟩)
          simp only [bad, htm, ↓reduceIte, Set.mem_ofPred_eq, not_le] at hnbad
          have hsplit_s : Finset.Ico 1 t =
              Finset.Ico 1 s0 ∪ Finset.Ico s0 (t - 1) ∪ {t - 1} := by
            ext s; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
          have hd1 : Disjoint (Finset.Ico 1 s0) (Finset.Ico s0 (t - 1)) := by
            rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
          have hd2 : Disjoint (Finset.Ico 1 s0 ∪ Finset.Ico s0 (t - 1)) {t - 1} := by
            rw [Finset.disjoint_left]; intro s h1 h2
            simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at h1 h2; omega
          rw [hsplit_s, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
          have hlast := hterm2 (t - 1)
          have hmid : ∑ s ∈ Finset.Ico s0 (t - 1), ∑ l : Fin n,
              |(dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ)| ≤
              2 * (m : ℝ) := by
            calc _ ≤ ∑ _s ∈ Finset.Ico s0 (t - 1), (2 : ℝ) := Finset.sum_le_sum fun s _ => hterm2 s
              _ = 2 * (m : ℝ) := by
                  simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
                    show t - 1 - s0 = m by omega]; ring
          have htail : ∑ s ∈ Finset.Ico 1 s0, ∑ l : Fin n,
              |(dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ)| ≤
              1 / ((T : ℝ) * Real.sqrt (n : ℝ)) := by
            have hper : ∀ s ∈ Finset.Ico 1 s0, ∑ l : Fin n,
                |(dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ)| ≤
                1 / ((T : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
              intro s hs
              have hss0 : s + 1 ≤ s0 := by have := (Finset.mem_Ico.mp hs).2; omega
              let w0 : Fin n → ℝ := ((dda_phiMat (fun r => P r omega) (t - 1) s0)ᵀ).mulVec (v_e j)
              have hA : ∀ l : Fin n, (dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ) =
                  ((dda_phiMat (fun r => P r omega) (t - 1) (s + 1))ᵀ).mulVec (v_e j) l := by
                intro l
                simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v_e, mul_sub,
                  Finset.sum_sub_distrib, ← Finset.sum_mul,
                  (dda_ds_phiMat (fun r => (hPds r omega).1) (t - 1) (s + 1)).2.2 l, one_mul]
                simp
              have hl2_le : ∑ l : Fin n,
                  ((dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ)) ^ 2 ≤ eps ^ 2 := by
                by_cases hseq : s + 1 = s0
                · have hw_eq : ∀ l : Fin n, (dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ) = w0 l :=
                    fun l => by rw [hA l, hseq]
                  simp_rw [hw_eq]; exact hnbad.le
                · have hfac := dda_phiMat_split (fun r => P r omega) (t := t - 1) (s0 := s0 - 1) (s := s + 1)
                    (by omega) (by omega)
                  rw [show s0 - 1 + 1 = s0 by omega] at hfac
                  have hw_eq : ∀ l : Fin n, (dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ) =
                      ((dda_phiMat (fun r => P r omega) (s0 - 1) (s + 1))ᵀ).mulVec w0 l :=
                    fun l => by rw [hA l, hfac, Matrix.transpose_mul, Matrix.mulVec_mulVec]
                  simp_rw [hw_eq]
                  exact (dda_ds_l2_le
                    (dda_ds_transpose (dda_ds_phiMat (fun r => (hPds r omega).1) (s0 - 1) (s + 1))) w0).trans hnbad.le
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
                (fun l => |(dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ)|)
              simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
              have hsq : (∑ l : Fin n, |(dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ)|) ^ 2 ≤
                  (1 / ((T : ℝ) ^ 2 * Real.sqrt (n : ℝ))) ^ 2 := by
                have h1 : (n : ℝ) * eps ^ 2 = (1 / ((T : ℝ) ^ 2 * Real.sqrt (n : ℝ))) ^ 2 := by
                  dsimp [eps]
                  rw [div_pow, one_pow, div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
                  field_simp [hT_pos.ne', hn_pos.ne']
                linarith [mul_le_mul_of_nonneg_left hl2_le hn_pos.le]
              exact le_of_sq_le_sq hsq (by positivity)
            calc _ ≤ ∑ _s ∈ Finset.Ico 1 s0, (1 / ((T : ℝ) ^ 2 * Real.sqrt (n : ℝ))) := Finset.sum_le_sum hper
              _ = ((s0 - 1 : ℕ) : ℝ) * (1 / ((T : ℝ) ^ 2 * Real.sqrt (n : ℝ))) := by
                  simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              _ ≤ (T : ℝ) * (1 / ((T : ℝ) ^ 2 * Real.sqrt (n : ℝ))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : s0 - 1 ≤ T)) (by positivity)
              _ = 1 / ((T : ℝ) * Real.sqrt (n : ℝ)) := by
                  field_simp [hT_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
          have h2m : 2 * (m : ℝ) ≤ 6 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / (1 - lam2) := by
            have h := mul_le_mul_of_nonneg_left hm_le (by norm_num : (0 : ℝ) ≤ 2)
            rw [← mul_div_assoc, show (2 : ℝ) * (3 * Real.log ((T : ℝ) ^ 2 * (n : ℝ))) =
              6 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) by ring] at h
            exact h
          linarith [htail, hmid, hlast, h2m]
        · -- Short history t <= m + 1: at most m terms, all <= 2
          calc ∑ s ∈ Finset.Ico 1 t, ∑ l : Fin n,
                |(dda_phiMat (fun r => P r omega) (t - 1) (s + 1)) j l - 1 / (n : ℝ)|
              ≤ ∑ _s ∈ Finset.Ico 1 t, (2 : ℝ) := Finset.sum_le_sum fun s _ => hterm2 s
            _ = 2 * ((t - 1 : ℕ) : ℝ) := by simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
            _ ≤ 2 * (m : ℝ) := by
                have : ((t - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : t - 1 ≤ m)
                linarith
            _ ≤ _ := by
                have h2m : 2 * (m : ℝ) ≤ 6 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / (1 - lam2) := by
                  have h := mul_le_mul_of_nonneg_left hm_le (by norm_num : (0 : ℝ) ≤ 2)
                  rw [← mul_div_assoc, show (2 : ℝ) * (3 * Real.log ((T : ℝ) ^ 2 * (n : ℝ))) =
                    6 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) by ring] at h
                  exact h
                linarith [h2m, (show 0 ≤ 1 / ((T : ℝ) * Real.sqrt (n : ℝ)) by positivity)]
      exact hsum_l1.trans (mul_le_mul_of_nonneg_left hrow_l1_le hL)
    have hmast := dda_master_TV (by omega) hp hL hconv hlip hsg (fun r => (hPds r omega).1)
      hpos hanti (hrun omega) hT hx_star i
    let D : ℝ := 6 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / (1 - lam2) +
      1 / ((T : ℝ) * Real.sqrt (n : ℝ)) + 2
    have hshift : ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * (L * D) =
        (L * D) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) := by rw [← Finset.sum_mul, mul_comm]
    have hdev_sum_shift : ∀ j : Fin n,
        ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar (z omega) t - z omega t j) ≤
        (L * D) * ∑ t ∈ Finset.Icc 1 T, alpha t := by
      intro j
      have h1_zero : dda_zBar (z omega) 1 - z omega 1 j = 0 := by
        simp [dda_zBar, (hrun omega).1]
      have hsplit : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hterm1 : alpha (1 - 1) * dda_dualNorm nrm (dda_zBar (z omega) 1 - z omega 1 j) = 0 := by
        rw [h1_zero, ((dda_dualNorm_isNorm hp.1).2.1 0).mpr rfl, mul_zero]
      conv_lhs => rw [hsplit]
      rw [Finset.sum_insert (by simp), hterm1, zero_add]
      calc ∑ t ∈ Finset.Icc 2 T, alpha (t - 1) * dda_dualNorm nrm (dda_zBar (z omega) t - z omega t j)
          ≤ ∑ t ∈ Finset.Icc 2 T, alpha (t - 1) * (L * D) :=
            Finset.sum_le_sum fun t ht =>
              mul_le_mul_of_nonneg_left
                (hdev t (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
                  (Finset.mem_Icc.mp ht).2⟩) j)
                (hpos (t - 1)).le
        _ = (L * D) * ∑ t ∈ Finset.Icc 2 T, alpha (t - 1) := by rw [← Finset.sum_mul, mul_comm]
        _ = (L * D) * ∑ s ∈ Finset.Icc 1 (T - 1), alpha s := by
            congr 1
            refine Finset.sum_nbij' (fun t => t - 1) (fun s => s + 1)
              (fun t ht => by simp only [Finset.mem_Icc] at ht ⊢; omega)
              (fun s hs => by simp only [Finset.mem_Icc] at hs ⊢; omega)
              (fun t ht => by simp only [Finset.mem_Icc] at ht; omega)
              (fun s hs => by simp only [Finset.mem_Icc] at hs; omega)
              (fun _ _ => rfl)
        _ ≤ (L * D) * ∑ s ∈ Finset.Icc 1 T, alpha s := by
            have hD_nn : 0 ≤ L * D := mul_nonneg hL (by
              have hlog_nn : 0 ≤ Real.log ((T : ℝ) ^ 2 * (n : ℝ)) := Real.log_nonneg (by
                have h1T : (1 : ℝ) ≤ T := by exact_mod_cast hT
                have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
                nlinarith)
              positivity)
            apply mul_le_mul_of_nonneg_left _ hD_nn
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun s hs => by simp only [Finset.mem_Icc] at hs ⊢; omega)
              (fun s _ _ => (hpos s).le)
    have h3 : (2 * L / ((n : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
        alpha (t - 1) * dda_dualNorm nrm (dda_zBar (z omega) t - z omega t j) ≤
        (2 * L ^ 2 / (T : ℝ)) * D * ∑ t ∈ Finset.Icc 1 T, alpha t := by
      have hs : ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
          alpha (t - 1) * dda_dualNorm nrm (dda_zBar (z omega) t - z omega t j) ≤
          (n : ℝ) * (L * D) * ∑ t ∈ Finset.Icc 1 T, alpha t := by
        rw [Finset.sum_comm]
        calc ∑ j : Fin n, ∑ t ∈ Finset.Icc 1 T,
              alpha (t - 1) * dda_dualNorm nrm (dda_zBar (z omega) t - z omega t j)
            ≤ ∑ _j : Fin n, (L * D) * ∑ t ∈ Finset.Icc 1 T, alpha t :=
              Finset.sum_le_sum fun j _ => hdev_sum_shift j
          _ = (n : ℝ) * (L * D) * ∑ t ∈ Finset.Icc 1 T, alpha t := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * L / ((n : ℝ) * (T : ℝ)) by positivity)
      have heq : 2 * L / ((n : ℝ) * (T : ℝ)) * ((n : ℝ) * (L * D) * ∑ t ∈ Finset.Icc 1 T, alpha t) =
          (2 * L ^ 2 / (T : ℝ)) * D * ∑ t ∈ Finset.Icc 1 T, alpha t := by
        field_simp [hn_pos.ne', hT_pos.ne']
      exact hmul.trans (le_of_eq heq)
    have h4 : (L / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        alpha (t - 1) * dda_dualNorm nrm (dda_zBar (z omega) t - z omega t i) ≤
        (L ^ 2 / (T : ℝ)) * D * ∑ t ∈ Finset.Icc 1 T, alpha t := by
      have hs := hdev_sum_shift i
      have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ L / (T : ℝ) by positivity)
      exact hmul.trans (le_of_eq (by ring))
    have hcomb_eq : (2 * L ^ 2 / (T : ℝ)) * D * ∑ t ∈ Finset.Icc 1 T, alpha t +
        (L ^ 2 / (T : ℝ)) * D * ∑ t ∈ Finset.Icc 1 T, alpha t =
        (3 * L ^ 2 / (T : ℝ)) * D * ∑ t ∈ Finset.Icc 1 T, alpha t := by ring
    exact hmast.trans (by
      have hsum := add_le_add h3 h4
      rw [hcomb_eq] at hsum
      have hD : 6 * Real.log ((T : ℝ) ^ 2 * (n : ℝ)) / (1 - lam2) +
          1 / ((T : ℝ) * Real.sqrt (n : ℝ)) + 2 = D := rfl
      rw [hD, add_assoc]
      exact add_le_add le_rfl hsum)
  have hBad_real : mu.real Bad ≤ 1 / (T : ℝ) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_meas_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hBad_meas : MeasurableSet Bad := by
    refine MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ => ?_
    dsimp [bad]; split_ifs with hm2
    · refine measurableSet_le measurable_const ?_
      have hmat : ∃ G : (Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin n) (Fin n) ℝ,
          Measurable G ∧
          ∀ omega, G (fun r => P (p.1 - 1 - m + r.1) omega) =
            dda_phiMat (fun r => P r omega) (p.1 - 1) (p.1 - 1 - m) := by
        have hb : ∀ k : ℕ, k ≤ m →
            ∃ G : (Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin n) (Fin n) ℝ,
              Measurable G ∧
              ∀ omega, G (fun r => P (p.1 - 1 - m + r.1) omega) =
                dda_phiMat (fun r => P r omega) (p.1 - 1 - m + k) (p.1 - 1 - m) := by
          intro k hk
          induction k with
          | zero =>
            exact ⟨fun f => f ⟨0, Nat.succ_pos m⟩, measurable_pi_apply _, fun omega => by
              simp [dda_phiMat_self]⟩
          | succ k ihk =>
            obtain ⟨G0, hG0m, hG0eq⟩ := ihk (by omega)
            let cur : (Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin n) (Fin n) ℝ :=
              fun f => f ⟨k + 1, by omega⟩
            have hcm : Measurable cur := measurable_pi_apply _
            refine ⟨fun f => cur f * G0 f, ?_, fun omega => ?_⟩
            · refine Measurable.of_eval_matrix _ fun a b => ?_
              change Measurable fun f => ∑ l : Fin n, cur f a l * G0 f l b
              exact Finset.measurable_sum Finset.univ fun l _ =>
                (dda_mat_entry_measurable hcm a l).mul (dda_mat_entry_measurable hG0m l b)
            · dsimp [cur]; rw [hG0eq omega,
                show p.1 - 1 - m + (k + 1) = (p.1 - 1 - m + k) + 1 by omega,
                dda_phiMat_succ_left _ (by omega)]
        obtain ⟨G, hGm, hGeq⟩ := hb m le_rfl
        refine ⟨G, hGm, fun omega => ?_⟩
        rw [hGeq omega, show p.1 - 1 - m + m = p.1 - 1 by omega]
      obtain ⟨G, hGm, hGeq⟩ := hmat
      have hGm' : Measurable (fun omega => dda_phiMat (fun r => P r omega) (p.1 - 1) (p.1 - 1 - m)) := by
        convert hGm.comp (Measurable.of_eval fun r : Fin (m + 1) => hPm (p.1 - 1 - m + r.1)) using 1
        exact funext fun omega => (hGeq omega).symm
      exact Finset.measurable_sum Finset.univ fun l _ =>
        (Finset.measurable_sum Finset.univ fun a _ =>
          (dda_mat_entry_measurable hGm' a l).mul measurable_const).pow_const 2
    · exact MeasurableSet.empty
  have hcomp_real : (mu Badᶜ).toReal = 1 - mu.real Bad := by
    rw [MeasureTheory.measure_compl hBad_meas (MeasureTheory.measure_ne_top mu _),
        MeasureTheory.measure_univ,
        ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one]
    rfl
  have hmono : (mu Badᶜ).toReal ≤ (mu _).toReal :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top mu _) (MeasureTheory.measure_mono hGood_sub)
  linarith

-- === MODULE: M14_Thm1Fix.lean ===
/-! ### Claim 4 (Theorem 1) with printed alpha(t) step sizes in deviation terms + on-X Lipschitz -/

/-- Theorem 1 (Section 3.1) with printed alpha(t) (instead of alpha(t-1)) in both
    network deviation terms, on-X Lipschitz (L433), and explicit subgradient bound (L444). -/
def claim_2 : Prop :=
  ∀ (n d : ℕ) (_hn : 1 ≤ n)
    (nrm : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (psi : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_psi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    dda_IsProxSetup nrm X psi grad_psi →
    ∀ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ), 0 ≤ L →
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    (∀ i, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ L * nrm (a - b)) →
    (∀ i, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ L) →
    ∀ (P : Matrix (Fin n) (Fin n) ℝ), dda_IsDoublyStochastic P →
    ∀ (alpha : ℕ → ℝ), (∀ t, 0 < alpha t) → Antitone alpha →
    ∀ (x z g : ℕ → Fin n → EuclideanSpace ℝ (Fin d)),
      dda_IsDDARun X psi f P alpha x z g →
      ∀ (T : ℕ), 1 ≤ T →
      ∀ x_star ∈ X, ∀ i : Fin n,
        dda_avgFun f (dda_runAvg x T i) - dda_avgFun f x_star ≤
          psi x_star / ((T : ℝ) * alpha T) +
          (L ^ 2 / (2 * (T : ℝ))) * ∑ t ∈ Finset.Icc 1 T, alpha (t - 1) +
          (2 * L / ((n : ℝ) * (T : ℝ))) *
            ∑ t ∈ Finset.Icc 1 T, ∑ j : Fin n,
              alpha t * dda_dualNorm nrm (dda_zBar z t - z t j) +
          (L / (T : ℝ)) *
            ∑ t ∈ Finset.Icc 1 T, alpha t * dda_dualNorm nrm (dda_zBar z t - z t i)

private lemma dda_proj_1d_clip_B {B z a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    dda_IsProj ({ x : EuclideanSpace ℝ (Fin 1) | |x 0| ≤ B })
      (fun x => (1 / 2 : ℝ) * (x 0) ^ 2)
      (EuclideanSpace.single 0 z) a
      (EuclideanSpace.single 0 (max (-B) (min B (-a * z)))) := by
  let w0 : ℝ := max (-B) (min B (-a * z))
  have hw0_abs : |w0| ≤ B := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨by change |(EuclideanSpace.single 0 w0 : EuclideanSpace ℝ (Fin 1)) 0| ≤ B; simpa using hw0_abs,
    fun y hy => ?_⟩
  have hy_abs : -B ≤ y 0 ∧ y 0 ≤ B := abs_le.mp hy
  have hi_w : inner ℝ (EuclideanSpace.single 0 z : EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single 0 w0) = z * w0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hi_y : inner ℝ (EuclideanSpace.single 0 z : EuclideanSpace ℝ (Fin 1)) y = z * y 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hsw : (EuclideanSpace.single 0 w0 : EuclideanSpace ℝ (Fin 1)) 0 = w0 := by simp
  dsimp only
  rw [hi_w, hi_y, hsw]
  have hkey : 0 ≤ (y 0 - w0) * (z + w0 / a) := by
    by_cases h1 : -a * z ≤ -B
    · have hw : w0 = -B := by
        dsimp [w0]; rw [min_eq_right (by linarith), max_eq_left h1]
      rw [hw]
      have hz : z + (-B) / a ≥ 0 := by
        have h' : B / a ≤ z := by rw [div_le_iff₀ ha]; linarith
        rw [neg_div]; linarith
      exact mul_nonneg (by linarith [hy_abs.1]) hz
    · push Not at h1
      by_cases h2 : B ≤ -a * z
      · have hw : w0 = B := by
          dsimp [w0]; rw [min_eq_left h2, max_eq_right (by linarith)]
        rw [hw]
        have hz : z + B / a ≤ 0 := by
          have h' : B / a ≤ -z := by rw [div_le_iff₀ ha]; linarith
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hy_abs.2]) hz
      · push Not at h2
        have hw : w0 = -a * z := by
          dsimp [w0]; rw [min_eq_right h2.le, max_eq_right h1.le]
        rw [hw]
        have : z + -a * z / a = 0 := by field_simp [ha.ne']; ring
        rw [this, mul_zero]
  have hquad : (z * y 0 + (1 / 2 : ℝ) * (y 0) ^ 2 / a) -
      (z * w0 + (1 / 2 : ℝ) * w0 ^ 2 / a) =
      (y 0 - w0) * (z + w0 / a) + (y 0 - w0) ^ 2 / (2 * a) := by
    field_simp [ha.ne']; ring
  have hsq : 0 ≤ (y 0 - w0) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by positivity)
  linarith

private lemma dda_fin20_sum_ite (a b : ℝ) :
    ∑ j : Fin 20, (if j = (0 : Fin 20) then a else b) = a + 19 * b := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 20))]
  simp only [↓reduceIte]
  congr 1
  have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin 20), (if j = (0 : Fin 20) then a else b) =
      ∑ _j ∈ Finset.univ.erase (0 : Fin 20), b :=
    Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  norm_num

/-- Counterexample refuting Theorem 1 with printed alpha(t) in deviation terms.
    Uses n = 20, d = 1, bounded X = [-2, 2], psi(x) = x^2/2, globally 1-Lipschitz convex
    objectives f_0(x) = -x and f_j(x) = max(0, x) (j >= 1) with unique global minimizer x* = 0,
    P = I, strictly decreasing positive alpha, T = 3, i = 0 (LHS = 0.885 > 0.8682 = RHS). -/
theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  let nrm : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => ‖x‖
  let X : Set (EuclideanSpace ℝ (Fin 1)) := { x | |x 0| ≤ 2 }
  let psi : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (1 / 2 : ℝ) * (x 0) ^ 2
  let grad_psi : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x => x
  let f : Fin 20 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun i x => if i = 0 then -x 0 else max 0 (x 0)
  let P : Matrix (Fin 20) (Fin 20) ℝ := 1
  let alpha : ℕ → ℝ := fun t =>
    if t = 0 then 1 else if t = 1 then 99 / 100 else if t = 2 then 98 / 100 else 1 / (1000 + (t : ℝ))
  let g : ℕ → Fin 20 → EuclideanSpace ℝ (Fin 1) :=
    fun _ i => if i = 0 then EuclideanSpace.single 0 (-1) else 0
  let z : ℕ → Fin 20 → EuclideanSpace ℝ (Fin 1) :=
    fun t i => if i = 0 then EuclideanSpace.single 0 (-((t - 1 : ℕ) : ℝ)) else 0
  let x : ℕ → Fin 20 → EuclideanSpace ℝ (Fin 1) :=
    fun t i => EuclideanSpace.single 0 (max (-2) (min 2 (-alpha (t - 1) * (z t i) 0)))
  have hnorm : dda_IsNorm nrm := ⟨norm_nonneg, fun _ => norm_eq_zero,
    fun c v => by simp [nrm, norm_smul, Real.norm_eq_abs], norm_add_le⟩
  have hnorm_eq : ∀ v : EuclideanSpace ℝ (Fin 1), nrm v = |v 0| := by
    intro v
    simp only [nrm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs]
    rw [Real.sqrt_sq (abs_nonneg _)]
  have hdual_eq : ∀ v : EuclideanSpace ℝ (Fin 1), dda_dualNorm nrm v = |v 0| := by
    intro v
    apply le_antisymm
    · refine csSup_le ⟨0, 0, by simp [nrm], by simp⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [hnorm_eq] at hu
      have hi : inner ℝ v u = v 0 * u 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hi]
      calc v 0 * u 0 ≤ |v 0 * u 0| := le_abs_self _
        _ = |v 0| * |u 0| := abs_mul _ _
        _ ≤ |v 0| * 1 := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
        _ = |v 0| := mul_one _
    · let sgn : ℝ := if 0 ≤ v 0 then 1 else -1
      let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 sgn
      have hu : nrm u ≤ 1 := by
        rw [hnorm_eq]; simp only [u, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, sgn]
        split_ifs <;> norm_num
      have hi : inner ℝ v u = |v 0| := by
        simp only [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, star_trivial, sgn]
        split_ifs with hv
        · simp [abs_of_nonneg hv]
        · simp [abs_of_neg (lt_of_not_ge hv)]
      refine le_csSup ⟨|v 0|, ?_⟩ ⟨u, hu, hi.symm⟩
      rintro _ ⟨w, hw, rfl⟩
      rw [hnorm_eq] at hw
      have hiw : inner ℝ v w = v 0 * w 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hiw]
      calc v 0 * w 0 ≤ |v 0 * w 0| := le_abs_self _
        _ = |v 0| * |w 0| := abs_mul _ _
        _ ≤ |v 0| * 1 := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
        _ = |v 0| := mul_one _
  have hgrad_all : ∀ v : EuclideanSpace ℝ (Fin 1), HasGradientAt psi v v := by
    intro v
    have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) => (1 / 2 : ℝ) * ‖y‖ ^ 2) v v := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((hasFDerivAt_id v).norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv (by
        ext w; simp [innerSL_apply_apply])
    have heq : psi = fun y : EuclideanSpace ℝ (Fin 1) => (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
      funext y
      simp only [psi, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (sq_nonneg _)]
    rwa [heq]
  have hprox : dda_IsProxSetup nrm X psi grad_psi := by
    refine ⟨hnorm, ?_, ?_, ?_, fun v _ => hgrad_all v, ?_, ?_, ?_⟩
    · have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 1) => |v 0|) :=
        (EuclideanSpace.proj (0 : Fin 1) |>.continuous).abs
      exact isClosed_Iic.preimage hcont
    · intro a ha b hb s t hs ht hst
      change |s * a 0 + t * b 0| ≤ 2
      have ha' : -2 ≤ a 0 ∧ a 0 ≤ 2 := abs_le.mp ha
      have hb' : -2 ≤ b 0 ∧ b 0 ≤ 2 := abs_le.mp hb
      rw [abs_le]; constructor <;> nlinarith
    · simp [X]
    · intro a _ b _
      have heq : nrm (a - b) ^ 2 = (a 0 - b 0) ^ 2 := by
        rw [hnorm_eq]; simp [sq_abs]
      have hinner : inner ℝ (grad_psi a) (b - a) = a 0 * (b 0 - a 0) := by
        simp [grad_psi, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring
      rw [heq, hinner]; simp only [psi]; linarith [sq_nonneg (a 0 - b 0)]
    · intro a _; simp only [psi]; positivity
    · simp [psi]
  have hconv : ∀ i : Fin 20, ConvexOn ℝ Set.univ (f i) := by
    intro i
    by_cases hi : i = 0
    · refine ⟨convex_univ, fun a _ b _ s t _ _ _ => ?_⟩
      simp only [f, hi, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    · refine ⟨convex_univ, fun a _ b _ s t hs ht _ => ?_⟩
      simp only [f, hi, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine max_le (by positivity) ?_
      have ha := le_max_right (0 : ℝ) (a 0)
      have hb := le_max_right (0 : ℝ) (b 0)
      nlinarith
  have hlip : ∀ i : Fin 20, ∀ a ∈ X, ∀ b ∈ X, |f i a - f i b| ≤ 1 * nrm (a - b) := by
    intro i a _ b _
    rw [one_mul, hnorm_eq, PiLp.sub_apply]
    by_cases hi : i = 0
    · simp only [f, hi, ↓reduceIte]
      rw [show -a 0 - -b 0 = -(a 0 - b 0) by ring, abs_neg]
    · simp only [f, hi, ↓reduceIte]
      rw [abs_le]
      rcases max_cases (0 : ℝ) (a 0) with ⟨ha1, _⟩ | ⟨ha1, _⟩ <;>
        rcases max_cases (0 : ℝ) (b 0) with ⟨hb1, _⟩ | ⟨hb1, _⟩ <;>
        rw [ha1, hb1] <;> constructor <;>
        linarith [le_abs_self (a 0 - b 0), neg_le_abs (a 0 - b 0)]
  have hsg_bound : ∀ i : Fin 20, ∀ a ∈ X, ∀ v, dda_IsSubgrad (f i) a v → dda_dualNorm nrm v ≤ 1 := by
    intro i a _ v hv
    rw [hdual_eq]
    have h1 := hv (a + EuclideanSpace.single 0 1)
    have h2 := hv (a + EuclideanSpace.single 0 (-1))
    have hin1 : inner ℝ v (a + EuclideanSpace.single 0 1 - a) = v 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hin2 : inner ℝ v (a + EuclideanSpace.single 0 (-1) - a) = -v 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hin1] at h1; rw [hin2] at h2
    by_cases hi : i = 0
    · simp only [f, hi, ↓reduceIte, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply] at h1 h2
      rw [abs_le]; constructor <;> linarith
    · simp only [f, hi, ↓reduceIte, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply] at h1 h2
      rw [abs_le]
      have h1' : max 0 (a 0 + 1) ≤ max 0 (a 0) + 1 :=
        max_le (by linarith [le_max_left (0 : ℝ) (a 0)]) (by linarith [le_max_right (0 : ℝ) (a 0)])
      have h2' : max 0 (a 0 + -1) ≤ max 0 (a 0) :=
        max_le (le_max_left 0 _) (by linarith [le_max_right (0 : ℝ) (a 0)])
      constructor <;> linarith
  have hP : dda_IsDoublyStochastic P :=
    ⟨fun i j => by simp [P, Matrix.one_apply]; split_ifs <;> norm_num,
     fun i => by simp [P, Matrix.one_apply],
     fun j => by simp [P, Matrix.one_apply]⟩
  have ha_pos : ∀ t, 0 < alpha t := fun t => by dsimp [alpha]; split_ifs <;> positivity
  have ha_anti : Antitone alpha :=
    antitone_nat_of_succ_le fun t => by
      dsimp [alpha]
      rcases t with _ | _ | _ | t
      · norm_num
      · norm_num
      · norm_num
      · simp only [Nat.succ_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        push_cast; linarith
  have hz_eq : ∀ t i, z t i = EuclideanSpace.single 0 ((z t i) 0) := by
    intro t i; ext j; fin_cases j; simp
  have hrun : dda_IsDDARun X psi f P alpha x z g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; ext j; fin_cases j; simp [z]; split_ifs <;> simp
    · intro t _ i y'
      by_cases hi : i = 0
      · simp only [f, g, hi, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_one, PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, star_trivial]
        linarith
      · have hx0 : (x t i) 0 = 0 := by simp [x, z, hi]
        simp only [f, g, hi, ↓reduceIte, inner_zero_left, add_zero, hx0, max_self]
        exact le_max_left 0 (y' 0)
    · intro t ht i; ext j; fin_cases j
      simp only [z, g, P, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hi : i = 0
      · simp [hi, EuclideanSpace.single]
        have : ((t : ℕ) : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : t = (t - 1) + 1)
        rw [this]; ring
      · simp [hi]
    · intro t _ i
      have hpr := dda_proj_1d_clip_B (B := 2) (z := (z t i) 0) (by norm_num) (ha_pos (t - 1))
      rwa [← hz_eq t i] at hpr
  have hbad := h 20 1 (by norm_num) nrm X psi grad_psi hprox f 1 (by norm_num) hconv hlip hsg_bound
    P hP alpha ha_pos ha_anti x z g hrun 3 (by norm_num) 0 (by simp [X]) 0
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hsum_coord : ∀ {ι : Type} (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin 1)),
      (∑ i ∈ s, v i).ofLp 0 = ∑ i ∈ s, (v i).ofLp 0 := by
    intro ι s v
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons, ih]
  have hzbar_0 : ∀ t : ℕ, (dda_zBar z t) 0 = -((t - 1 : ℕ) : ℝ) / 20 := by
    intro t
    simp only [dda_zBar, PiLp.smul_apply, smul_eq_mul, z]
    rw [Finset.sum_eq_single (0 : Fin 20)]
    · simp [EuclideanSpace.single]; ring
    · intro i _ hi; simp [hi]
    · simp
  have hdev_val : ∀ t : ℕ, ∀ j : Fin 20, dda_dualNorm nrm (dda_zBar z t - z t j) =
      if j = 0 then (19 / 20 : ℝ) * ((t - 1 : ℕ) : ℝ) else ((t - 1 : ℕ) : ℝ) / 20 := by
    intro t j
    rw [hdual_eq, PiLp.sub_apply, hzbar_0 t]
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, z, EuclideanSpace.single, PiLp.single_apply]
      rw [show -((t - 1 : ℕ) : ℝ) / 20 - -((t - 1 : ℕ) : ℝ) = (19 / 20 : ℝ) * ((t - 1 : ℕ) : ℝ) by ring,
          abs_of_nonneg (by positivity)]
    · simp only [hj, ↓reduceIte, z, PiLp.zero_apply, sub_zero]
      rw [show -((t - 1 : ℕ) : ℝ) / 20 = -(((t - 1 : ℕ) : ℝ) / 20) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
  have hx0_avg : (dda_runAvg x 3 0) 0 = 295 / 300 := by
    simp only [dda_runAvg, PiLp.smul_apply, smul_eq_mul, hIcc3]
    rw [hsum_coord]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [x, z, alpha, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
    norm_num
  have hLHS : dda_avgFun f (dda_runAvg x 3 0) - dda_avgFun f 0 = 177 / 200 := by
    simp only [dda_avgFun, f, PiLp.zero_apply, neg_zero, max_self, Finset.sum_const_zero, mul_zero, sub_zero]
    rw [dda_fin20_sum_ite, hx0_avg]
    norm_num
  have hsum_dev : ∀ t : ℕ, ∑ j : Fin 20, alpha t * dda_dualNorm nrm (dda_zBar z t - z t j) =
      alpha t * ((19 / 10 : ℝ) * ((t - 1 : ℕ) : ℝ)) := by
    intro t
    rw [← Finset.mul_sum]; congr 1
    simp_rw [hdev_val t]
    rw [dda_fin20_sum_ite]; ring
  rw [hLHS] at hbad
  simp_rw [hsum_dev, hdev_val _ 0] at hbad
  rw [hIcc3] at hbad
  repeat rw [Finset.sum_insert (by decide)] at hbad
  simp only [Finset.sum_singleton, psi, PiLp.zero_apply, alpha, ↓reduceIte] at hbad
  norm_num at hbad

end Audit.A9193
