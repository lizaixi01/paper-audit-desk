import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Algebra.Star.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10801

open Matrix Filter Topology

-- arXiv:1903.06842v3, prop:data-driven-design, state feedback u = K x.
-- feedback_trajectory_iff derives the power formula from the closed-loop state equation.
def feedback_stable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : Fin n → ℝ, ‖x‖ < δ → ∀ k : ℕ, ‖M ^ k *ᵥ x‖ < ε) ∧
  (∀ x : Fin n → ℝ, Tendsto (fun k : ℕ => M ^ k *ᵥ x) atTop (𝓝 0))

-- [REPAIR] SAFE_GENERALIZATION: Allow nonconsecutive samples satisfying X1 = A X0 + B U. Every trajectory obeys this identity columnwise, and the argument needs no overlap.
-- [REPAIR] SAFE_GENERALIZATION: Drop controllability and observability. Only the state equation enters the result once the stated full row rank is available.
-- [REPAIR] SAFE_GENERALIZATION: Require the rank in (Ud) directly. Excitation and its sample length bound only serve to ensure that rank and are unnecessary once it holds.
-- [REPAIR] SAFE_GENERALIZATION: Allow zero sizes as well. The proof applies to all finite matrix dimensions with the same rank and data hypotheses.
def claim_1 : Prop :=
  ∀ (n m T : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (X0 X1 : Matrix (Fin n) (Fin T) ℝ),
    X1 = A * X0 + B * U →
    (fromRows U X0).rank = n + m →
    ∀ K : Matrix (Fin m) (Fin n) ℝ,
      (feedback_stable (A + B * K) ↔
        ∃ Q : Matrix (Fin T) (Fin n) ℝ,
          (fromBlocks (X0 * Q) (X1 * Q) (Qᵀ * X1ᵀ) (X0 * Q)).PosDef ∧
          K = U * Q * (X0 * Q)⁻¹)


theorem feedback_trajectory_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (x : ℕ → Fin n → ℝ) :
    (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ (K *ᵥ x k)) ↔
      ∀ k : ℕ, x k = (A + B * K) ^ k *ᵥ x 0 := by
  constructor
  · intro h k
    induction k with
    | zero => rw [pow_zero, one_mulVec]
    | succ k ih =>
      rw [h, ih, pow_succ', ← mulVec_mulVec, add_mulVec, ← mulVec_mulVec]
  · intro h k
    rw [h (k + 1), h k, pow_succ', ← mulVec_mulVec, add_mulVec, ← mulVec_mulVec]

theorem feedback_powers_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    feedback_stable M ↔
      Tendsto (fun k : ℕ => M ^ k) atTop (𝓝 0) := by
  constructor
  · intro h
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hj := h.2 (Pi.single j 1)
    simp only [mulVec_single_one] at hj
    exact tendsto_pi_nhds.mp hj i
  · intro h
    constructor
    · intro ε hε
      have hc : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
          ‖p.1 *ᵥ p.2‖) := (continuous_fst.matrix_mulVec continuous_snd).norm
      obtain ⟨U, V, _, hv, huM, hv0, huv⟩ :=
        generalized_tube_lemma h.isCompact_insert_range
          (isCompact_singleton (x := (0 : Fin n → ℝ))) (isOpen_lt hc (continuous_const (y := ε)))
          (by
            rintro ⟨L, y⟩ ⟨_, (rfl : y = 0)⟩
            change ‖L *ᵥ (0 : Fin n → ℝ)‖ < ε
            rwa [mulVec_zero, norm_zero])
      obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.mp hv 0 (hv0 rfl)
      refine ⟨δ, hδ, fun x hx k => ?_⟩
      have hxV := hd (show x ∈ Metric.ball 0 δ by rwa [Metric.mem_ball, dist_zero_right])
      exact huv (Set.mk_mem_prod (huM (Set.mem_insert_of_mem _ (Set.mem_range_self k))) hxV)
    · intro x
      have hc : Continuous (fun L : Matrix (Fin n) (Fin n) ℝ => L *ᵥ x) :=
        continuous_id.matrix_mulVec continuous_const
      simpa only [Function.comp_def, zero_mulVec] using (hc.tendsto 0).comp h

theorem feedback_schur {n : ℕ} (P M : Matrix (Fin n) (Fin n) ℝ) (hp : P.PosDef) :
    (fromBlocks P (M * P) (M * P)ᵀ P).PosDef ↔ (P - M * P * Mᵀ).PosDef := by
  let _ := hp.isUnit.invertible
  have hpdet := hp.det_pos.ne'
  have ht : Pᵀ = P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hp.isHermitian.eq
  have hsem := PosDef.fromBlocks₂₂ P (M * P) hp
  have hdet := det_fromBlocks₂₂ P (M * P) (M * P)ᴴ P
  rw [invOf_eq_nonsing_inv] at hdet
  have hs : M * P * P⁻¹ * (M * P)ᴴ = M * P * Mᵀ := by
    rw [mul_inv_cancel_right_of_invertible, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, ht, Matrix.mul_assoc]
  rw [hs, conjTranspose_eq_transpose_of_trivial] at hsem hdet
  constructor
  · intro h
    apply (hsem.mp h.posSemidef).posDef_iff_det_ne_zero.mpr
    exact right_ne_zero_of_mul (hdet.symm.trans_ne h.det_pos.ne')
  · intro h
    apply (hsem.mpr h.posSemidef).posDef_iff_det_ne_zero.mpr
    rw [hdet]
    exact mul_ne_zero hpdet h.det_pos.ne'

theorem feedback_lift {n m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ)
    (X0 : Matrix (Fin n) (Fin T) ℝ) (hr : (fromRows U X0).rank = n + m)
    (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q : Matrix (Fin T) (Fin n) ℝ, U * Q = K * P ∧ X0 * Q = P := by
  have hs : Function.Surjective (fromRows U X0).mulVec := by
    rw [mulVec_surjective_iff_rank_eq_card, hr, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Nat.add_comm]
  obtain ⟨R, hR⟩ := mulVec_surjective_iff_exists_right_inverse.mp hs
  refine ⟨R * fromRows (K * P) P, ?_⟩
  rw [← fromRows_ext_iff, ← fromRows_mul, ← Matrix.mul_assoc, hR, Matrix.one_mul]







open Filter in
theorem lt60_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : ℕ → E) (g : E →ₗ[ℝ] ℝ)
    (h : Tendsto (fun k => ‖f k‖) atTop (nhds 0)) :
    Tendsto (fun k => g (f k)) atTop (nhds 0) := by
  simpa only [Function.comp_def, map_zero] using
    (g.continuous_of_finiteDimensional.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr h)

open Matrix Filter in
theorem lyap_stable {n : ℕ} (M P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hL : (P - M * P * Mᵀ).PosDef) :
    Filter.Tendsto (fun k : ℕ => M ^ k) Filter.atTop (nhds 0) := by
  let v (k : ℕ) := (M ^ k * P * (M ^ k)ᴴ).trace
  have hd (k : ℕ) : v k - v (k + 1) =
      (M ^ k * (P - M * P * Mᵀ) * (M ^ k)ᴴ).trace := by
    simp only [v, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, pow_succ,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial M]
  have ha : Antitone v := antitone_nat_of_succ_le fun k => sub_nonneg.mp <|
    (hd k).symm ▸ (hL.posSemidef.mul_mul_conjTranspose_same (M ^ k)).trace_nonneg
  have hb : BddBelow (Set.range v) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hP.posSemidef.mul_mul_conjTranspose_same (M ^ k)).trace_nonneg
  have hv := tendsto_atTop_ciInf ha hb
  have ht := (hv.sub (hv.comp (tendsto_add_atTop_nat 1))).sqrt
  simp only [Function.comp_apply, hd, sub_self, Real.sqrt_zero] at ht
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  let normQ := Matrix.toMatrixNormedAddCommGroup (Fin n) _ hL
  let innerQ := Matrix.toMatrixInnerProductSpace (Fin n) _ hL.posSemidef
  exact lt60_entry (fun k : ℕ => M ^ k) (Matrix.entryLinearMap ℝ ℝ i j) ht




open Matrix Filter Topology



theorem stable_lyap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : Tendsto (fun k : ℕ => M ^ k) atTop (𝓝 0)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ (P - M * P * Mᵀ).PosDef := by
  let F := LinearMap.id - LinearMap.mulLeftRight ℝ (M, star M)
  have lim (X : Matrix (Fin n) (Fin n) ℝ) :
      Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, M ^ i * F X * star (M ^ i)) atTop (𝓝 X) := by
    have step (i : ℕ) : M ^ i * F X * star (M ^ i) =
        M ^ i * X * star (M ^ i) - M ^ (i + 1) * X * star (M ^ (i + 1)) := by
      simp only [F, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.mulLeftRight_apply,
        mul_sub, sub_mul, pow_succ, star_mul, mul_assoc]
    simp_rw [step, Finset.sum_range_sub' (fun i => M ^ i * X * star (M ^ i))]
    simpa using (tendsto_const_nhds (x := X)).sub ((hM.mul_const X).mul hM.star)
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have t := lim X
    simp only [hX, mul_zero, zero_mul, Finset.sum_const_zero] at t
    exact tendsto_nhds_unique t tendsto_const_nhds
  obtain ⟨P, hP⟩ := LinearMap.surjective_of_injective inj 1
  have ps : P.PosSemidef := by
    apply isClosed_setOfPred_posSemidef.mem_of_tendsto (lim P)
    refine Eventually.of_forall fun k => ?_
    change (∑ i ∈ Finset.range k, M ^ i * F P * star (M ^ i)).PosSemidef
    refine posSemidef_sum _ fun i _ => ?_
    rw [hP, mul_one]
    exact posSemidef_self_mul_conjTranspose _
  change P - M * P * Mᴴ = 1 at hP
  rw [← conjTranspose_eq_transpose_of_trivial M]
  refine ⟨P, ?_, hP.symm ▸ PosDef.one⟩
  rw [sub_eq_iff_eq_add.mp hP]
  exact PosDef.one.add_posSemidef (ps.mul_mul_conjTranspose_same _)


theorem feedback_parametrization {n m T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (X0 X1 : Matrix (Fin n) (Fin T) ℝ)
    (hx : X1 = A * X0 + B * U) (hr : (fromRows U X0).rank = n + m)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    (∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ (P - (A + B * K) * P * (A + B * K)ᵀ).PosDef) ↔
    ∃ Q : Matrix (Fin T) (Fin n) ℝ,
      (fromBlocks (X0 * Q) (X1 * Q) (Qᵀ * X1ᵀ) (X0 * Q)).PosDef ∧
      K = U * Q * (X0 * Q)⁻¹ := by
  have dyn (Q : Matrix (Fin T) (Fin n) ℝ) (hu : U * Q = K * (X0 * Q)) :
      X1 * Q = (A + B * K) * (X0 * Q) := by
    rw [hx, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hu, Matrix.add_mul,
      Matrix.mul_assoc]
  constructor
  · rintro ⟨P, hp, hl⟩
    obtain ⟨Q, hu, hq⟩ := feedback_lift U X0 hr K P
    have hm := dyn Q (by rw [hu, hq])
    refine ⟨Q, ?_, ?_⟩
    · rw [← transpose_mul, hm, hq]
      exact (feedback_schur P _ hp).mpr hl
    · rw [hu, hq, mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')]
  · rintro ⟨Q, hl, hk⟩
    have hp : (X0 * Q).PosDef := hl.submatrix Sum.inl_injective
    have hu : U * Q = K * (X0 * Q) := by
      rw [hk, nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')]
    refine ⟨X0 * Q, hp, (feedback_schur (X0 * Q) _ hp).mp ?_⟩
    rwa [← transpose_mul, dyn Q hu] at hl

theorem prove_claim_1 : claim_1 := by
  intro n m T A B U X0 X1 hx hr K
  refine (feedback_powers_iff (A + B * K)).trans ?_
  refine Iff.trans ?_ (feedback_parametrization A B U X0 X1 hx hr K)
  constructor
  · exact stable_lyap (A + B * K)
  · rintro ⟨P, hp, hl⟩
    exact lyap_stable (A + B * K) P hp hl

end Audit.A10801
