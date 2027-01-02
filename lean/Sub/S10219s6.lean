import Mathlib
import Audit.A10219
import Audit.A10219s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s6

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Audit.A10219 Audit.A10219s6

private lemma euc_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ => by simp [Real.norm_eq_abs, sq_abs]

private lemma s6_specNorm_eq {m n : ℕ} (A : RMat m n) :
    Audit.A10219s6.spectralNorm A = ‖A‖ := by
  unfold Audit.A10219s6.spectralNorm
  set S : Set ℝ := {t | ∃ x : Fin n → ℝ, sqNorm x ≤ 1 ∧ t = Real.sqrt (sqNorm (matVec A x))}
  have h0m : (0 : ℝ) ∈ S := ⟨0, by simp [sqNorm, vecDot], by simp [sqNorm, vecDot, matVec]⟩
  have hmul : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin A v‖ = Real.sqrt (sqNorm (matVec A v)) := fun v => by
    rw [EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun _ _ => by simp [Real.norm_eq_abs, sq_abs, sq, matVec]; rfl
  have hle : ∀ t ∈ S, t ≤ ‖A‖ := by
    rintro t ⟨x, hx, rfl⟩
    let xe : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm x
    have hxn : ‖xe‖ ≤ 1 := by
      have : ‖xe‖ ^ 2 ≤ 1 ^ 2 := by
        rw [euc_sq]; simpa [sqNorm, vecDot, sq, xe] using hx
      exact le_of_sq_le_sq this zero_le_one
    calc Real.sqrt (sqNorm (matVec A x))
        = ‖Matrix.toEuclideanLin A xe‖ := (hmul xe).symm
      _ ≤ ‖A‖ * ‖xe‖ := Matrix.l2_opNorm_mulVec A xe
      _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hxn (norm_nonneg A)
      _ = ‖A‖ := mul_one _
  have hbdd : BddAbove S := ⟨‖A‖, hle⟩
  apply le_antisymm (csSup_le ⟨0, h0m⟩ hle)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (le_csSup hbdd h0m) fun ve => ?_
  by_cases h0 : ‖ve‖ = 0
  · rw [norm_eq_zero.mp h0, map_zero, norm_zero, norm_zero, mul_zero]
  · have hpos : 0 < ‖ve‖ := lt_of_le_of_ne (norm_nonneg ve) (Ne.symm h0)
    let u : EuclideanSpace ℝ (Fin n) := (‖ve‖⁻¹) • ve
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ h0]
    have hmem : ‖Matrix.toEuclideanLin A u‖ ∈ S :=
      ⟨u, by
        have hsq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
        rw [euc_sq] at hsq; simpa [sqNorm, vecDot, sq] using hsq.le, hmul u⟩
    have hsup : ‖Matrix.toEuclideanLin A u‖ ≤ sSup S := le_csSup hbdd hmem
    have hsc : ‖Matrix.toEuclideanLin A u‖ = ‖ve‖⁻¹ * ‖Matrix.toEuclideanLin A ve‖ := by
      simp [u, map_smul, norm_smul]
    rw [hsc] at hsup
    have := mul_le_mul_of_nonneg_left hsup hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ h0, one_mul, mul_comm] at this

private lemma pairing_bdd {m n : ℕ} (X : RMat m n) :
    BddAbove {a : ℝ | ∃ W : RMat m n, ‖W‖ ≤ 1 ∧ a = pairing W X} := by
  refine ⟨∑ i, ∑ j, |X i j|, ?_⟩
  rintro a ⟨W, hW, rfl⟩
  unfold pairing
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hij : |W i j| ≤ 1 := by
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    have h1 := Matrix.l2_opNorm_mulVec W ej
    have hejn : ‖ej‖ = 1 := by simp [ej]
    rw [hejn, mul_one] at h1
    have h2 : |W i j| ≤ ‖Matrix.toEuclideanLin W ej‖ := by
      have hp := PiLp.norm_apply_le (Matrix.toEuclideanLin W ej) i
      have hval : (Matrix.toEuclideanLin W ej) i = W i j := by
        change ∑ k : Fin n, W i k * ej k = W i j
        rw [Finset.sum_eq_single j]
        · simp [ej]
        · intro k _ hk; simp [ej, EuclideanSpace.single, Pi.single_apply, hk]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hval, Real.norm_eq_abs] at hp
      exact hp
    exact le_trans h2 (le_trans h1 hW)
  calc W i j * X i j ≤ |W i j * X i j| := le_abs_self _
    _ = |W i j| * |X i j| := abs_mul _ _
    _ ≤ 1 * |X i j| := mul_le_mul_of_nonneg_right hij (abs_nonneg _)
    _ = |X i j| := one_mul _

private lemma s6_nuc_eq {m n : ℕ} (X : RMat m n) :
    Audit.A10219s6.nuclearNorm X = nuc X := by
  unfold Audit.A10219s6.nuclearNorm nuc
  set S1 : Set ℝ := {t | ∃ Y : RMat m n, Audit.A10219s6.spectralNorm Y ≤ 1 ∧ t = |matInner X Y|}
  set S2 : Set ℝ := {a | ∃ W : RMat m n, ‖W‖ ≤ 1 ∧ a = pairing W X}
  have hcomm : ∀ Y : RMat m n, matInner X Y = pairing Y X := fun Y => by
    unfold matInner pairing
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h0_1 : (0 : ℝ) ∈ S1 := ⟨0, by rw [s6_specNorm_eq, norm_zero]; exact zero_le_one, by simp [matInner]⟩
  have h0_2 : (0 : ℝ) ∈ S2 := ⟨0, by rw [norm_zero]; exact zero_le_one, by simp [pairing]⟩
  have hbdd2 : BddAbove S2 := pairing_bdd X
  have hbdd1 : BddAbove S1 := by
    refine ⟨∑ i, ∑ j, |X i j|, ?_⟩
    rintro t ⟨Y, hY, rfl⟩
    rw [s6_specNorm_eq] at hY
    rw [hcomm Y]
    by_cases hnn : 0 ≤ pairing Y X
    · rw [abs_of_nonneg hnn]
      exact hbdd2.choose_spec |> fun _ => by
        obtain ⟨W, hW, heq⟩ := show ∃ W : RMat m n, ‖W‖ ≤ 1 ∧ pairing Y X = pairing W X from ⟨Y, hY, rfl⟩
        unfold pairing
        have hle := (pairing_bdd X)
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          have hij : |Y i j| ≤ 1 := by
            let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
            have h1 := Matrix.l2_opNorm_mulVec Y ej
            have hejn : ‖ej‖ = 1 := by simp [ej]
            rw [hejn, mul_one] at h1
            have h2 : |Y i j| ≤ ‖Matrix.toEuclideanLin Y ej‖ := by
              have hp := PiLp.norm_apply_le (Matrix.toEuclideanLin Y ej) i
              have hval : (Matrix.toEuclideanLin Y ej) i = Y i j := by
                change ∑ k : Fin n, Y i k * ej k = Y i j
                rw [Finset.sum_eq_single j]
                · simp [ej]
                · intro k _ hk; simp [ej, EuclideanSpace.single, Pi.single_apply, hk]
                · intro hj; exact absurd (Finset.mem_univ j) hj
              rw [hval, Real.norm_eq_abs] at hp; exact hp
            exact le_trans h2 (le_trans h1 hY)
          calc Y i j * X i j ≤ |Y i j * X i j| := le_abs_self _
            _ = |Y i j| * |X i j| := abs_mul _ _
            _ ≤ 1 * |X i j| := mul_le_mul_of_nonneg_right hij (abs_nonneg _)
            _ = |X i j| := one_mul _
    · rw [abs_of_neg (lt_of_not_ge hnn), show -pairing Y X = pairing (-Y) X by simp [pairing]]
      unfold pairing
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        have hij : |(-Y) i j| ≤ 1 := by
          let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
          have h1 := Matrix.l2_opNorm_mulVec (-Y) ej
          have hejn : ‖ej‖ = 1 := by simp [ej]
          rw [hejn, mul_one] at h1
          have h2 : |(-Y) i j| ≤ ‖Matrix.toEuclideanLin (-Y) ej‖ := by
            have hp := PiLp.norm_apply_le (Matrix.toEuclideanLin (-Y) ej) i
            have hval : (Matrix.toEuclideanLin (-Y) ej) i = (-Y) i j := by
              change ∑ k : Fin n, (-Y) i k * ej k = (-Y) i j
              rw [Finset.sum_eq_single j]
              · simp [ej]
              · intro k _ hk; simp [ej, EuclideanSpace.single, Pi.single_apply, hk]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            rw [hval, Real.norm_eq_abs] at hp; exact hp
          exact le_trans h2 (le_trans h1 (by simpa using hY))
        calc (-Y) i j * X i j ≤ |(-Y) i j * X i j| := le_abs_self _
          _ = |(-Y) i j| * |X i j| := abs_mul _ _
          _ ≤ 1 * |X i j| := mul_le_mul_of_nonneg_right hij (abs_nonneg _)
          _ = |X i j| := one_mul _
  apply le_antisymm
  · refine csSup_le ⟨0, h0_1⟩ ?_
    rintro t ⟨Y, hY, rfl⟩; rw [s6_specNorm_eq] at hY; rw [hcomm Y]
    by_cases hnn : 0 ≤ pairing Y X
    · rw [abs_of_nonneg hnn]; exact le_csSup hbdd2 ⟨Y, hY, rfl⟩
    · rw [abs_of_neg (lt_of_not_ge hnn), show -pairing Y X = pairing (-Y) X by simp [pairing]]
      exact le_csSup hbdd2 ⟨-Y, by simpa using hY, rfl⟩
  · refine csSup_le ⟨0, h0_2⟩ ?_
    rintro a ⟨W, hW, rfl⟩
    have hmem : |matInner X W| ∈ S1 := ⟨W, by rw [s6_specNorm_eq]; exact hW, rfl⟩
    rw [← hcomm W]
    exact le_trans (le_abs_self _) (le_csSup hbdd1 hmem)

private lemma frame_iff_orth {m r : ℕ} (U : RMat m r) :
    Audit.A10219.frame U ↔ orthonormalFamily (fun a i => U i a) := by
  constructor
  · intro h k l
    have hkl := congr_fun₂ h k l
    simpa [Matrix.mul_apply, Matrix.transpose_apply, vecDot, Matrix.one_apply] using hkl
  · intro h; ext k l
    have hkl := h k l
    simpa [Matrix.mul_apply, Matrix.transpose_apply, vecDot, Matrix.one_apply] using hkl

private lemma proj_eq_projMat {m r : ℕ} (U : RMat m r) :
    proj U = projMat (fun a i => U i a) := by
  ext i j; simp [proj, projMat, Matrix.mul_apply, Matrix.transpose_apply]

private lemma tangentProj_eq_PT {m n r : ℕ} (U : RMat m r) (V : RMat n r) (X : RMat m n) :
    tangentProj U V X = PT (fun a i => U i a) (fun a j => V j a) X := by
  unfold tangentProj PT matSub matAdd matMul
  ext i j
  simp only [proj_eq_projMat, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]

private lemma perpProj_eq_PTperp {m n r : ℕ} (U : RMat m r) (V : RMat n r) (X : RMat m n) :
    perpProj U V X = PTperp (fun a i => U i a) (fun a j => V j a) X := by
  unfold perpProj PTperp matSub
  ext i j
  simp only [tangentProj_eq_PT, Matrix.sub_apply]

private lemma frame_eq_UVt {m n r : ℕ} (U : RMat m r) (V : RMat n r) :
    U * Vᵀ = Audit.A10219s6.frame (fun a i => U i a) (fun a j => V j a) := by
  ext i j; simp [Audit.A10219s6.frame, Matrix.mul_apply, Matrix.transpose_apply]

private lemma svd_eq_weightedFrame {m n r : ℕ} (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ) :
    singularExpansion U V s = weightedFrame s (fun a i => U i a) (fun a j => V j a) := by
  ext i j
  simp only [singularExpansion, weightedFrame, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma isInT_iff_tangent {m n r : ℕ} (U : RMat m r) (V : RMat n r)
    (hU : Audit.A10219.frame U) (hV : Audit.A10219.frame V) (X : RMat m n) :
    IsInT (fun a i => U i a) (fun a j => V j a) X ↔ tangent U V X := by
  rw [IsInT, ← tangentProj_eq_PT]
  constructor
  · intro h
    refine ⟨Uᵀ * X, (X - U * (Uᵀ * X)) * V, ?_⟩
    have := h.symm
    calc X = tangentProj U V X := this
      _ = U * (Uᵀ * X) + (X - U * (Uᵀ * X)) * V * Vᵀ := by
        unfold tangentProj proj; simp only [Matrix.sub_mul, Matrix.mul_assoc]; abel
  · rintro ⟨B, A, rfl⟩
    unfold tangentProj proj
    have hUU : U * Uᵀ * U = U := by rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    have hVV : Vᵀ * (V * Vᵀ) = Vᵀ := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
    calc U * Uᵀ * (U * B + A * Vᵀ) + (U * B + A * Vᵀ) * (V * Vᵀ) -
            U * Uᵀ * (U * B + A * Vᵀ) * (V * Vᵀ)
        = (U * B + U * Uᵀ * (A * Vᵀ)) + (U * B * (V * Vᵀ) + A * Vᵀ) -
            (U * B * (V * Vᵀ) + U * Uᵀ * (A * Vᵀ)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hUU]
            simp only [Matrix.mul_assoc, hVV]
      _ = U * B + A * Vᵀ := by abel

private lemma rank_of_svd {m n r : ℕ} (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ)
    (hU : Audit.A10219.frame U) (hV : Audit.A10219.frame V) (hs : ∀ a, 0 < s a) :
    matrixRank (singularExpansion U V s) = r := by
  set X := singularExpansion U V s
  unfold matrixRank
  let W := Submodule.span ℝ (Set.range fun i : Fin m => fun j : Fin n => X i j)
  have hW_eq : W = LinearMap.range V.mulVecLin := by
    ext y; constructor
    · intro hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        refine ⟨fun a => U i a * s a, ?_⟩
        funext j
        simp only [X, singularExpansion, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · exact ⟨0, by simp⟩
      · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, map_add _ _ _⟩
      · rintro c _ _ ⟨c₁, rfl⟩; exact ⟨c • c₁, map_smul _ _ _⟩
    · rintro ⟨c, rfl⟩
      have hrows : ∀ a : Fin r, (fun j : Fin n => V j a) ∈ W := fun a => by
        have hcomb : (fun j : Fin n => V j a) =
            (s a)⁻¹ • ∑ i : Fin m, U i a • (fun j : Fin n => X i j) := by
          funext j
          simp only [X, singularExpansion, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
            Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hsum : ∑ i : Fin m, U i a * ∑ b : Fin r, U i b * s b * V j b =
              ∑ b : Fin r, (Uᵀ * U) a b * s b * V j b := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [hsum, show Uᵀ * U = 1 from hU]
          have : ∑ b : Fin r, (1 : Matrix (Fin r) (Fin r) ℝ) a b * s b * V j b = s a * V j a := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          rw [this]; field_simp [(hs a).ne']
        rw [hcomb]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      have : V.mulVecLin c = ∑ a : Fin r, c a • (fun j : Fin n => V j a) := by
        funext j; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [this]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hrows a)
  change Module.finrank ℝ W = r
  rw [hW_eq]
  have hinj : Function.Injective V.mulVecLin := fun x y hxy => by
    have : (Vᵀ * V).mulVec x = (Vᵀ * V).mulVec y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact congr_arg Vᵀ.mulVec hxy
    simpa [show Vᵀ * V = 1 from hV] using this
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

private lemma agrees_iff_samp {m n : ℕ} (S : Edges m n) (X M : RMat m n) :
    agrees S X M ↔ sampling S X = sampling S M := by
  constructor
  · intro h; funext ⟨⟨i, j⟩, hij⟩; exact h i j hij
  · intro h i j hij; exact congr_fun h ⟨(i, j), hij⟩

theorem solution : Audit.A10219.claim_6 ↔ Audit.A10219s6.claim_1 := by
  constructor
  · intro h n1 n2 r Ω M X0 sigma u v hu hv hpos hX0 hrank hagree ⟨lam, hpt, hlt⟩ hinj
    by_cases hr0 : r = 0
    · subst hr0
      have hX0z : X0 = 0 := by ext i j; simp [hX0, weightedFrame]
      refine ⟨hagree, fun X _ => ?_, fun X _ hnuc => ?_⟩
      · rw [s6_nuc_eq, s6_nuc_eq, hX0z]
        have h0 : nuc (0 : RMat n1 n2) = 0 := by
          unfold nuc; simp only [pairing, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
          have : {a : ℝ | ∃ W : RMat n1 n2, ‖W‖ ≤ 1 ∧ a = 0} = {0} := by
            ext a; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            exact ⟨fun ⟨_, _, ha⟩ => ha, fun ha => ⟨0, by simp, ha⟩⟩
          rw [this, csSup_singleton]
        rw [h0]
        exact le_csSup (pairing_bdd X) ⟨0, by simp, by simp [pairing]⟩
      · rw [s6_nuc_eq, s6_nuc_eq, hX0z] at hnuc
        have h0 : nuc (0 : RMat n1 n2) = 0 := by
          unfold nuc; simp only [pairing, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
          have : {a : ℝ | ∃ W : RMat n1 n2, ‖W‖ ≤ 1 ∧ a = 0} = {0} := by
            ext a; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            exact ⟨fun ⟨_, _, ha⟩ => ha, fun ha => ⟨0, by simp, ha⟩⟩
          rw [this, csSup_singleton]
        rw [h0] at hnuc
        ext i j
        have hbdd := pairing_bdd X
        have hval : ∀ sgn : ℝ, |sgn| = 1 → sgn * X i j ≤ 0 := fun sgn hsgn => by
          let W : RMat n1 n2 := Matrix.of fun a b => if a = i ∧ b = j then sgn else 0
          have hW : ‖W‖ ≤ 1 := by
            rw [Matrix.l2_opNorm_def]
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
            rw [one_mul]
            have hsq : ‖Matrix.toEuclideanLin W x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
              rw [euc_sq, euc_sq]
              have hl : ∑ a : Fin n1, (Matrix.toEuclideanLin W x a) ^ 2 = (x j) ^ 2 := by
                rw [Finset.sum_eq_single i]
                · change (∑ b : Fin n2, W i b * x b) ^ 2 = (x j) ^ 2
                  rw [Finset.sum_eq_single j]
                  · simp only [W, Matrix.of_apply, and_self, ↓reduceIte, mul_pow]
                    rw [show sgn ^ 2 = 1 by rw [← sq_abs, hsgn, one_pow], one_mul]
                  · intro b _ hb; simp [W, hb]
                  · intro hj; exact absurd (Finset.mem_univ j) hj
                · intro a _ ha
                  change (∑ b : Fin n2, W a b * x b) ^ 2 = 0
                  simp [W, ha]
                · intro hi; exact absurd (Finset.mem_univ i) hi
              rw [hl]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
            exact le_of_sq_le_sq hsq (norm_nonneg x)
          have hp : pairing W X = sgn * X i j := by
            unfold pairing
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j]
              · simp [W]
              · intro b _ hb; simp [W, hb]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            · intro a _ ha; simp [W, ha]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          exact hp ▸ (hnuc ▸ le_csSup hbdd ⟨W, hW, rfl⟩)
        have h1 := hval 1 (by norm_num)
        have h2 := hval (-1) (by norm_num)
        rw [hX0z]; change X i j = 0; linarith
    · have hr : 0 < r := Nat.pos_of_ne_zero hr0
      let U : RMat n1 r := Matrix.of fun i a => u a i
      let V : RMat n2 r := Matrix.of fun j a => v a j
      have hU : Audit.A10219.frame U := (frame_iff_orth U).mpr hu
      have hV : Audit.A10219.frame V := (frame_iff_orth V).mpr hv
      have hrm : r ≤ n1 := by
        have hinjU : Function.Injective U.mulVecLin := fun x y hxy => by
          have : (Uᵀ * U).mulVec x = (Uᵀ * U).mulVec y := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact congr_arg Uᵀ.mulVec hxy
          simpa [show Uᵀ * U = 1 from hU] using this
        simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinjU
      have hrn : r ≤ n2 := by
        have hinjV : Function.Injective V.mulVecLin := fun x y hxy => by
          have : (Vᵀ * V).mulVec x = (Vᵀ * V).mulVec y := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact congr_arg Vᵀ.mulVec hxy
          simpa [show Vᵀ * V = 1 from hV] using this
        simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinjV
      have hsvd : thinSVD X0 U V sigma := ⟨hU, hV, fun a => (hpos a).le, by rw [svd_eq_weightedFrame]; exact hX0⟩
      let Y : RMat n1 n2 := samplingAdjoint Ω lam
      have hYsupp : supported Ω Y := fun i j hij => by simp [Y, samplingAdjoint, hij]
      have hYt : tangentProj U V Y = U * Vᵀ := by rw [tangentProj_eq_PT, frame_eq_UVt]; exact hpt
      have hYp : ‖perpProj U V Y‖ < 1 := by rw [← s6_specNorm_eq, perpProj_eq_PTperp]; exact hlt
      have hrec := h n1 n2 r U V sigma Ω M X0 hr hrm hrn hsvd hpos
        ((agrees_iff_samp Ω X0 M).mpr hagree) ⟨Y, hYsupp, hYt, hYp⟩
        (fun H hH hH0 => hinj H ((isInT_iff_tangent U V hU hV H).mpr hH)
          ((agrees_iff_samp Ω H 0).mp hH0))
      refine ⟨hagree, fun X hX => ?_, fun X hX hnuc => ?_⟩
      · by_contra hlt'
        push Not at hlt'
        rw [s6_nuc_eq, s6_nuc_eq] at hlt'
        have := hrec X ((agrees_iff_samp Ω X X0).mpr (hX.trans hagree.symm)) hlt'.le
        rw [this] at hlt'; exact lt_irrefl _ hlt'
      · rw [s6_nuc_eq, s6_nuc_eq] at hnuc
        exact hrec X ((agrees_iff_samp Ω X X0).mpr (hX.trans hagree.symm)) hnuc.le
  · intro h m n r U V s S M X hr hrm hrn hsvd hpos hagree ⟨Y, hYsupp, hYt, hYp⟩ hinj Y' hY' hnuc
    have hU := hsvd.1; have hV := hsvd.2.1
    let lam : {p : Fin m × Fin n // p ∈ S} → ℝ := fun p => Y p.1.1 p.1.2
    have hYeq : Y = samplingAdjoint S lam := by
      ext i j; by_cases hij : (i, j) ∈ S
      · simp [samplingAdjoint, hij, lam]
      · simp [samplingAdjoint, hij, hYsupp i j hij]
    have huniq := h m n r S M X s (fun a i => U i a) (fun a j => V j a)
      ((frame_iff_orth U).mp hU) ((frame_iff_orth V).mp hV) hpos
      (by rw [← svd_eq_weightedFrame]; exact hsvd.2.2.2)
      (by rw [hsvd.2.2.2]; exact rank_of_svd U V s hU hV hpos)
      ((agrees_iff_samp S X M).mp hagree)
      ⟨lam, by rw [← hYeq, ← tangentProj_eq_PT, ← frame_eq_UVt]; exact hYt,
            by rw [← hYeq, ← perpProj_eq_PTperp, s6_specNorm_eq]; exact hYp⟩
      (fun H hH hH0 => hinj H ((isInT_iff_tangent U V hU hV H).mp hH)
        ((agrees_iff_samp S H 0).mpr hH0))
    have hY'M : sampling S Y' = sampling S M :=
      ((agrees_iff_samp S Y' X).mp hY').trans ((agrees_iff_samp S X M).mp hagree)
    have hle : nuc X ≤ nuc Y' := by
      rw [← s6_nuc_eq, ← s6_nuc_eq]
      exact huniq.2.1 Y' hY'M
    exact huniq.2.2 Y' hY'M (by rw [s6_nuc_eq, s6_nuc_eq]; exact le_antisymm hnuc hle)

end Sub.S10219s6
