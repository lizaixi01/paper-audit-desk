import Mathlib
import Audit.A10219
import Audit.A10219s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s2

open Finset Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace BigOperators

private noncomputable def matToLin {n1 n2 : ℕ} (M : Matrix (Fin n1) (Fin n2) ℝ) :
    EuclideanSpace ℝ (Fin n2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n1) :=
  Audit.A10219s2.matToLin M

private lemma matToLin_apply {n1 n2 : ℕ} (M : Matrix (Fin n1) (Fin n2) ℝ)
    (x : EuclideanSpace ℝ (Fin n2)) (i : Fin n1) :
    matToLin M x i = ∑ j : Fin n2, M i j * x j := rfl

private lemma matToLin_mul {n1 n2 n3 : ℕ} (A : Matrix (Fin n1) (Fin n2) ℝ)
    (B : Matrix (Fin n2) (Fin n3) ℝ) :
    matToLin (A * B) = (matToLin A).comp (matToLin B) := by
  ext x i
  simp only [LinearMap.comp_apply, matToLin_apply, Matrix.mul_apply]
  calc ∑ j : Fin n3, (∑ k : Fin n2, A i k * B k j) * x j
      = ∑ j : Fin n3, ∑ k : Fin n2, A i k * (B k j * x j) :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = ∑ k : Fin n2, ∑ j : Fin n3, A i k * (B k j * x j) := Finset.sum_comm
    _ = ∑ k : Fin n2, A i k * ∑ j : Fin n3, B k j * x j :=
        Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm

private lemma inner_matToLin {n1 n2 : ℕ} (M : Matrix (Fin n1) (Fin n2) ℝ)
    (x : EuclideanSpace ℝ (Fin n1)) (y : EuclideanSpace ℝ (Fin n2)) :
    ⟪x, matToLin M y⟫ = ⟪matToLin Mᵀ x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    matToLin_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma inner_matToLin_left {n1 n2 : ℕ} (M : Matrix (Fin n1) (Fin n2) ℝ)
    (x : EuclideanSpace ℝ (Fin n2)) (y : EuclideanSpace ℝ (Fin n1)) :
    ⟪matToLin M x, y⟫ = ⟪x, matToLin Mᵀ y⟫ := by
  rw [real_inner_comm, inner_matToLin, real_inner_comm]

private lemma l2_opNorm_le_iff {n1 n2 : ℕ} (W : Matrix (Fin n1) (Fin n2) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ‖W‖ ≤ c ↔ ∀ x : EuclideanSpace ℝ (Fin n2), ‖matToLin W x‖ ≤ c * ‖x‖ := by
  rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hc]
  rfl

private lemma pairing_eq_sum_inner {n1 n2 : ℕ} (W X : Matrix (Fin n1) (Fin n2) ℝ)
    (b : OrthonormalBasis (Fin n2) ℝ (EuclideanSpace ℝ (Fin n2))) :
    Audit.A10219.pairing W X = ∑ k : Fin n2, ⟪matToLin W (b k), matToLin X (b k)⟫ := by
  have hparseval : ∀ j j' : Fin n2,
      ∑ k : Fin n2, b k j * b k j' = if j = j' then 1 else 0 := by
    intro j j'
    have h := b.sum_inner_mul_inner (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j' (1 : ℝ))
    have h1 : ∀ k : Fin n2,
        ⟪EuclideanSpace.single j (1 : ℝ), b k⟫ * ⟪b k, EuclideanSpace.single j' (1 : ℝ)⟫ =
        b k j * b k j' := fun k => by
      simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    simp_rw [h1] at h
    rw [h]
    simp [EuclideanSpace.inner_single_left]
  symm
  calc ∑ k : Fin n2, ⟪matToLin W (b k), matToLin X (b k)⟫
      = ∑ k : Fin n2, ∑ i : Fin n1, (∑ j : Fin n2, W i j * b k j) * (∑ j' : Fin n2, X i j' * b k j') := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, matToLin_apply]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = ∑ i : Fin n1, ∑ j : Fin n2, ∑ j' : Fin n2, W i j * X i j' * ∑ k : Fin n2, b k j * b k j' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => ?_
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = Audit.A10219.pairing W X := by
        unfold Audit.A10219.pairing
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp_rw [hparseval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private lemma gram_isHermitian {n1 n2 : ℕ} (X : Matrix (Fin n1) (Fin n2) ℝ) :
    (Xᵀ * X).IsHermitian := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

private lemma gram_eigenvalue_nonneg {n1 n2 : ℕ} (X : Matrix (Fin n1) (Fin n2) ℝ)
    (k : Fin n2) : 0 ≤ (gram_isHermitian X).eigenvalues k := by
  set hH := gram_isHermitian X
  set v := hH.eigenvectorBasis k
  have h1 : ⟪v, matToLin (Xᵀ * X) v⟫ = hH.eigenvalues k := by
    have heig := hH.mulVec_eigenvectorBasis k
    have : matToLin (Xᵀ * X) v = hH.eigenvalues k • v := by
      ext i; exact congrFun heig i
    rw [this, inner_smul_right, real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 k]
    ring
  rw [← h1, matToLin_mul, LinearMap.comp_apply, inner_matToLin,
    Matrix.transpose_transpose, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

private lemma nuc_eq_nuclearNorm {n1 n2 : ℕ} (X : Matrix (Fin n1) (Fin n2) ℝ) :
    Audit.A10219.nuc X = Audit.A10219s2.nuclearNorm X := by
  set hH := gram_isHermitian X
  set b := hH.eigenvectorBasis
  set σ : Fin n2 → ℝ := fun k => Real.sqrt (hH.eigenvalues k)
  have hσ_nn : ∀ k, 0 ≤ σ k := fun k => Real.sqrt_nonneg _
  have hnn_eq : Audit.A10219s2.nuclearNorm X = ∑ k : Fin n2, σ k := rfl
  rw [hnn_eq]
  have hX_inner : ∀ k l : Fin n2,
      ⟪matToLin X (b k), matToLin X (b l)⟫ = if k = l then hH.eigenvalues k else 0 := by
    intro k l
    have heig := hH.mulVec_eigenvectorBasis l
    have hl : matToLin (Xᵀ * X) (b l) = hH.eigenvalues l • b l := by
      ext i; exact congrFun heig i
    rw [inner_matToLin_left, ← LinearMap.comp_apply, ← matToLin_mul, hl, real_inner_smul_right]
    have hor := orthonormal_iff_ite.mp b.orthonormal k l
    by_cases hkl : k = l
    · subst l; simp [hor]
    · simp [hkl, hor]
  have hX_norm : ∀ k, ‖matToLin X (b k)‖ = σ k := fun k => by
    have hsq : ‖matToLin X (b k)‖ ^ 2 = hH.eigenvalues k := by
      rw [← real_inner_self_eq_norm_sq, hX_inner k k, if_pos rfl]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  let u : Fin n2 → EuclideanSpace ℝ (Fin n1) := fun k =>
    if σ k = 0 then 0 else (σ k)⁻¹ • matToLin X (b k)
  have hu_inner : ∀ k l, ⟪u k, u l⟫ = if k = l then (if σ k = 0 then 0 else 1) else 0 := by
    intro k l
    dsimp only [u]
    by_cases hkl : k = l
    · subst l
      by_cases hk : σ k = 0
      · simp [hk]
      · simp only [hk, ite_false, ite_true, real_inner_smul_left, real_inner_smul_right, hX_inner k k]
        have hsq : σ k ^ 2 = hH.eigenvalues k := Real.sq_sqrt (gram_eigenvalue_nonneg X k)
        field_simp [hk]; exact hsq.symm
    · by_cases hk : σ k = 0
      · simp [hk, hkl]
      · by_cases hl : σ l = 0
        · simp [hl, hkl]
        · simp [hk, hl, hkl, inner_smul_left, inner_smul_right, hX_inner k l]
  have hu_norm_le : ∀ k, ‖u k‖ ≤ 1 := fun k => by
    have hsq : ‖u k‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, hu_inner k k, if_pos rfl]
      split_ifs <;> norm_num
    nlinarith [norm_nonneg (u k)]
  have hX_eq_u : ∀ k, matToLin X (b k) = σ k • u k := fun k => by
    dsimp only [u]
    by_cases hk : σ k = 0
    · simp only [hk, if_true, zero_smul]
      exact norm_eq_zero.mp (by rw [hX_norm k, hk])
    · simp [hk, smul_smul, mul_inv_cancel₀ hk]
  apply IsGreatest.csSup_eq
  constructor
  · -- Attainment: build W0 mapping b k ↦ u k
    let W0 : Matrix (Fin n1) (Fin n2) ℝ :=
      Matrix.of fun i j => ∑ k : Fin n2, u k i * b k j
    have hW0_apply : ∀ k, matToLin W0 (b k) = u k := fun k => by
      ext i
      rw [matToLin_apply]
      calc ∑ j : Fin n2, (∑ l : Fin n2, u l i * b l j) * b k j
          = ∑ l : Fin n2, u l i * ∑ j : Fin n2, b l j * b k j := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ l : Fin n2, u l i * ⟪b l, b k⟫ := by
            refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        _ = u k i := by
            have hor : ∀ l, ⟪b l, b k⟫ = if l = k then 1 else 0 := fun l =>
              orthonormal_iff_ite.mp b.orthonormal l k
            simp_rw [hor, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine ⟨W0, (l2_opNorm_le_iff W0 zero_le_one).mpr fun x => ?_, ?_⟩
    · rw [one_mul]
      have hx : x = ∑ k : Fin n2, ⟪b k, x⟫ • b k := (b.sum_repr' x).symm
      have hWx : matToLin W0 x = ∑ k : Fin n2, ⟪b k, x⟫ • u k := by
        conv_lhs => rw [hx]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [map_smul, hW0_apply]
      have hsq : ‖matToLin W0 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hWx, ← real_inner_self_eq_norm_sq, sum_inner]
        calc ∑ k : Fin n2, ⟪⟪b k, x⟫ • u k, ∑ l : Fin n2, ⟪b l, x⟫ • u l⟫
            = ∑ k : Fin n2, ∑ l : Fin n2, ⟪b k, x⟫ * ⟪b l, x⟫ * ⟪u k, u l⟫ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [inner_sum]
              exact Finset.sum_congr rfl fun l _ => by
                rw [real_inner_smul_left, real_inner_smul_right]; ring
          _ = ∑ k : Fin n2, ⟪b k, x⟫ ^ 2 * (if σ k = 0 then 0 else 1) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp_rw [hu_inner k, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
              ring
          _ ≤ ∑ k : Fin n2, ⟪b k, x⟫ ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              split_ifs <;> nlinarith [sq_nonneg ⟪b k, x⟫]
          _ = ‖x‖ ^ 2 := by
              have hp := b.sum_sq_norm_inner_right x
              simpa [Real.norm_eq_abs, sq_abs] using hp
      nlinarith [norm_nonneg (matToLin W0 x), norm_nonneg x]
    · rw [pairing_eq_sum_inner W0 X b]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hW0_apply, hX_eq_u, inner_smul_right, hu_inner k k, if_pos rfl]
      by_cases hk : σ k = 0 <;> simp [hk]
  · -- Upper bound
    rintro a ⟨W, hW, rfl⟩
    rw [pairing_eq_sum_inner W X b]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hX_eq_u, inner_smul_right]
    have hcs : ⟪matToLin W (b k), u k⟫ ≤ 1 := by
      calc ⟪matToLin W (b k), u k⟫
          ≤ ‖matToLin W (b k)‖ * ‖u k‖ := real_inner_le_norm _ _
        _ ≤ (1 * ‖b k‖) * 1 := by
            refine mul_le_mul ((l2_opNorm_le_iff W zero_le_one).mp hW (b k))
              (hu_norm_le k) (norm_nonneg _) (by positivity)
        _ = 1 := by rw [b.orthonormal.1 k]; ring
    nlinarith [hσ_nn k]

private lemma nuclearNorm_eq_zero_iff {n1 n2 : ℕ} (X : Matrix (Fin n1) (Fin n2) ℝ) :
    Audit.A10219s2.nuclearNorm X = 0 ↔ X = 0 := by
  constructor
  · intro h0
    set hH := gram_isHermitian X
    have hsum : ∑ k : Fin n2, Real.sqrt (hH.eigenvalues k) = 0 := h0
    have hall : ∀ k : Fin n2, hH.eigenvalues k = 0 := fun k => by
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Real.sqrt_nonneg _).mp hsum k (Finset.mem_univ k)
      have hnn := gram_eigenvalue_nonneg X k
      nlinarith [Real.sq_sqrt hnn]
    have hXv : ∀ k : Fin n2, matToLin X (hH.eigenvectorBasis k) = 0 := fun k => by
      have heig := hH.mulVec_eigenvectorBasis k
      have hl : matToLin (Xᵀ * X) (hH.eigenvectorBasis k) = 0 := by
        ext i; rw [show matToLin (Xᵀ * X) (hH.eigenvectorBasis k) i = ((Xᵀ * X).mulVec (hH.eigenvectorBasis k)) i from rfl,
          heig, hall k]; simp
      have hsq : ‖matToLin X (hH.eigenvectorBasis k)‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_matToLin_left, ← LinearMap.comp_apply,
          ← matToLin_mul, hl, inner_zero_right]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (matToLin X (hH.eigenvectorBasis k))])
    ext i j
    have hlin : matToLin X (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      rw [← hH.eigenvectorBasis.sum_repr' (EuclideanSpace.single j (1 : ℝ)), map_sum]
      exact Finset.sum_eq_zero fun k _ => by rw [map_smul, hXv k, smul_zero]
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n1) => v i) hlin
    simpa [matToLin_apply, PiLp.single_apply] using this
  · rintro rfl
    unfold Audit.A10219s2.nuclearNorm
    refine Finset.sum_eq_zero fun k _ => ?_
    set hH0 := gram_isHermitian (0 : Matrix (Fin n1) (Fin n2) ℝ)
    have heig : hH0.eigenvalues k = 0 := by
      have h := hH0.mulVec_eigenvectorBasis k
      have h0_eq : hH0.eigenvalues k • (hH0.eigenvectorBasis k).ofLp = 0 :=
        h.symm.trans (by simp [Matrix.mulVec, dotProduct])
      have hv : (hH0.eigenvectorBasis k).ofLp ≠ 0 := by
        intro he
        have hn := hH0.eigenvectorBasis.orthonormal.1 k
        have h0 : hH0.eigenvectorBasis k = 0 := by ext i; exact congrFun he i
        rw [h0, norm_zero] at hn; norm_num at hn
      exact (smul_eq_zero.mp h0_eq).resolve_right hv
    change Real.sqrt (hH0.eigenvalues k) = 0
    rw [heig, Real.sqrt_zero]

private lemma range_svd_eq {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hV : Vᵀ * V = 1) (hs : ∀ k, 0 < s k) :
    LinearMap.range (matToLin (U * Matrix.diagonal s * Vᵀ)) = LinearMap.range (matToLin U) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨matToLin (Matrix.diagonal s * Vᵀ) x, by rw [← LinearMap.comp_apply, ← matToLin_mul, Matrix.mul_assoc]⟩
  · rintro ⟨z, rfl⟩
    refine ⟨matToLin (V * Matrix.diagonal (fun k => (s k)⁻¹)) z, ?_⟩
    rw [← LinearMap.comp_apply, ← matToLin_mul]
    congr 2
    have hd : Matrix.diagonal s * Matrix.diagonal (fun k => (s k)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext k j
      by_cases hkj : k = j
      · subst j; simp [(hs k).ne']
      · simp [hkj]
    calc U * Matrix.diagonal s * Vᵀ * (V * Matrix.diagonal (fun k => (s k)⁻¹))
        = U * (Matrix.diagonal s * ((Vᵀ * V) * Matrix.diagonal (fun k => (s k)⁻¹))) := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal s * Matrix.diagonal (fun k => (s k)⁻¹)) := by rw [hV, Matrix.one_mul]
      _ = U := by rw [hd, Matrix.mul_one]

private lemma frame_isometry {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (x : EuclideanSpace ℝ (Fin r)) : ‖matToLin U x‖ = ‖x‖ := by
  have hsq : ‖matToLin U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_matToLin,
      ← LinearMap.comp_apply, ← matToLin_mul, hU]
    rw [show matToLin (1 : Matrix (Fin r) (Fin r) ℝ) x = x from by
      ext i; simp [matToLin_apply, Matrix.one_apply]]
  nlinarith [norm_nonneg (matToLin U x), norm_nonneg x]

private lemma frame_finrank {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) (hU : Uᵀ * U = 1) :
    Module.finrank ℝ (LinearMap.range (matToLin U)) = r := by
  have hinj : Function.Injective (matToLin U) := fun x y hxy => by
    have h0 : matToLin U (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hn := frame_isometry U hU (x - y)
    rw [h0, norm_zero] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]

private lemma frame_orthProj {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (x : EuclideanSpace ℝ (Fin m)) :
    let W := LinearMap.range (matToLin U)
    letI : CompleteSpace W := FiniteDimensional.complete ℝ W
    (W.orthogonalProjection x : EuclideanSpace ℝ (Fin m)) = matToLin (U * Uᵀ) x := by
  let W := LinearMap.range (matToLin U)
  letI : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hmem : matToLin (U * Uᵀ) x ∈ W :=
    ⟨matToLin Uᵀ x, by rw [← LinearMap.comp_apply, ← matToLin_mul]⟩
  have hperp : x - matToLin (U * Uᵀ) x ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, rfl⟩
    rw [inner_sub_right, inner_matToLin_left U y (matToLin (U * Uᵀ) x),
      ← LinearMap.comp_apply, ← matToLin_mul,
      show Uᵀ * (U * Uᵀ) = Uᵀ by rw [← Matrix.mul_assoc, hU, Matrix.one_mul],
      inner_matToLin_left U y x, sub_self]
  have hres : W.starProjection x = matToLin (U * Uᵀ) x :=
    W.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw => by
      rw [real_inner_comm]; exact hperp w hw
  exact hres

private lemma subspaceCoherence_frame {m r : ℕ} [NeZero m]
    (U : Matrix (Fin m) (Fin r) ℝ) (hU : Uᵀ * U = 1) :
    Audit.A10219s2.subspaceCoherence m (LinearMap.range (matToLin U)) =
    ((m : ℝ) / (r : ℝ)) * Finset.univ.sup' Finset.univ_nonempty (fun i => Audit.A10219.rowE U i) := by
  unfold Audit.A10219s2.subspaceCoherence
  dsimp only
  rw [frame_finrank U hU]
  congr 1
  have hpt : ∀ i : Fin m,
      ‖((LinearMap.range (matToLin U)).orthogonalProjection (EuclideanSpace.single i (1 : ℝ)) :
        EuclideanSpace ℝ (Fin m))‖ ^ 2 = Audit.A10219.rowE U i := fun i => by
    rw [frame_orthProj U hU, matToLin_mul, LinearMap.comp_apply, frame_isometry U hU,
      EuclideanSpace.norm_sq_eq]
    unfold Audit.A10219.rowE
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [matToLin_apply, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
  convert congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext hpt) using 1

private lemma coherence_le_iff_rowE {m r : ℕ} [NeZero m] (hr : 0 < r)
    (U : Matrix (Fin m) (Fin r) ℝ) (hU : Uᵀ * U = 1) (u : ℝ) :
    Audit.A10219s2.subspaceCoherence m (LinearMap.range (matToLin U)) ≤ u ↔
    ∀ i : Fin m, Audit.A10219.rowE U i ≤ u * (r : ℝ) / (m : ℝ) := by
  rw [subspaceCoherence_frame U hU]
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hrr : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  constructor
  · intro h i
    have hsup := Finset.le_sup' (fun i => Audit.A10219.rowE U i) (Finset.mem_univ i)
    have h1 : (m : ℝ) / (r : ℝ) * Audit.A10219.rowE U i ≤ u :=
      (mul_le_mul_of_nonneg_left hsup (by positivity)).trans h
    rw [le_div_iff₀ hm]
    rw [div_mul_eq_mul_div, div_le_iff₀ hrr] at h1
    linarith
  · intro h
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i => Audit.A10219.rowE U i) ≤
        u * (r : ℝ) / (m : ℝ) := Finset.sup'_le _ _ fun i _ => h i
    calc (m : ℝ) / (r : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun i => Audit.A10219.rowE U i)
        ≤ (m : ℝ) / (r : ℝ) * (u * (r : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = u := by field_simp [hm.ne', hrr.ne']

private lemma aOne_implies_one_le {m n r : ℕ} (hr : 0 < r)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {v : ℝ} (hv : 0 < v)
    (h1 : Audit.A10219.aOne U V v) : 1 ≤ v := by
  have hfrob : ∑ i : Fin m, ∑ j : Fin n, ((U * Vᵀ) i j) ^ 2 = (r : ℝ) := by
    have htr : Matrix.trace ((U * Vᵀ)ᵀ * (U * Vᵀ)) = (r : ℝ) := by
      calc Matrix.trace ((U * Vᵀ)ᵀ * (U * Vᵀ))
          = Matrix.trace (V * ((Uᵀ * U) * Vᵀ)) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Matrix.trace (V * Vᵀ) := by rw [hU, Matrix.one_mul]
        _ = Matrix.trace (Vᵀ * V) := Matrix.trace_mul_comm V Vᵀ
        _ = Matrix.trace (1 : Matrix (Fin r) (Fin r) ℝ) := by rw [hV]
        _ = (r : ℝ) := by simp
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
  have hle : ∑ i : Fin m, ∑ j : Fin n, ((U * Vᵀ) i j) ^ 2 ≤ v ^ 2 * (r : ℝ) := by
    have hm : 0 < m := by
      by_contra hm0; push_neg at hm0; interval_cases m
      have := hU
      have h0 : (Uᵀ * U) ⟨0, hr⟩ ⟨0, hr⟩ = 0 := by simp [Matrix.mul_apply]
      rw [this] at h0; simp at h0
    have hn : 0 < n := by
      by_contra hn0; push_neg at hn0; interval_cases n
      have := hV
      have h0 : (Vᵀ * V) ⟨0, hr⟩ ⟨0, hr⟩ = 0 := by simp [Matrix.mul_apply]
      rw [this] at h0; simp at h0
    have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) := by positivity
    calc ∑ i : Fin m, ∑ j : Fin n, ((U * Vᵀ) i j) ^ 2
        ≤ ∑ _i : Fin m, ∑ _j : Fin n, v ^ 2 * ((r : ℝ) / ((m : ℝ) * (n : ℝ))) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hij := h1 i j
          have hsq : ((U * Vᵀ) i j) ^ 2 ≤ (v * Real.sqrt ((r : ℝ) / ((m : ℝ) * (n : ℝ)))) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hij 2
          rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
          exact hsq
      _ = v ^ 2 * (r : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hmn.ne']
  have hrr : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hvsq : 1 ≤ v ^ 2 := by nlinarith
  nlinarith [sq_nonneg (v - 1)]

private lemma subsetPr_eq_uniformRecoveryProb {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Audit.A10219.subsetPr m n k (fun S => Audit.A10219.recovered S X) =
    Audit.A10219s2.uniformRecoveryProb k X := by
  unfold Audit.A10219.subsetPr Audit.A10219s2.uniformRecoveryProb
  congr 1
  · congr 1
    apply congrArg Nat.cast
    apply congrArg Finset.card
    ext Om
    simp only [Finset.mem_filter]
    refine and_congr Iff.rfl (forall_congr' fun Y => ?_)
    simp only [Audit.A10219.agrees, nuc_eq_nuclearNorm]
    constructor
    · intro h h1 h2; exact h (fun i j hij => h1 (i, j) hij) h2
    · intro h h1 h2; exact h (fun p hp => h1 p.1 p.2 hp) h2
  · simp [Finset.card_powersetCard, Fintype.card_prod, Fintype.card_fin]

private lemma svd_iff_frame {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (sigma : Fin r → ℝ) (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ) :
    Audit.A10219s2.IsMatrixSVD M sigma u v ↔
    (∀ k, 0 < sigma k) ∧
    Audit.A10219.frame (Matrix.of fun i k => u k i) ∧
    Audit.A10219.frame (Matrix.of fun j k => v k j) ∧
    M = Audit.A10219.singularExpansion (Matrix.of fun i k => u k i) (Matrix.of fun j k => v k j) sigma := by
  unfold Audit.A10219s2.IsMatrixSVD Audit.A10219.frame Audit.A10219.singularExpansion
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · constructor
    · intro h; ext k l; simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using h k l
    · intro h k l; simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using congrFun (congrFun h k) l
  · constructor
    · intro h; ext k l; simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using h k l
    · intro h k l; simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using congrFun (congrFun h k) l
  · constructor
    · intro h; ext i j
      rw [h]; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      exact Finset.sum_congr rfl fun k _ => by ring
    · intro h; ext i j
      rw [h]; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      exact Finset.sum_congr rfl fun k _ => by ring

theorem solution : Audit.A10219.claim_2 ↔ Audit.A10219s2.claim_1 := by
  constructor
  · rintro ⟨C, c, hC, hc, h⟩
    refine ⟨C, c, hC, hc, fun m n r k _ _ M mu0 mu1 beta hrank hk hmu0 hmu1 hbeta hsvd => ?_⟩
    by_cases hr : r = 0
    · classical
      subst hr
      have hM0 : M = 0 := by
        obtain ⟨sigma, u, v, hsvd', _, _⟩ := hsvd
        rw [hsvd'.2.2.2]; simp
      subst hM0
      have hprob : Audit.A10219s2.uniformRecoveryProb k (0 : Matrix (Fin m) (Fin n) ℝ) = 1 := by
        unfold Audit.A10219s2.uniformRecoveryProb
        have hall : ∀ Om ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m × Fin n)),
            ∀ X : Matrix (Fin m) (Fin n) ℝ,
              (∀ p ∈ Om, X p.1 p.2 = (0 : Matrix (Fin m) (Fin n) ℝ) p.1 p.2) →
              Audit.A10219s2.nuclearNorm X ≤ Audit.A10219s2.nuclearNorm (0 : Matrix (Fin m) (Fin n) ℝ) →
              X = 0 := fun Om _ X _ hle => by
          rw [(nuclearNorm_eq_zero_iff (0 : Matrix (Fin m) (Fin n) ℝ)).mpr rfl] at hle
          have hnn : 0 ≤ Audit.A10219s2.nuclearNorm X := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
          exact (nuclearNorm_eq_zero_iff X).mp (le_antisymm hle hnn)
        have hpos : 0 < (Finset.powersetCard k (Finset.univ : Finset (Fin m × Fin n))).card := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          exact Nat.choose_pos hk
        dsimp only
        rw [Finset.filter_true_of_mem hall]
        exact div_self (by positivity)
      have hnn_pos : (0 : ℝ) < max (m : ℝ) (n : ℝ) := lt_of_lt_of_le (Nat.cast_pos.mpr (NeZero.pos m)) (le_max_left _ _)
      have hpow_pos : (0 : ℝ) < (max (m : ℝ) (n : ℝ)) ^ (-beta) := Real.rpow_pos_of_pos hnn_pos _
      rw [hprob]
      exact ⟨fun _ => by linarith [mul_pos hc hpow_pos], fun _ _ => by linarith [mul_pos hc hpow_pos]⟩
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
      obtain ⟨sigma, u, v, hsvd', hcoh, h1⟩ := hsvd
      let U : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i a => u a i
      let V : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun j a => v a j
      obtain ⟨hs, hU, hV, hM_eq⟩ := (svd_iff_frame M sigma u v).mp hsvd'
      have hrm : r ≤ m := by
        have := Submodule.finrank_le (LinearMap.range (matToLin U))
        rwa [frame_finrank U hU, finrank_euclideanSpace_fin] at this
      have hrn : r ≤ n := by
        have := Submodule.finrank_le (LinearMap.range (matToLin V))
        rwa [frame_finrank V hV, finrank_euclideanSpace_fin] at this
      have hU_range : LinearMap.range (Audit.A10219s2.matToLin M) = LinearMap.range (matToLin U) := by
        rw [hM_eq]; exact range_svd_eq U V sigma hV hs
      have hV_range : LinearMap.range (Audit.A10219s2.matToLin Mᵀ) = LinearMap.range (matToLin V) := by
        have hMt : Mᵀ = V * Matrix.diagonal sigma * Uᵀ := by
          rw [hM_eq]; unfold Audit.A10219.singularExpansion
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
        rw [hMt]; exact range_svd_eq V U sigma hU hs
      have hcoh' := hcoh
      rw [hU_range, hV_range] at hcoh'
      have ha0 : Audit.A10219.aZero U V mu0 :=
        ⟨(coherence_le_iff_rowE hr_pos U hU mu0).mp ((le_max_left _ _).trans hcoh'),
         (coherence_le_iff_rowE hr_pos V hV mu0).mp ((le_max_right _ _).trans hcoh')⟩
      have ha1 : Audit.A10219.aOne U V mu1 := fun i j => by
        simpa [U, V, Matrix.mul_apply] using h1 i j
      have hmax : max (m : ℝ) (n : ℝ) = ((max m n : ℕ) : ℝ) := (Nat.cast_max m n).symm
      have hsqrt : mu0 ^ (1 / 2 : ℝ) = Real.sqrt mu0 := (Real.sqrt_eq_rpow mu0).symm
      constructor
      · intro hbud
        rw [hM_eq, ← subsetPr_eq_uniformRecoveryProb, hmax]
        rw [hmax, hsqrt] at hbud
        exact h m n r k U V sigma mu0 mu1 beta hr_pos hrm hrn hU hV hs hmu0 (by linarith) ha0 ha1 hbeta hk (Or.inl hbud)
      · intro hr_le hbud
        rw [hM_eq, ← subsetPr_eq_uniformRecoveryProb, hmax]
        rw [hmax] at hr_le hbud
        exact h m n r k U V sigma mu0 mu1 beta hr_pos hrm hrn hU hV hs hmu0 (by linarith) ha0 ha1 hbeta hk (Or.inr ⟨hr_le, hbud⟩)
  · rintro ⟨C, c, hC, hc, h⟩
    refine ⟨C, c, hC, hc, fun m n r k U V s u v β hr hrm hrn hU hV hs hu hv ha0 ha1 hβ hk hbud => ?_⟩
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero n := ⟨by omega⟩
    let M := Audit.A10219.singularExpansion U V s
    have hsvd : Audit.A10219s2.IsMatrixSVD M s (fun a i => U i a) (fun a j => V j a) :=
      (svd_iff_frame M s (fun a i => U i a) (fun a j => V j a)).mpr ⟨hs, hU, hV, rfl⟩
    have hU_range : LinearMap.range (Audit.A10219s2.matToLin M) = LinearMap.range (matToLin U) :=
      range_svd_eq U V s hV hs
    have hV_range : LinearMap.range (Audit.A10219s2.matToLin Mᵀ) = LinearMap.range (matToLin V) := by
      have hMt : Mᵀ = V * Matrix.diagonal s * Uᵀ := by
        simp [M, Audit.A10219.singularExpansion, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hMt]; exact range_svd_eq V U s hU hs
    have hrank : M.rank = r := by
      rw [Matrix.rank, ← frame_finrank U hU, ← hU_range]
      let e1 := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
      let e2 := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
      have hmap : Submodule.map e1.toLinearMap (LinearMap.range (Audit.A10219s2.matToLin M)) =
          LinearMap.range M.mulVecLin := by
        ext y; constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e2 x, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨Audit.A10219s2.matToLin M (e2.symm x), ⟨e2.symm x, rfl⟩, rfl⟩
      rw [← hmap]
      exact (e1.finrank_map_eq (LinearMap.range (Audit.A10219s2.matToLin M)))
    have hv1 : 1 ≤ v := aOne_implies_one_le hr U V hU hV hv ha1
    have hcoh : max (Audit.A10219s2.subspaceCoherence m (LinearMap.range (Audit.A10219s2.matToLin M)))
        (Audit.A10219s2.subspaceCoherence n (LinearMap.range (Audit.A10219s2.matToLin Mᵀ))) ≤ u := by
      rw [hU_range, hV_range]
      exact max_le ((coherence_le_iff_rowE hr U hU u).mpr ha0.1) ((coherence_le_iff_rowE hr V hV u).mpr ha0.2)
    have h1 : ∀ i j, |∑ a : Fin r, U i a * V j a| ≤ v * Real.sqrt ((r : ℝ) / ((m : ℝ) * (n : ℝ))) := fun i j => by
      simpa [Matrix.mul_apply] using ha1 i j
    have ⟨hp1, hp2⟩ := h m n r k M u v β hrank hk hu hv1 hβ ⟨s, fun a i => U i a, fun a j => V j a, hsvd, hcoh, h1⟩
    have hmax : max (m : ℝ) (n : ℝ) = ((max m n : ℕ) : ℝ) := (Nat.cast_max m n).symm
    have hsqrt : u ^ (1 / 2 : ℝ) = Real.sqrt u := (Real.sqrt_eq_rpow u).symm
    rw [subsetPr_eq_uniformRecoveryProb, ← hmax]
    rcases hbud with h1' | ⟨hr', h2'⟩
    · rw [← hmax, ← hsqrt] at h1'; exact hp1 h1'
    · rw [← hmax] at hr' h2'; exact hp2 hr' h2'

end Sub.S10219s2
