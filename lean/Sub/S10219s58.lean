import Mathlib
import Audit.A10219
import Audit.A10219s58

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s58

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Audit.A10219 Audit.A10219s58

private lemma euc_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ => by simp [Real.norm_eq_abs, sq_abs]

private lemma dot_mv_comm {m n : ℕ} (A : RMat m n) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    y ⬝ᵥ A.mulVec x = x ⬝ᵥ Aᵀ.mulVec y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma s58_specNorm_eq {m n : ℕ} (A : RMat m n) :
    Audit.A10219s58.spectralNorm A = ‖A‖ := by
  unfold Audit.A10219s58.spectralNorm
  set S : Set ℝ := {c | 0 ≤ c ∧ ∀ x : Fin n → ℝ, euclideanNorm (matVec A x) ≤ c * euclideanNorm x}
  have heuc : ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin k)), euclideanNorm v = ‖v‖ := fun k v => by
    rw [EuclideanSpace.norm_eq, euclideanNorm]; congr 1
    exact Finset.sum_congr rfl fun _ _ => by simp [Real.norm_eq_abs, sq]
  have hmem : ‖A‖ ∈ S := ⟨norm_nonneg A, fun x => by
    let xe : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm x
    have h1 := Matrix.l2_opNorm_mulVec A xe
    have h2 : euclideanNorm (matVec A x) = ‖Matrix.toEuclideanLin A xe‖ := by
      rw [heuc]; congr 1
    have h3 : euclideanNorm x = ‖xe‖ := heuc n xe
    rw [h2, h3]; exact h1⟩
  have hle : ∀ c ∈ S, ‖A‖ ≤ c := by
    rintro c ⟨hc0, hc⟩
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun ve => ?_
    have h1 := hc ve
    have h2 : euclideanNorm (matVec A ve) = ‖Matrix.toEuclideanLin A ve‖ := by
      rw [heuc]; congr 1
    rw [h2, heuc] at h1; exact h1
  exact le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ hmem) (le_csInf ⟨‖A‖, hmem⟩ hle)

private lemma nuc_bdd {m n : ℕ} (X : RMat m n) :
    BddAbove {a : ℝ | ∃ W : RMat m n, ‖W‖ ≤ 1 ∧ a = pairing W X} := by
  refine ⟨∑ i, ∑ j, |X i j|, ?_⟩
  rintro a ⟨W, hW, rfl⟩; unfold pairing
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hij : |W i j| ≤ 1 := by
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    have h1 := Matrix.l2_opNorm_mulVec W ej
    have hej : ‖ej‖ = 1 := by simp [ej]
    rw [hej, mul_one] at h1
    have h2 : |W i j| ≤ ‖Matrix.toEuclideanLin W ej‖ := by
      have hp := PiLp.norm_apply_le (Matrix.toEuclideanLin W ej) i
      have hv : (Matrix.toEuclideanLin W ej) i = W i j := by
        change ∑ k, W i k * ej k = W i j
        rw [Finset.sum_eq_single j]
        · simp [ej]
        · intro k _ hk; simp [ej, EuclideanSpace.single, hk]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hv, Real.norm_eq_abs] at hp; exact hp
    exact le_trans h2 (le_trans h1 hW)
  calc W i j * X i j ≤ |W i j * X i j| := le_abs_self _
    _ = |W i j| * |X i j| := abs_mul _ _
    _ ≤ 1 * |X i j| := mul_le_mul_of_nonneg_right hij (abs_nonneg _)
    _ = |X i j| := one_mul _

private lemma frame_proj_le {m r : ℕ} (U : RMat m r) (hU : frame U) (w : Fin m → ℝ) :
    ∑ a, (∑ i, U i a * w i) ^ 2 ≤ ∑ i, (w i) ^ 2 := by
  let y : Fin r → ℝ := Uᵀ.mulVec w
  have hUy : ∑ i, ((U.mulVec y) i) ^ 2 = ∑ a, (y a) ^ 2 := by
    have h1 : U.mulVec y ⬝ᵥ U.mulVec y = y ⬝ᵥ (Uᵀ * U).mulVec y := by
      rw [dot_mv_comm U y (U.mulVec y), Matrix.mulVec_mulVec]
    rw [show Uᵀ * U = 1 from hU, Matrix.one_mulVec] at h1
    simpa [dotProduct, sq] using h1
  have hin : ∑ i, (U.mulVec y) i * w i = ∑ a, (y a) ^ 2 := by
    have h1 : w ⬝ᵥ U.mulVec y = y ⬝ᵥ Uᵀ.mulVec w := dot_mv_comm U y w
    simpa [dotProduct, y, sq, mul_comm] using h1
  have hnn : 0 ≤ ∑ i, (w i - (U.mulVec y) i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hex : ∑ i, (w i - (U.mulVec y) i) ^ 2 =
      ∑ i, (w i) ^ 2 - 2 * ∑ i, (U.mulVec y) i * w i + ∑ i, ((U.mulVec y) i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simpa [y, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using show ∑ a, (y a) ^ 2 ≤ _ by linarith

private lemma s58_nuc_eq {m n : ℕ} (X : RMat m n) :
    nuclearNorm X = nuc X := by
  unfold nuclearNorm
  set S : Set ℝ := {t | ∃ q : ℕ, ∃ a : Fin q → Fin m → ℝ, ∃ b : Fin q → Fin n → ℝ,
    t = (∑ k, euclideanNorm (a k) * euclideanNorm (b k)) ∧
    (∀ i j, X i j = ∑ k, a k i * b k j)}
  have hlow : ∀ t ∈ S, nuc X ≤ t := by
    rintro t ⟨q, a, b, rfl, hX⟩
    refine csSup_le ⟨0, 0, by simp, by simp [pairing]⟩ ?_
    rintro v ⟨W, hW, rfl⟩
    have hpair : pairing W X = ∑ k, a k ⬝ᵥ W.mulVec (b k) := by
      unfold pairing
      calc ∑ i, ∑ j, W i j * X i j
          = ∑ i, ∑ j, ∑ k, a k i * (W i j * b k j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hX i j, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ k, ∑ i, a k i * ∑ j, W i j * b k j := by
              trans ∑ j, ∑ k, ∑ i, a k i * (W i j * b k j)
              · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    rw [hpair]; refine Finset.sum_le_sum fun k _ => ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (a k) (W.mulVec (b k))
    have hWb : ∑ i, (W.mulVec (b k) i) ^ 2 ≤ ∑ j, (b k j) ^ 2 := by
      let be : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (b k)
      have h1 : ‖Matrix.toEuclideanLin W be‖ ≤ ‖be‖ :=
        le_trans (Matrix.l2_opNorm_mulVec W be) (by simpa using mul_le_mul_of_nonneg_right hW (norm_nonneg be))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [euc_sq, euc_sq] at h2; simpa [be, Matrix.mulVec, dotProduct] using h2
    have hsq : (a k ⬝ᵥ W.mulVec (b k)) ^ 2 ≤ (euclideanNorm (a k) * euclideanNorm (b k)) ^ 2 := by
      rw [mul_pow, euclideanNorm, euclideanNorm,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)]
      simp_rw [← sq]
      exact le_trans hcs (mul_le_mul_of_nonneg_left hWb (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  -- Upper bound: construct a rank-r SVD of X (using spectral theorem on Xᵀ*X)
  have hmem_ex : ∃ t ∈ S, t ≤ nuc X := by
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨0, ⟨0, Fin.elim0, Fin.elim0, by simp, fun i => i.elim0⟩, ?_⟩
      exact le_csSup (nuc_bdd X) ⟨0, by simp, by simp [pairing]⟩
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨0, ⟨0, Fin.elim0, Fin.elim0, by simp, fun _ j => j.elim0⟩, ?_⟩
      exact le_csSup (nuc_bdd X) ⟨0, by simp, by simp [pairing]⟩
    have hS : (Xᵀ * X).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      exact ⟨by ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.mul_apply, mul_comm],
        fun v => by
          have h1 : v ⬝ᵥ (Xᵀ * X).mulVec v = X.mulVec v ⬝ᵥ X.mulVec v := by
            rw [← Matrix.mulVec_mulVec, ← dot_mv_comm X v (X.mulVec v)]
          have h2 : star v ⬝ᵥ (Xᵀ * X).mulVec v = ∑ i, (X.mulVec v i) ^ 2 := by
            simpa [dotProduct, sq] using h1
          rw [h2]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
    let b := hS.1.eigenvectorBasis; let μ := hS.1.eigenvalues
    have hμ : ∀ j, 0 ≤ μ j := hS.eigenvalues_nonneg
    let posIdx := Finset.univ.filter fun j : Fin n => 0 < μ j
    set r := posIdx.card
    let e : Fin r ≃ {j : Fin n // j ∈ posIdx} := Fintype.equivOfCardEq (by simp [r])
    let s : Fin r → ℝ := fun a => Real.sqrt (μ (e a).1)
    have hsp : ∀ a, 0 < s a := fun a => Real.sqrt_pos.mpr (Finset.mem_filter.mp (e a).2).2
    let V : RMat n r := Matrix.of fun j a => b (e a).1 j
    let U : RMat m r := Matrix.of fun i a => (s a)⁻¹ * (X * V) i a
    have hb_dot : ∀ k l : Fin n, b k ⬝ᵥ b l = if k = l then 1 else 0 := fun k l => by
      have ho := (orthonormal_iff_ite.mp b.orthonormal) k l
      rw [EuclideanSpace.inner_eq_star_dotProduct] at ho
      have hc : ∑ i : Fin n, b k i * b l i = ∑ i : Fin n, b l i * b k i :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      simpa [dotProduct, star_trivial, hc] using ho
    have he_eq : ∀ a c : Fin r, (if (e a).1 = (e c).1 then (1 : ℝ) else 0) = if a = c then 1 else 0 := fun a c => by
      by_cases hac : a = c
      · simp [hac]
      · simp [hac, show (e a).1 ≠ (e c).1 from fun h => hac (e.injective (Subtype.ext h))]
    have hV : frame V := by
      ext a c; have hd := hb_dot (e a).1 (e c).1; rw [he_eq] at hd
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, V, dotProduct] using hd
    have hVSV : Vᵀ * (Xᵀ * X) * V = Matrix.diagonal (fun a => (s a) ^ 2) := by
      ext a c
      have h1 : (Vᵀ * (Xᵀ * X) * V) a c = b (e a).1 ⬝ᵥ (Xᵀ * X).mulVec (b (e c).1) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, V,
          Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hS.1.mulVec_eigenvectorBasis (e c).1, dotProduct_smul, smul_eq_mul, hb_dot, he_eq]
      by_cases hac : a = c
      · subst hac; simp [μ, s, Real.sq_sqrt (hμ (e a).1)]
      · simp [hac]
    have hU : frame U := by
      have hUe : U = X * V * Matrix.diagonal (fun a => (s a)⁻¹) := by
        ext i a; simp [U, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
      rw [hUe]
      calc (X * V * Matrix.diagonal (fun a => (s a)⁻¹))ᵀ * (X * V * Matrix.diagonal (fun a => (s a)⁻¹))
          = Matrix.diagonal (fun a => (s a)⁻¹) * (Vᵀ * (Xᵀ * X) * V) * Matrix.diagonal (fun a => (s a)⁻¹) := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun a => (s a)⁻¹ * (s a) ^ 2 * (s a)⁻¹) := by
              rw [hVSV, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        _ = 1 := by
              ext a c; by_cases hac : a = c
              · subst hac; simp [sq]; field_simp [(hsp a).ne']
              · simp [hac]
    have hXeq : ∀ i j, X i j = ∑ a : Fin r, (s a * U i a) * V j a := by
      have hUs : U * Matrix.diagonal s = X * V := by
        ext i a; simp only [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        field_simp [(hsp a).ne']
      have hXb : ∀ k, X.mulVec (b k) = (X * (V * Vᵀ)).mulVec (b k) := fun k => by
        by_cases hk : k ∈ posIdx
        · let a := e.symm ⟨k, hk⟩
          have hVt : Vᵀ.mulVec (b k) = Pi.single a 1 := by
            funext c; have hd := hb_dot (e c).1 k
            have : (if (e c).1 = k then (1 : ℝ) else 0) = if c = a then 1 else 0 := by
              by_cases hca : c = a
              · simp [hca, a]
              · simp [hca, show (e c).1 ≠ k from fun h => hca (by
                  have he : e c = ⟨k, hk⟩ := Subtype.ext h; simpa [a] using congr_arg e.symm he)]
            rw [this] at hd; simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Pi.single_apply] using hd
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVt]
          congr 1; funext j'; simp [Matrix.mulVec, dotProduct, Pi.single_apply, V, a]
        · have hμ0 : μ k = 0 := by linarith [hμ k, show ¬0 < μ k from fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)]
          have hsq0 : ∑ i, (X.mulVec (b k) i) ^ 2 = 0 := by
            have h1 : X.mulVec (b k) ⬝ᵥ X.mulVec (b k) = b k ⬝ᵥ (Xᵀ * X).mulVec (b k) := by
              rw [dot_mv_comm X (b k) (X.mulVec (b k)), Matrix.mulVec_mulVec]
            have heig : (Xᵀ * X).mulVec (b k) = μ k • b k := hS.1.mulVec_eigenvectorBasis k
            rw [heig, hμ0, zero_smul, dotProduct_zero] at h1
            simpa [dotProduct, sq] using h1
          have hXbk : X.mulVec (b k) = 0 := funext fun i => sq_eq_zero_iff.mp (le_antisymm
            (le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hsq0.le) (sq_nonneg _))
          have hVt0 : Vᵀ.mulVec (b k) = 0 := funext fun c => by
            have hd := hb_dot (e c).1 k
            simp [show (e c).1 ≠ k from fun h => hk (h ▸ (e c).2)] at hd
            simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V] using hd
          rw [hXbk, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVt0, Matrix.mulVec_zero, Matrix.mulVec_zero]
      intro i j
      let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
      have heq : X.mulVec ej = (X * (V * Vᵀ)).mulVec ej := by
        rw [← b.sum_repr ej]
        have : ((∑ k, b.repr ej k • b k : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) =
            ∑ k, b.repr ej k • (b k : Fin n → ℝ) := by simp
        rw [this]; simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hXb]
      have hij : X i j = (X * V * Vᵀ) i j := by
        rw [Matrix.mul_assoc]
        simpa [ej, Matrix.mulVec, dotProduct, EuclideanSpace.single] using congr_fun heq i
      rw [hij, ← hUs]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨∑ a, s a, ⟨r, fun a i => s a * U i a, fun a j => V j a, ?_, hXeq⟩, ?_⟩
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hnu : euclideanNorm (fun i => s a * U i a) = s a := by
        unfold euclideanNorm
        have hcu : ∑ i, (U i a) ^ 2 = 1 := by simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congr_fun₂ hU a a
        have : ∑ i, (s a * U i a) * (s a * U i a) = (s a) ^ 2 := by
          calc _ = (s a) ^ 2 * ∑ i, (U i a) ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = (s a) ^ 2 := by rw [hcu, mul_one]
        rw [this, Real.sqrt_sq (hsp a).le]
      have hnv : euclideanNorm (fun j => V j a) = 1 := by
        unfold euclideanNorm
        have hcv : ∑ j, (V j a) ^ 2 = 1 := by simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congr_fun₂ hV a a
        rw [show ∑ j, V j a * V j a = 1 by simpa [sq] using hcv, Real.sqrt_one]
      rw [hnu, hnv, mul_one]
    · have hWnorm : ‖U * Vᵀ‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        rw [one_mul]
        have hsq : ‖Matrix.toEuclideanLin (U * Vᵀ) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [euc_sq, euc_sq]
          have h1 : ∀ i, ∑ j, (U * Vᵀ) i j * v j = ∑ a, U i a * ∑ j, V j a * v j := fun i => by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          change ∑ i, (∑ j, (U * Vᵀ) i j * v j) ^ 2 ≤ _
          simp_rw [h1]
          set y : Fin r → ℝ := fun a => ∑ j, V j a * v j
          have hUy : ∑ i, (∑ a, U i a * y a) ^ 2 = ∑ a, (y a) ^ 2 := by
            have hd : U.mulVec y ⬝ᵥ U.mulVec y = y ⬝ᵥ (Uᵀ * U).mulVec y := by
              rw [dot_mv_comm U y (U.mulVec y), Matrix.mulVec_mulVec]
            rw [show Uᵀ * U = 1 from hU, Matrix.one_mulVec] at hd
            simpa [dotProduct, Matrix.mulVec, sq] using hd
          rw [hUy]; exact frame_proj_le V hV v
        exact le_of_sq_le_sq hsq (norm_nonneg v)
      have hpair : pairing (U * Vᵀ) X = ∑ a, s a := by
        have htr : pairing (U * Vᵀ) X = ((U * Vᵀ)ᵀ * X).trace := by
          unfold pairing Matrix.trace Matrix.diag; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
        have hXmat : X = U * Matrix.diagonal s * Vᵀ := by
          ext i j; rw [hXeq i j]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [htr, hXmat, show (U * Vᵀ)ᵀ * (U * Matrix.diagonal s * Vᵀ) = V * Matrix.diagonal s * Vᵀ by
            calc _ = V * (Uᵀ * U) * Matrix.diagonal s * Vᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
              _ = _ := by rw [hU, Matrix.mul_one],
          Matrix.trace_mul_cycle, hV, Matrix.one_mul]
        simp [Matrix.trace, Matrix.diag]
      exact hpair ▸ le_csSup (nuc_bdd X) ⟨U * Vᵀ, hWnorm, rfl⟩
  rcases hmem_ex with ⟨t, ht, htle⟩
  exact le_antisymm (le_trans (csInf_le ⟨nuc X, hlow⟩ ht) htle) (le_csInf ⟨t, ht⟩ hlow)

private lemma frame_iff_orth {m r : ℕ} (U : RMat m r) :
    frame U ↔ orthonormalFamily (fun a i => U i a) := by
  constructor
  · intro h k l; simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using congr_fun₂ h k l
  · intro h; ext k l; simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h k l

private lemma svd_eq_svdMat {m n r : ℕ} (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ) :
    singularExpansion U V s = svdMatrix s (fun a i => U i a) (fun a j => V j a) := by
  ext i j; simp only [singularExpansion, svdMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma subgrad_iff {m n : ℕ} (X Y : RMat m n) :
    nucSubgrad X Y ↔ isNuclearSubgradient X Y := by
  simp only [nucSubgrad, isNuclearSubgradient, s58_nuc_eq, pairing, matrixInner, Matrix.sub_apply, ge_iff_le]

theorem solution : Audit.A10219.claim_58 ↔ Audit.A10219s58.claim_1 := by
  constructor
  · intro h n1 n2 r X0 Y σ u v hσ hu hv hX0
    by_cases hr0 : r = 0
    · subst hr0
      have hX0z : X0 = 0 := by ext i j; simp [hX0, svdMatrix]
      rw [← subgrad_iff, hX0z]
      have h0 : nuc (0 : RMat n1 n2) = 0 := by
        unfold nuc; simp only [pairing, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
        have : {a : ℝ | ∃ W : RMat n1 n2, ‖W‖ ≤ 1 ∧ a = 0} = {0} := by
          ext a; exact ⟨fun ⟨_, _, ha⟩ => ha, fun ha => ⟨0, by simp, ha⟩⟩
        rw [this, csSup_singleton]
      constructor
      · intro hsub
        refine ⟨Y, fun i j => by simp, fun k => k.elim0, fun k => k.elim0, ?_⟩
        rw [s58_specNorm_eq, Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
        rw [one_mul]
        by_cases hx0 : ‖x‖ = 0
        · rw [norm_eq_zero.mp hx0, map_zero, norm_zero, norm_zero]
        · set y : EuclideanSpace ℝ (Fin n1) := Matrix.toEuclideanLin Y x
          by_cases hy0 : ‖y‖ = 0
          · change ‖y‖ ≤ ‖x‖; rw [hy0]; exact norm_nonneg x
          · let u0 : Fin n1 → ℝ := fun i => ‖y‖⁻¹ * y i
            let v0 : Fin n2 → ℝ := fun j => ‖x‖⁻¹ * x j
            let X : RMat n1 n2 := Matrix.of fun i j => u0 i * v0 j
            have hsubX := hsub X
            rw [h0, zero_add, sub_zero] at hsubX
            have hp : pairing Y X = ‖y‖ / ‖x‖ := by
              unfold pairing
              have : ∑ i, ∑ j, Y i j * (u0 i * v0 j) = ‖y‖⁻¹ * ‖x‖⁻¹ * (y ⬝ᵥ y) := by
                calc _ = ‖y‖⁻¹ * ‖x‖⁻¹ * ∑ i, y i * ∑ j, Y i j * x j := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [u0, v0]; ring
                  _ = _ := rfl
              simp only [X, Matrix.of_apply]
              rw [this, show y ⬝ᵥ y = ‖y‖ ^ 2 by rw [euc_sq]; simp [dotProduct, sq]]
              field_simp [hy0, hx0]
            have hnucX : nuc X ≤ 1 := by
              have hle : nuclearNorm X ≤ 1 := by
                refine csInf_le ⟨0, fun _ ⟨_, _, _, ht, _⟩ => by rw [ht]; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩ ?_
                refine ⟨1, fun _ => u0, fun _ => v0, ?_, fun i j => by simp [X]⟩
                have hnu : euclideanNorm u0 = 1 := by
                  rw [euclideanNorm, show ∑ i, u0 i * u0 i = ‖y‖⁻¹ ^ 2 * ‖y‖ ^ 2 by
                    rw [euc_sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [u0]; ring]
                  field_simp [hy0]; simp
                have hnv : euclideanNorm v0 = 1 := by
                  rw [euclideanNorm, show ∑ j, v0 j * v0 j = ‖x‖⁻¹ ^ 2 * ‖x‖ ^ 2 by
                    rw [euc_sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [v0]; ring]
                  field_simp [hx0]; simp
                simp [hnu, hnv]
              rwa [s58_nuc_eq] at hle
            have hdiv : ‖y‖ / ‖x‖ ≤ 1 := by linarith
            exact (div_le_one (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0))).mp hdiv
      · rintro ⟨W, hYW, _, _, hWn⟩ X
        rw [h0, zero_add, sub_zero]
        have hYeq : Y = W := by ext i j; simpa using hYW i j
        rw [hYeq]
        rw [s58_specNorm_eq] at hWn
        exact le_csSup (nuc_bdd X) ⟨W, hWn, rfl⟩
    · have hr : 0 < r := Nat.pos_of_ne_zero hr0
      let U : RMat n1 r := Matrix.of fun i a => u a i
      let V : RMat n2 r := Matrix.of fun j a => v a j
      have hU := (frame_iff_orth U).mpr hu
      have hV := (frame_iff_orth V).mpr hv
      have hsvd : thinSVD X0 U V σ := ⟨hU, hV, fun k => (hσ k).le, by rw [svd_eq_svdMat]; exact hX0⟩
      rw [← subgrad_iff, h n1 n2 r U V σ X0 Y hr hsvd hσ]
      constructor
      · rintro ⟨W, hY, hUW, hWV, hWn⟩
        refine ⟨W, fun i j => by simpa [U, V, Matrix.mul_apply, Matrix.transpose_apply] using congr_fun₂ hY i j,
          fun k j => by simpa [U, matVec, transposeMatrix, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using congr_fun₂ hUW k j,
          fun k i => by simpa [V, matVec, Matrix.mul_apply] using congr_fun₂ hWV i k,
          by rwa [s58_specNorm_eq]⟩
      · rintro ⟨W, hY, hUW, hWV, hWn⟩
        refine ⟨W, by ext i j; simpa [U, V, Matrix.mul_apply, Matrix.transpose_apply] using hY i j,
          by ext k j; simpa [U, matVec, transposeMatrix, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using hUW k j,
          by ext i k; simpa [V, matVec, Matrix.mul_apply] using hWV k i,
          by rwa [← s58_specNorm_eq]⟩
  · intro h m n r U V s X Y _ hsvd hσ
    rw [subgrad_iff, h m n r X Y s (fun a i => U i a) (fun a j => V j a) hσ
      ((frame_iff_orth U).mp hsvd.1) ((frame_iff_orth V).mp hsvd.2.1)
      (by rw [← svd_eq_svdMat]; exact hsvd.2.2.2)]
    constructor
    · rintro ⟨W, hY, hUW, hWV, hWn⟩
      refine ⟨W, by ext i j; simpa [Matrix.mul_apply, Matrix.transpose_apply] using hY i j,
        by ext k j; simpa [matVec, transposeMatrix, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using hUW k j,
        by ext i k; simpa [matVec, Matrix.mul_apply] using hWV k i,
        by rwa [← s58_specNorm_eq]⟩
    · rintro ⟨W, hY, hUW, hWV, hWn⟩
      refine ⟨W, fun i j => by simpa [Matrix.mul_apply, Matrix.transpose_apply] using congr_fun₂ hY i j,
        fun k j => by simpa [matVec, transposeMatrix, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using congr_fun₂ hUW k j,
        fun k i => by simpa [matVec, Matrix.mul_apply] using congr_fun₂ hWV i k,
        by rwa [s58_specNorm_eq]⟩

end Sub.S10219s58
