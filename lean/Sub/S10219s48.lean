import Mathlib
import Audit.A10219
import Audit.A10219s48

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s48

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Audit.A10219 Audit.A10219s48

private lemma euc_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]

private lemma contr_iff {m n : ℕ} (Y : RMat m n) :
    paperIsContraction Y ↔ ‖Y‖ ≤ 1 := by
  constructor
  · intro h
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    have hv := h v
    rw [← show ‖Matrix.toEuclideanLin Y v‖ ^ 2 = ∑ i, (∑ j, Y i j * v j) ^ 2 by rw [euc_sq]; rfl,
        ← euc_sq v] at hv
    exact le_of_sq_le_sq hv (norm_nonneg v)
  · intro h v
    let ve : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm v
    have hle : ‖Matrix.toEuclideanLin Y ve‖ ≤ ‖ve‖ :=
      le_trans (Matrix.l2_opNorm_mulVec Y ve) (by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg ve))
    have hsq : ‖Matrix.toEuclideanLin Y ve‖ ^ 2 ≤ ‖ve‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [euc_sq, euc_sq] at hsq
    simpa [Matrix.mulVec, dotProduct, ve] using hsq

private lemma pnuc_eq {m n : ℕ} (X : RMat m n) : paperNuclearNorm X = nuc X := by
  unfold paperNuclearNorm nuc; congr 1; ext t
  simp only [Set.mem_ofPred_eq, contr_iff, pairing]

private lemma pblock_eq {m n : ℕ} (A : RMat m m) (X : RMat m n) (B : RMat n n) :
    paperBlockMatrix A X B = Matrix.fromBlocks A X Xᵀ B := by
  ext i j; cases i <;> cases j <;> rfl

private lemma dot_mulVec_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    star x ⬝ᵥ M.mulVec x = ∑ i, ∑ j, x i * M i j * x j := by
  simp only [dotProduct, Matrix.mulVec, star_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

private lemma ppsd_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    paperIsPSD M ↔ M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]; exact h.1 j i
    · intro x; rw [dot_mulVec_eq]; exact h.2 x
  · rintro ⟨hh, hp⟩
    exact ⟨fun i j => by simpa only [Matrix.conjTranspose_apply, star_trivial] using congr_fun₂ hh j i,
      fun x => by unfold paperQuadForm; rw [← dot_mulVec_eq]; exact hp x⟩

private lemma dot_mv_comm {m n : ℕ} (A : RMat m n) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    y ⬝ᵥ A.mulVec x = x ⬝ᵥ Aᵀ.mulVec y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma frame_proj_le {m r : ℕ} (U : RMat m r) (hU : frame U) (w : Fin m → ℝ) :
    ∑ a : Fin r, (∑ i : Fin m, U i a * w i) ^ 2 ≤ ∑ i : Fin m, (w i) ^ 2 := by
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

private lemma sum_bilin_factor {m n r : ℕ} (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    ∑ i, ∑ j, x i * (U * Matrix.diagonal s * Vᵀ) i j * y j =
    ∑ a, s a * (∑ i, U i a * x i) * (∑ j, V j a * y j) := by
  calc ∑ i, ∑ j, x i * (U * Matrix.diagonal s * Vᵀ) i j * y j
      = ∑ i, ∑ j, ∑ a, s a * (U i a * x i) * (V j a * y j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, ∑ j, ∑ i, s a * (U i a * x i) * (V j a * y j) := by
          trans ∑ j, ∑ i, ∑ a, s a * (U i a * x i) * (V j a * y j)
          · exact Finset.sum_comm
          · trans ∑ j, ∑ a, ∑ i, s a * (U i a * x i) * (V j a * y j)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · exact Finset.sum_comm
    _ = ∑ a, s a * (∑ i, U i a * x i) * (∑ j, V j a * y j) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]

private lemma sum_quad_factor {m r : ℕ} (U : RMat m r) (s : Fin r → ℝ) (x : Fin m → ℝ) :
    ∑ i, ∑ j, x i * (U * Matrix.diagonal s * Uᵀ) i j * x j =
    ∑ a, s a * (∑ i, U i a * x i) ^ 2 := by
  rw [sum_bilin_factor]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma trace_frame_le {m r : ℕ} (A : RMat m m) (hA : A.PosSemidef)
    (U : RMat m r) (hU : frame U) : (Uᵀ * A * U).trace ≤ A.trace := by
  let b := hA.1.eigenvectorBasis
  let ev := hA.1.eigenvalues
  have hA_eq : ∀ i j, A i j = ∑ k, ev k * b k i * b k j := by
    intro i j
    have hpt := congr_fun₂ hA.1.spectral_theorem i j
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at hpt
    rw [hpt]; exact Finset.sum_congr rfl fun k _ => by
      change b k i * ev k * b k j = ev k * b k i * b k j; ring
  have hbn : ∀ k, ∑ i, (b k i) ^ 2 = 1 := fun k => by
    have ho := (orthonormal_iff_ite.mp b.orthonormal) k k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at ho
    simpa [dotProduct, star_trivial, sq] using ho
  have htrA : A.trace = ∑ k, ev k := by
    unfold Matrix.trace Matrix.diag
    simp_rw [hA_eq]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by
      have : ∑ i, ev k * b k i * b k i = ev k * ∑ i, (b k i) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hbn k, mul_one]
  have htrU : (Uᵀ * A * U).trace = ∑ k, ev k * ∑ a, (∑ i, U i a * b k i) ^ 2 := by
    have hA_mat : A = (hA.1.eigenvectorUnitary : RMat m m) * Matrix.diagonal ev *
        (hA.1.eigenvectorUnitary : RMat m m)ᵀ := by
      ext i j; rw [hA_eq i j]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun k _ => by
        change ev k * b k i * b k j = b k i * ev k * b k j; ring
    unfold Matrix.trace Matrix.diag
    have h2 : Matrix.diagonal ev = Matrix.diagonal (hA.1.eigenvalues) := rfl
    have hdiag : ∀ a, (Uᵀ * A * U) a a = ∑ k, ev k * (∑ i, U i a * b k i) ^ 2 := fun a => by
      rw [hA_mat, show (Uᵀ * ((hA.1.eigenvectorUnitary : RMat m m) * Matrix.diagonal ev *
          (hA.1.eigenvectorUnitary : RMat m m)ᵀ) * U) a a =
          ∑ i, ∑ j, U i a * ((hA.1.eigenvectorUnitary : RMat m m) * Matrix.diagonal ev *
          (hA.1.eigenvectorUnitary : RMat m m)ᵀ) i j * U j a by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm],
        sum_quad_factor]
      exact Finset.sum_congr rfl fun k _ => by
        congr 2; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp_rw [hdiag]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
  rw [htrU, htrA]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_of_le_one_right (hA.eigenvalues_nonneg k) (by simpa [hbn k] using frame_proj_le U hU (b k))

private lemma nuc_of_svd {m n r : ℕ} {X : RMat m n} {U : RMat m r} {V : RMat n r} {s : Fin r → ℝ}
    (h : thinSVD X U V s) : nuc X = ∑ a, s a := by
  rcases h with ⟨hU, hV, hs, rfl⟩
  unfold nuc singularExpansion
  set S : Set ℝ := {a | ∃ W : RMat m n, ‖W‖ ≤ 1 ∧ a = pairing W (U * Matrix.diagonal s * Vᵀ)}
  have hup : ∀ a ∈ S, a ≤ ∑ c, s c := by
    rintro a ⟨W, hW, rfl⟩
    have hpair : pairing W (U * Matrix.diagonal s * Vᵀ) =
        ∑ c, s c * ∑ i, U i c * (∑ j, W i j * V j c) := by
      unfold pairing
      calc ∑ i, ∑ j, W i j * (U * Matrix.diagonal s * Vᵀ) i j
          = ∑ i, ∑ j, ∑ c, s c * (U i c * W i j * V j c) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
                mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ c, s c * ∑ i, U i c * (∑ j, W i j * V j c) := by
              trans ∑ j, ∑ c, ∑ i, s c * (U i c * W i j * V j c)
              · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpair]; refine Finset.sum_le_sum fun c _ => ?_
    have hcu : ∑ i, (U i c) ^ 2 = 1 := by simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congr_fun₂ hU c c
    have hcv : ∑ j, (V j c) ^ 2 = 1 := by simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congr_fun₂ hV c c
    have hWv : ∑ i, (∑ j, W i j * V j c) ^ 2 ≤ 1 := by
      have := (contr_iff W).mpr hW (fun j => V j c)
      rwa [hcv] at this
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun i => U i c) (fun i => ∑ j, W i j * V j c)
    rw [hcu, one_mul] at hcs
    have hle1 : ∑ i, U i c * ∑ j, W i j * V j c ≤ 1 :=
      le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩))
    exact mul_le_of_le_one_right (hs c) hle1
  have hmem : (∑ c, s c) ∈ S := by
    refine ⟨U * Vᵀ, (contr_iff _).mp fun v => ?_, ?_⟩
    · have h1 : ∀ i, ∑ j, (U * Vᵀ) i j * v j = ∑ a, U i a * ∑ j, V j a * v j := fun i => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [h1]
      set y : Fin r → ℝ := fun a => ∑ j, V j a * v j
      have hUy : ∑ i, (∑ a, U i a * y a) ^ 2 = ∑ a, (y a) ^ 2 := by
        have hd : U.mulVec y ⬝ᵥ U.mulVec y = y ⬝ᵥ (Uᵀ * U).mulVec y := by
          rw [dot_mv_comm U y (U.mulVec y), Matrix.mulVec_mulVec]
        rw [show Uᵀ * U = 1 from hU, Matrix.one_mulVec] at hd
        simpa [dotProduct, Matrix.mulVec, sq] using hd
      rw [hUy]; exact frame_proj_le V hV v
    · have htr : pairing (U * Vᵀ) (U * Matrix.diagonal s * Vᵀ) =
          ((U * Vᵀ)ᵀ * (U * Matrix.diagonal s * Vᵀ)).trace := by
        unfold pairing Matrix.trace Matrix.diag; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [htr, show (U * Vᵀ)ᵀ * (U * Matrix.diagonal s * Vᵀ) = V * Matrix.diagonal s * Vᵀ by
            calc (U * Vᵀ)ᵀ * (U * Matrix.diagonal s * Vᵀ)
                = V * (Uᵀ * U) * Matrix.diagonal s * Vᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
              _ = V * Matrix.diagonal s * Vᵀ := by rw [hU, Matrix.mul_one],
          Matrix.trace_mul_cycle, hV, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hup) (le_csSup ⟨_, hup⟩ hmem)

private lemma isLeast_of_svd {m n r : ℕ} {X : RMat m n} {U : RMat m r} {V : RMat n r} {s : Fin r → ℝ}
    (h : thinSVD X U V s) :
    IsLeast {t : ℝ | ∃ (A : RMat m m) (B : RMat n n),
      (Matrix.fromBlocks A X Xᵀ B).PosSemidef ∧ t = A.trace + B.trace} (2 * nuc X) := by
  rw [nuc_of_svd h]; rcases h with ⟨hU, hV, hs, rfl⟩
  constructor
  · refine ⟨U * Matrix.diagonal s * Uᵀ, V * Matrix.diagonal s * Vᵀ, ?_, ?_⟩
    · rw [← pblock_eq, ← ppsd_iff]
      refine ⟨fun i j => by cases i <;> cases j <;> simp [paperBlockMatrix, singularExpansion,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm],
        fun v => ?_⟩
      let x : Fin m → ℝ := fun i => v (Sum.inl i)
      let y : Fin n → ℝ := fun j => v (Sum.inr j)
      have hq : paperQuadForm (paperBlockMatrix (U * Matrix.diagonal s * Uᵀ)
            (singularExpansion U V s) (V * Matrix.diagonal s * Vᵀ)) v =
          ∑ a, s a * ((∑ i, U i a * x i) + (∑ j, V j a * y j)) ^ 2 := by
        unfold paperQuadForm paperBlockMatrix singularExpansion
        simp only [Fintype.sum_sum_type]
        have h21 : ∑ j, ∑ i, y j * (U * Matrix.diagonal s * Vᵀ) i j * x i =
            ∑ i, ∑ j, x i * (U * Matrix.diagonal s * Vᵀ) i j * y j := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        change (∑ i, ∑ j, x i * (U * Matrix.diagonal s * Uᵀ) i j * x j +
                ∑ i, ∑ j, x i * (U * Matrix.diagonal s * Vᵀ) i j * y j) +
               (∑ j, ∑ i, y j * (U * Matrix.diagonal s * Vᵀ) i j * x i +
                ∑ i, ∑ j, y i * (V * Matrix.diagonal s * Vᵀ) i j * y j) = _
        rw [h21, sum_quad_factor U s x, sum_quad_factor V s y, sum_bilin_factor U V s x y]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hq]; exact Finset.sum_nonneg fun a _ => mul_nonneg (hs a) (sq_nonneg _)
    · rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_mul_cycle, hV, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag]; ring
  · rintro t ⟨A, B, hPSD, rfl⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hPSD
    have hA : A.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simpa [Matrix.fromBlocks, Matrix.conjTranspose_apply, star_trivial] using
          (congr_fun₂ hPSD.1 (Sum.inl j) (Sum.inl i)).symm, fun v => ?_⟩
      simpa [dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type] using
        hPSD.2 (Sum.elim v (0 : Fin n → ℝ))
    have hB : B.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simpa [Matrix.fromBlocks, Matrix.conjTranspose_apply, star_trivial] using
          (congr_fun₂ hPSD.1 (Sum.inr j) (Sum.inr i)).symm, fun v => ?_⟩
      simpa [dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type] using
        hPSD.2 (Sum.elim (0 : Fin m → ℝ) v)
    have hdiag : ∀ a, 0 ≤ (Uᵀ * A * U) a a - 2 * s a + (Vᵀ * B * V) a a := fun a => by
      let ua : Fin m → ℝ := fun i => U i a
      let va : Fin n → ℝ := fun j => V j a
      have hpos := hPSD.2 (Sum.elim ua (-va))
      have h1 : (Uᵀ * A * U) a a = ua ⬝ᵥ A.mulVec ua := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, ua,
          Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have h2 : (Vᵀ * B * V) a a = va ⬝ᵥ B.mulVec va := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, va,
          Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have h3 : ua ⬝ᵥ (singularExpansion U V s).mulVec va = s a := by
        have hp : ua ⬝ᵥ (U * Matrix.diagonal s * Vᵀ).mulVec va =
            (Uᵀ * (U * Matrix.diagonal s * Vᵀ) * V) a a := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, ua, va,
            Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [singularExpansion, hp, show Uᵀ * (U * Matrix.diagonal s * Vᵀ) * V = Matrix.diagonal s by
          calc Uᵀ * (U * Matrix.diagonal s * Vᵀ) * V
              = (Uᵀ * U) * Matrix.diagonal s * (Vᵀ * V) := by simp [Matrix.mul_assoc]
            _ = Matrix.diagonal s := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one], Matrix.diagonal_apply_eq]
      have h4 : va ⬝ᵥ (singularExpansion U V s)ᵀ.mulVec ua =
          ua ⬝ᵥ (singularExpansion U V s).mulVec va :=
        (dot_mv_comm (singularExpansion U V s) va ua).symm
      have hbl : star (Sum.elim ua (-va)) ⬝ᵥ (Matrix.fromBlocks A (singularExpansion U V s)
            (singularExpansion U V s)ᵀ B).mulVec (Sum.elim ua (-va)) =
          ua ⬝ᵥ A.mulVec ua - ua ⬝ᵥ (singularExpansion U V s).mulVec va -
            va ⬝ᵥ (singularExpansion U V s)ᵀ.mulVec ua + va ⬝ᵥ B.mulVec va := by
        simp only [dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, star_trivial, Matrix.of_apply,
          mul_add, mul_neg, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
      linarith
    have hsum : 2 * ∑ a, s a ≤ (Uᵀ * A * U).trace + (Vᵀ * B * V).trace := by
      simpa [Matrix.trace, Matrix.diag, Finset.mul_sum, Finset.sum_add_distrib] using
        Finset.sum_le_sum fun a _ => show 2 * s a ≤ (Uᵀ * A * U) a a + (Vᵀ * B * V) a a by linarith [hdiag a]
    linarith [trace_frame_le A hA U hU, trace_frame_le B hB V hV]

private lemma ex_svd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (X : RMat m n) :
    ∃ (r : ℕ) (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ), 0 < r ∧ thinSVD X U V s := by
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
  by_cases he : posIdx.card = 0
  · have hX0 : X = 0 := by
      have hz : ∀ k, μ k = 0 := fun k => by_contra fun hne => by
        have : 0 < posIdx.card := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k,
          lt_of_le_of_ne (hμ k) (Ne.symm hne)⟩⟩; omega
      have htr : (Xᵀ * X).trace = 0 := by
        rw [hS.1.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
          hS.1.eigenvectorUnitary.property.1, Matrix.one_mul]
        simp [Matrix.trace, Matrix.diag, μ, hz]
      have hs0 : ∑ i, ∑ j, (X i j) ^ 2 = 0 := by
        rw [← htr]; unfold Matrix.trace Matrix.diag; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => by simp [Matrix.mul_apply, Matrix.transpose_apply, sq]
      ext i j
      have h1 : ∑ j', (X i j') ^ 2 ≤ 0 := le_trans (Finset.single_le_sum
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hs0.le
      have h2 : (X i j) ^ 2 ≤ 0 := le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) h1
      exact sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
    let U : RMat m 1 := Matrix.of fun i _ => if i.val = 0 then 1 else 0
    let V : RMat n 1 := Matrix.of fun j _ => if j.val = 0 then 1 else 0
    refine ⟨1, U, V, 0, Nat.one_pos, ?_, ?_, fun _ => le_refl 0, by rw [hX0]; ext i j; simp [singularExpansion, Matrix.mul_apply]⟩
    · ext a c; fin_cases a; fin_cases c
      change ∑ i : Fin m, (if i.val = 0 then (1 : ℝ) else 0) * (if i.val = 0 then 1 else 0) = 1
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp
      · intro b _ hb; simp [show b.val ≠ 0 from fun h => hb (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · ext a c; fin_cases a; fin_cases c
      change ∑ j : Fin n, (if j.val = 0 then (1 : ℝ) else 0) * (if j.val = 0 then 1 else 0) = 1
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro b _ hb; simp [show b.val ≠ 0 from fun h => hb (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
  · set r := posIdx.card; have hr : 0 < r := Nat.pos_of_ne_zero he
    let e : Fin r ≃ {j : Fin n // j ∈ posIdx} := Fintype.equivOfCardEq (by simp [r])
    let s : Fin r → ℝ := fun a => Real.sqrt (μ (e a).1)
    have hsp : ∀ a, 0 < s a := fun a => Real.sqrt_pos.mpr (Finset.mem_filter.mp (e a).2).2
    let V : RMat n r := Matrix.of fun j a => b (e a).1 j
    let U : RMat m r := Matrix.of fun i a => (s a)⁻¹ * (X * V) i a
    have hb_dot : ∀ k l : Fin n, b k ⬝ᵥ b l = if k = l then 1 else 0 := fun k l => by
      have ho := (orthonormal_iff_ite.mp b.orthonormal) k l
      rw [EuclideanSpace.inner_eq_star_dotProduct] at ho
      have : ∑ i : Fin n, b k i * b l i = ∑ i : Fin n, b l i * b k i :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      simpa [dotProduct, star_trivial, this] using ho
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
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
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
    have hXeq : X = singularExpansion U V s := by
      unfold singularExpansion
      have hUs : U * Matrix.diagonal s = X * V := by
        ext i a; simp only [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        field_simp [(hsp a).ne']
      rw [hUs, Matrix.mul_assoc]
      have hXb : ∀ k, X.mulVec (b k) = (X * (V * Vᵀ)).mulVec (b k) := fun k => by
        by_cases hk : k ∈ posIdx
        · let a := e.symm ⟨k, hk⟩
          have hVt : Vᵀ.mulVec (b k) = Pi.single a 1 := by
            funext c; have hd := hb_dot (e c).1 k
            have : (if (e c).1 = k then (1 : ℝ) else 0) = if c = a then 1 else 0 := by
              by_cases hca : c = a
              · simp [hca, a]
              · simp [hca, show (e c).1 ≠ k from fun h => hca (by
                  have he : e c = ⟨k, hk⟩ := Subtype.ext h
                  simpa [a] using congr_arg e.symm he)]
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
      ext i j
      let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
      have heq : X.mulVec ej = (X * (V * Vᵀ)).mulVec ej := by
        rw [← b.sum_repr ej]
        have : ((∑ k, b.repr ej k • b k : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) =
            ∑ k, b.repr ej k • (b k : Fin n → ℝ) := by simp
        rw [this]; simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hXb]
      simpa [ej, Matrix.mulVec, dotProduct, EuclideanSpace.single] using congr_fun heq i
    exact ⟨r, U, V, s, hr, hU, hV, fun a => (hsp a).le, hXeq⟩

theorem solution : Audit.A10219.claim_48 ↔ Audit.A10219s48.claim_1 := by
  constructor
  · intro h n1 n2 hn1 hn2 M Ω X
    constructor
    · rintro ⟨hXf, hXm⟩
      rcases ex_svd hn1 hn2 X with ⟨r, U, V, s, hr, hsvd⟩
      rcases (h n1 n2 r X U V s hr hsvd).1 with ⟨W1, W2, hPSD, htrX⟩
      refine ⟨W1, W2, ⟨hXf, (ppsd_iff _).mpr (by rwa [pblock_eq])⟩, ?_⟩
      rintro X' W1' W2' ⟨hX'f, hPSD'⟩
      rcases ex_svd hn1 hn2 X' with ⟨r', U', V', s', hr', hsvd'⟩
      have hle' := (h n1 n2 r' X' U' V' s' hr' hsvd').2 ⟨W1', W2', by rw [← pblock_eq]; exact (ppsd_iff _).mp hPSD', rfl⟩
      have hnuc : nuc X ≤ nuc X' := by rw [← pnuc_eq, ← pnuc_eq]; exact hXm X' hX'f
      change W1.trace + W2.trace ≤ W1'.trace + W2'.trace; linarith
    · rintro ⟨W1, W2, ⟨⟨hXf, hPSD⟩, hopt⟩⟩
      refine ⟨hXf, fun Z hZf => ?_⟩
      rw [pnuc_eq, pnuc_eq]
      rcases ex_svd hn1 hn2 X with ⟨r, U, V, s, hr, hsvd⟩
      rcases ex_svd hn1 hn2 Z with ⟨r', U', V', s', hr', hsvd'⟩
      have hle := (h n1 n2 r X U V s hr hsvd).2 ⟨W1, W2, by rw [← pblock_eq]; exact (ppsd_iff _).mp hPSD, rfl⟩
      rcases (h n1 n2 r' Z U' V' s' hr' hsvd').1 with ⟨W1', W2', hPSD', htrZ⟩
      have ho : W1.trace + W2.trace ≤ W1'.trace + W2'.trace :=
        hopt Z W1' W2' ⟨hZf, (ppsd_iff _).mpr (by rwa [pblock_eq])⟩
      linarith
  · intro h m n r X U V s hr hsvd
    have hm : 0 < m := by_contra fun h0 => by
      have : m = 0 := by omega
      subst this; have := congr_fun₂ hsvd.1 ⟨0, hr⟩ ⟨0, hr⟩; simp [Matrix.mul_apply] at this
    have hn : 0 < n := by_contra fun h0 => by
      have : n = 0 := by omega
      subst this; have := congr_fun₂ hsvd.2.1 ⟨0, hr⟩ ⟨0, hr⟩; simp [Matrix.mul_apply] at this
    have hself : paperNuclearMinimizer X Finset.univ X :=
      ⟨fun _ _ _ => rfl, fun Z hZ => by rw [show Z = X by ext i j; exact hZ i j (Finset.mem_univ _)]⟩
    rcases (h m n hm hn X Finset.univ X).mp hself with ⟨W1, W2, ⟨⟨_, hPSD⟩, hopt⟩⟩
    have hl := isLeast_of_svd hsvd
    have heq : W1.trace + W2.trace = 2 * nuc X := le_antisymm
      (by rcases hl.1 with ⟨A, B, hPA, htrA⟩
          have ho : W1.trace + W2.trace ≤ A.trace + B.trace :=
            hopt X A B ⟨fun _ _ _ => rfl, (ppsd_iff _).mpr (by rwa [pblock_eq])⟩
          linarith)
      (hl.2 ⟨W1, W2, by rw [← pblock_eq]; exact (ppsd_iff _).mp hPSD, rfl⟩)
    exact ⟨⟨W1, W2, by rw [← pblock_eq]; exact (ppsd_iff _).mp hPSD, heq.symm⟩,
      fun t ⟨A, B, hPA, ht⟩ => by
        have ho : W1.trace + W2.trace ≤ A.trace + B.trace :=
          hopt X A B ⟨fun _ _ _ => rfl, (ppsd_iff _).mpr (by rwa [pblock_eq])⟩
        linarith⟩

end Sub.S10219s48
