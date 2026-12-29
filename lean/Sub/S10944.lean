import Mathlib
import Audit.A2678

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10944

open Audit.A2678 Matrix Finset

def qbP {d : ℕ} (T : Mat d) (b : ℝ) : Prop :=
  ∀ x : Vec d, |(star x ⬝ᵥ T.mulVec x).re| ≤ b * (∑ i, Complex.normSq (x i))

def blockP {d : ℕ} (T : Mat d) (s : Fin d → Prop) [DecidablePred s] : Mat d :=
  Matrix.of fun i j => if s i ∧ s j then T i j else 0

theorem euclidSqP {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i, Complex.normSq (x i) := by
  simp only [EuclideanSpace.norm_sq_eq, Complex.normSq_eq_norm_sq]

theorem euclidNormP {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    ‖x‖ = Real.sqrt (∑ i, Complex.normSq (x i)) := by
  rw [← euclidSqP, Real.sqrt_sq (norm_nonneg _)]

open scoped InnerProductSpace in
theorem toQbP {d : ℕ} {T : Mat d} {b : ℝ} (pb : 0 ≤ b) (h : opBound T b) :
    qbP T b := by
  have bound (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖ = 1) : ‖T.toEuclideanLin u‖ ≤ b := by
    rw [euclidNormP]
    exact h u (by rw [← euclidSqP, hu, one_pow])
  have aux (u : EuclideanSpace ℂ (Fin d)) : ‖T.toEuclideanLin u‖ ≤ b * ‖u‖ := by
    by_cases h0 : u = 0
    · rw [h0, map_zero, norm_zero]
      exact mul_nonneg pb le_rfl
    have hp : 0 < ‖u‖ := norm_pos_iff.mpr h0
    have hu := bound ((‖u‖ : ℂ)⁻¹ • u) (by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne'])
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le,
      inv_mul_le_iff₀ hp, mul_comm] at hu
    exact hu
  intro x
  let u : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
  rw [dotProduct_comm]
  change |(⟪u, T.toEuclideanLin u⟫_ℂ).re| ≤ b * (∑ i, Complex.normSq (u i))
  rw [← euclidSqP]
  calc
    _ ≤ ‖⟪u, T.toEuclideanLin u⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u‖ * ‖T.toEuclideanLin u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (b * ‖u‖) := mul_le_mul_of_nonneg_left (aux u) (norm_nonneg _)
    _ = _ := by ring

theorem eigenQbP {d : ℕ} {T : Mat d} (ht : T.IsHermitian) {b : ℝ} (h : qbP T b)
    (i : Fin d) : |ht.eigenvalues i| ≤ b := by
  have hv := h (ht.eigenvectorBasis i)
  rw [← euclidSqP, ht.eigenvectorBasis.norm_eq_one i, one_pow, mul_one] at hv
  rw [ht.eigenvalues_eq i]
  exact hv

open scoped InnerProductSpace in
theorem ofQbP {d : ℕ} {T : Mat d} (ht : T.IsHermitian) {b : ℝ} (pb : 0 ≤ b)
    (h : qbP T b) : opBound T b := by
  let e := ht.eigenvectorBasis
  have eig (i : Fin d) : T.toEuclideanLin (e i) = (ht.eigenvalues i : ℂ) • e i := by
    apply PiLp.ext
    intro j
    simpa only [PiLp.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using!
      congrFun (ht.mulVec_eigenvectorBasis i) j
  intro x hx
  let u : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
  have hu : ‖u‖ ^ 2 = 1 := by rw [euclidSqP]; exact hx
  change Real.sqrt (∑ i, Complex.normSq ((T.toEuclideanLin u) i)) ≤ b
  rw [← euclidNormP, ← sq_le_sq₀ (norm_nonneg _) pb, ← e.sum_sq_norm_inner_left]
  calc
    _ ≤ ∑ i, b ^ 2 * ‖⟪u, e i⟫_ℂ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [(Matrix.isSymmetric_toEuclideanLin_iff.mpr ht) u (e i), eig,
          inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (abs_nonneg _) pb).mpr (eigenQbP ht h i)) (sq_nonneg _)
    _ = b ^ 2 := by rw [← Finset.mul_sum, e.sum_sq_norm_inner_left, hu, mul_one]

theorem pullP {n d : ℕ} (Q : Mat d) (u : Fin n ↪ Fin d) {b : ℝ} (h : qbP Q b) :
    qbP (Q.submatrix u u) b := by
  intro x
  let y : Vec d := Function.extend u x 0
  have hy (i : Fin n) : y (u i) = x i := u.injective.extend_apply x 0 i
  have hz (j : Fin d) (hj : j ∉ Set.range u) : y j = 0 :=
    Function.extend_apply' (f := u) x (0 : Vec d) j hj
  have mass : (∑ i, Complex.normSq (x i)) = ∑ j, Complex.normSq (y j) := by
    apply Fintype.sum_of_injective u u.injective
    · intro j hj
      simp [hz j hj]
    · intro i
      rw [hy]
  have act (i : Fin n) : ((Q.submatrix u u).mulVec x) i = (Q.mulVec y) (u i) := by
    simp only [Matrix.mulVec, dotProduct, submatrix_apply]
    apply Fintype.sum_of_injective u u.injective
    · intro j hj
      simp [hz j hj]
    · intro j
      rw [hy]
  have form : star x ⬝ᵥ (Q.submatrix u u).mulVec x = star y ⬝ᵥ Q.mulVec y := by
    simp only [dotProduct, Pi.star_apply]
    apply Fintype.sum_of_injective u u.injective
    · intro j hj
      simp [hz j hj]
    · intro i
      rw [hy, act]
  rw [form, mass]
  exact h y

theorem cutP {n : ℕ} (T : Mat n) (s : Fin n → Prop) [DecidablePred s] (x : Vec n) :
    star x ⬝ᵥ (blockP T s).mulVec x =
    star (fun i => if s i then x i else 0) ⬝ᵥ T.mulVec (fun i => if s i then x i else 0) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, blockP, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : s i <;> by_cases hj : s j <;> simp [hi, hj]

theorem cutQbP {n : ℕ} (T : Mat n) (s : Fin n → Prop) [DecidablePred s] {b : ℝ}
    (pb : 0 ≤ b) (h : qbP T b) : qbP (blockP T s) b := by
  intro x
  rw [cutP]
  refine le_trans (h _) (mul_le_mul_of_nonneg_left ?_ pb)
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : s i
  · simp [hi]
  · simpa [hi] using Complex.normSq_nonneg (x i)

theorem blockHermP {n : ℕ} {T : Mat n} (ht : T.IsHermitian) (s : Fin n → Prop)
    [DecidablePred s] : (blockP T s).IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply]
  by_cases hi : s i <;> by_cases hj : s j <;> simp [blockP, hi, hj, ht.apply]

theorem defectP {n : ℕ} {A : Mat n} (h : A.IsHermitian)
    (hb : ∀ i, |h.eigenvalues i| ≤ 1) :
    ∃ D : Mat n, D.IsHermitian ∧ A * D = D * A ∧ A * A + D * D = 1 := by
  let U := Unitary.conjStarAlgAut ℂ (Mat n) h.eigenvectorUnitary
  let f : Fin n → ℂ := fun i => (h.eigenvalues i : ℂ)
  let g : Fin n → ℂ := fun i => (Real.sqrt (1 - h.eigenvalues i ^ 2) : ℂ)
  have hA : A = U (diagonal f) := h.spectral_theorem
  refine ⟨U (diagonal g), ?_, ?_, ?_⟩
  · change star (U (diagonal g)) = _
    rw [← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
    have hg : star g = g := by funext i; simp [g]
    rw [hg]
  · rw [hA, ← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    funext i
    exact mul_comm _ _
  · rw [hA, ← map_mul, ← map_mul, ← map_add, diagonal_mul_diagonal,
      diagonal_mul_diagonal, diagonal_add]
    have he : (fun i => f i * f i + g i * g i) = (fun _ => (1 : ℂ)) := by
      funext i
      obtain ⟨hl, hu⟩ := abs_le.mp (hb i)
      have hp : 0 ≤ 1 - h.eigenvalues i ^ 2 := by nlinarith
      simp only [f, g, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hp,
        Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [he, diagonal_one, map_one]

theorem dilateP {n : ℕ} {A : Mat n} (h : A.IsHermitian) (d : ∀ i, A i i = 0)
    (hb : ∀ i, |h.eigenvalues i| ≤ 1) :
    ∃ (Q : Mat (2*n)) (u v : Fin n ↪ Fin (2*n)),
      Q.IsHermitian ∧ Q * Q = Q ∧ (∀ i, Q i i = 1/2) ∧
      (∀ i j, Q (u i) (u j) = ((1 : Mat n) i j + A i j) / 2) ∧
      (∀ i j, Q (v i) (v j) = ((1 : Mat n) i j - A i j) / 2) := by
  obtain ⟨D,hD,hc,hs⟩ := defectP h hb
  let B := fromBlocks A D D (-A)
  have hB : B.IsHermitian := h.fromBlocks hD.eq h.neg
  have hBB : B * B = 1 := by
    unfold B
    rw [fromBlocks_multiply, neg_mul, neg_mul, mul_neg, mul_neg, neg_neg, hc, hs,
      add_comm (D * D), hs, add_neg_cancel, fromBlocks_one]
  let P := (1/2 : ℂ) • (1 + B)
  have hp : P.IsHermitian :=
    (isHermitian_one.add hB).smul (by rw [isSelfAdjoint_iff]; simp)
  have hpp : P * P = P := by
    have h2 : (1 + B) * (1 + B) = (1 + B) + (1 + B) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, hBB, add_comm B]
    unfold P
    rw [Matrix.smul_mul, Matrix.mul_smul, h2, smul_add, ← add_smul,
        show (1/2 : ℂ) + 1/2 = 1 by norm_num, one_smul]
  let e : (Fin n ⊕ Fin n) ≃ Fin (2*n) := finSumFinEquiv.trans (finCongr (two_mul n).symm)
  refine ⟨P.submatrix e.symm e.symm, ⟨fun i => e (.inl i), e.injective.comp Sum.inl_injective⟩,
    ⟨fun i => e (.inr i), e.injective.comp Sum.inr_injective⟩, hp.submatrix _, ?_, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, hpp]
  · intro i
    rw [submatrix_apply]
    cases e.symm i with
    | inl j => simp [P, B, d]
    | inr j => simp [P, B, d]
  · intro i j
    change P (e.symm (e (.inl i))) (e.symm (e (.inl j))) = _
    by_cases hij : i = j <;> simp [P, B, Matrix.one_apply, hij] <;> ring
  · intro i j
    change P (e.symm (e (.inr i))) (e.symm (e (.inr j))) = _
    by_cases hij : i = j <;> simp [P, B, Matrix.one_apply, hij] <;> ring

theorem massDotP {n : ℕ} (x : Vec n) :
    (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
  simp [dotProduct, Complex.re_sum, ← Complex.normSq_eq_conj_mul_self]

theorem projBoundP {d : ℕ} {Q : Mat d} (h : Q.IsHermitian) (p : Q * Q = Q) :
    qbP Q 1 := by
  intro x
  let y := Q.mulVec x
  have z : star y ⬝ᵥ y = star x ⬝ᵥ y := by
    unfold y
    rw [star_mulVec, h.eq, ← dotProduct_mulVec, mulVec_mulVec, p]
  have w : star y ⬝ᵥ x = star x ⬝ᵥ y := by
    unfold y
    rw [star_mulVec, h.eq, ← dotProduct_mulVec]
  have nonneg (v : Vec d) : 0 ≤ (star v ⬝ᵥ v).re := by
    rw [massDotP]
    exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have u := nonneg (x - y)
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, z, w] at u
  simp only [Complex.sub_re] at u
  change |(star x ⬝ᵥ y).re| ≤ _
  rw [abs_of_nonneg (z ▸ nonneg y : 0 ≤ (star x ⬝ᵥ y).re), one_mul, ← massDotP]
  linarith

theorem midP {n : ℕ} {D H : Mat n} {ε : ℝ}
    (pe : 0 < ε) (hu : qbP (((2 : ℝ)⁻¹) • (D + H)) ((1 + ε)/2))
    (hv : qbP (((2 : ℝ)⁻¹) • (D - H)) ((1 + ε)/2))
    (sd : Fin n → Prop) [DecidablePred sd] (hd : D = blockP 1 sd)
    (hh : H = blockP H sd) : qbP H ε := by
  intro x
  let y : Vec n := fun i => if sd i then x i else 0
  have ey : D.mulVec y = y := by
    rw [hd]
    ext i
    by_cases hi : sd i
    · change (∑ j, blockP (1 : Mat n) sd i j * y j) = y i
      rw [sum_eq_single i]
      · simp [blockP, hi]
      · intro j _ hj
        simp [blockP, Matrix.one_apply, Ne.symm hj]
      · simp
    · simp [blockP, mulVec, dotProduct, hi, y]
  have hm : (∑ i, Complex.normSq (y i)) ≤ ∑ i, Complex.normSq (x i) := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : sd i
    · simp [y, hi]
    · simp [y, hi, Complex.normSq_nonneg]
  have he : star x ⬝ᵥ H.mulVec x = star y ⬝ᵥ H.mulVec y := by
    conv_lhs => rw [hh]
    exact cutP H sd x
  have a := (abs_le.mp (hu y)).2
  have b := (abs_le.mp (hv y)).2
  simp only [smul_mulVec, add_mulVec, sub_mulVec, ey, dotProduct_smul,
    dotProduct_add, dotProduct_sub, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.sub_re, massDotP] at a b
  have hle := mul_le_mul_of_nonneg_left hm pe.le
  rw [he, abs_le]
  constructor <;> linarith

-- [REPAIR] PROOF_COMPLETION: L15–20 cite the reduction. We prove it here by dilation, a common refinement of the two colorings, and rescaling, with no added hypotheses.
theorem unitP (r : {ε : ℝ // 0 < ε} → ℕ)
    (hyp : ∀ (n : ℕ) (Q : Mat (2*n)), Q.IsHermitian → Q * Q = Q → (∀ i, Q i i = 1/2) →
      ∀ ε, isPaving Q (r ε) ((1 + ε.val)/2))
    {n : ℕ} {T : Mat n} (ht : T.IsHermitian) (hd : ∀ i, T i i = 0)
    (h : qbP T 1) (ε : {ε : ℝ // 0 < ε}) :
    ∃ c : Fin n → Fin (r ε ^ 2), ∀ j, qbP (blockP T (fun i => c i = j)) ε.val := by
  obtain ⟨Q, u, v, hq, hp, hdiag, hu, hv⟩ := dilateP ht hd (eigenQbP ht h)
  obtain ⟨a, ha⟩ := hyp n Q hq hp hdiag ε
  have bound (k : Fin (r ε)) :
      qbP (blockP Q (fun i => a i = k)) ((1 + ε.val)/2) := by
    have tmp := ha k 1 zero_le_one (ofQbP hq zero_le_one (projBoundP hq hp))
    rw [mul_one] at tmp
    exact toQbP (by have := ε.property; positivity) tmp
  let e : (Fin (r ε) × Fin (r ε)) ≃ Fin (r ε ^ 2) :=
    finProdFinEquiv.trans (finCongr (by rw [pow_two]))
  let c := fun i : Fin n => e (a (u i), a (v i))
  refine ⟨c, fun j => ?_⟩
  let s := fun i : Fin n => c i = j
  change qbP (blockP T s) ε.val
  have sub (i : Fin n) (hi : s i) : a (u i) = (e.symm j).1 ∧ a (v i) = (e.symm j).2 := by
    have hh : (a (u i), a (v i)) = e.symm j := e.eq_symm_apply.mpr hi
    exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  have pos : 0 ≤ (1 + ε.val)/2 := by have := ε.property; positivity
  have upper := cutQbP _ s pos (pullP _ u (bound (e.symm j).1))
  have lower := cutQbP _ s pos (pullP _ v (bound (e.symm j).2))
  have xu : blockP ((blockP Q (fun i => a i = (e.symm j).1)).submatrix u u) s =
      ((2 : ℝ)⁻¹) • (blockP 1 s + blockP T s) := by
    ext i k
    by_cases hi : s i
    · by_cases hk : s k
      · simp [blockP, hi, hk, (sub i hi).1, (sub k hk).1, hu, Complex.real_smul]
        <;> ring
      · simp [blockP, hk]
    · simp [blockP, hi]
  have xv : blockP ((blockP Q (fun i => a i = (e.symm j).2)).submatrix v v) s =
      ((2 : ℝ)⁻¹) • (blockP 1 s - blockP T s) := by
    ext i k
    by_cases hi : s i
    · by_cases hk : s k
      · simp [blockP, hi, hk, (sub i hi).2, (sub k hk).2, hv, Complex.real_smul]
        <;> ring
      · simp [blockP, hk]
    · simp [blockP, hi]
  rw [xu] at upper
  rw [xv] at lower
  refine midP ε.property upper lower s rfl ?_
  ext i k
  by_cases hi : s i <;> by_cases hk : s k <;> simp [blockP, hi, hk]

theorem rescaleQbP {d : ℕ} {T : Mat d} {b : ℝ} (h : qbP T b) {a : ℝ} (ha : 0 ≤ a) :
    qbP (a • T) (a * b) := by
  intro x
  simp only [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg ha]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) ha

theorem prove_claim_28 : claim_28 := by
  classical
  intro r hyp n T ht hd ε
  obtain ⟨c₀, _⟩ := unitP r hyp (n := n) (T := 0) (by simp) (by simp)
    (by
      intro x
      simp only [zero_mulVec, dotProduct_zero, Complex.zero_re, abs_zero, one_mul]
      exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) ε
  by_contra fail
  unfold isPaving at fail
  push Not at fail
  choose j b nb hT bad using fail
  -- There are only finitely many colorings. At the smallest failed bound,
  -- a single successful coloring also works at its own allegedly failed bound.
  obtain ⟨c, _, hmin⟩ := Finset.exists_min_image Finset.univ b ⟨c₀, Finset.mem_univ c₀⟩
  have good : ∃ f : Fin n → Fin (r ε ^ 2), ∀ k, qbP (blockP T (fun i => f i = k)) (ε.val * b c) := by
    have hb := toQbP (nb c) (hT c)
    rcases (nb c).eq_or_lt with hz | hp
    · refine ⟨c₀, fun k => ?_⟩
      rw [← hz, mul_zero]
      rw [← hz] at hb
      exact cutQbP _ _ le_rfl hb
    · have normed := rescaleQbP hb (inv_nonneg.mpr hp.le)
      rw [inv_mul_cancel₀ hp.ne'] at normed
      obtain ⟨f, hf⟩ := unitP r hyp (ht.smul (k := (b c)⁻¹) (by simp [IsSelfAdjoint]))
        (fun i => by simp [hd]) normed ε
      refine ⟨f, fun k => ?_⟩
      have hm : blockP ((b c)⁻¹ • T) (fun i => f i = k) =
          (b c)⁻¹ • blockP T (fun i => f i = k) := by
        ext i l
        simp [blockP, smul_ite]
      have hu := rescaleQbP (hf k) hp.le
      rw [hm, smul_inv_smul₀ hp.ne', mul_comm] at hu
      exact hu
  obtain ⟨f, hf⟩ := good
  apply bad f
  apply ofQbP (blockHermP ht (fun i => f i = j f)) (mul_nonneg ε.property.le (nb f))
  intro x
  refine (hf (j f) x).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (hmin f (Finset.mem_univ _)) ε.property.le
  · exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

end Sub.S10944
