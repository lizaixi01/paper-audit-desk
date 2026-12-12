import Audit.A2192

set_option autoImplicit false

namespace Sub.S2503

open Audit.A2192 Classical

private lemma matAα_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) :
    (matAα G α).IsHermitian := by
  ext i j
  simp only [matAα, matDeg, matAdj, Matrix.conjTranspose_apply, star_trivial,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases h : i = j
  · subst h
    simp
  · have hji : j ≠ i := Ne.symm h
    simp only [if_neg h, if_neg hji, mul_zero, zero_add]
    congr 1
    by_cases hadj : G.Adj i j
    · simp [hadj, hadj.symm]
    · simp [hadj, mt SimpleGraph.Adj.symm hadj]

private lemma largestEig_eq_eigenvector_max {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    largestEig M = hM.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
  let i0 : Fin (Fintype.card (Fin n)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
  have hne0 : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  have hset : {μ : ℝ | M.charpoly.IsRoot μ} = Set.range hM.eigenvalues₀ := by
    ext μ
    simp only [Set.mem_setOf_eq, Set.mem_range, ← Polynomial.mem_roots hne0,
      hM.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map, Finset.mem_val,
      Finset.mem_univ, true_and, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  unfold largestEig
  rw [hset]
  apply le_antisymm
  · refine csSup_le ⟨hM.eigenvalues₀ i0, Set.mem_range_self i0⟩ ?_
    rintro μ ⟨j, rfl⟩
    exact hM.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  · exact le_csSup
      ⟨hM.eigenvalues₀ i0, by rintro μ ⟨j, rfl⟩; exact hM.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))⟩
      (Set.mem_range_self i0)

private lemma eigenvalues_le_largestEig {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (i : Fin n) :
    hM.eigenvalues i ≤ largestEig M := by
  rw [largestEig_eq_eigenvector_max hn hM]
  unfold Matrix.IsHermitian.eigenvalues
  exact hM.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))

private lemma rayleigh_le_largestEig {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (x : Fin n → ℝ) (hx : ∑ i : Fin n, x i ^ 2 = 1) :
    dotProduct x (Matrix.mulVec M x) ≤ largestEig M ∧
      (largestEig M ≤ dotProduct x (Matrix.mulVec M x) →
        Matrix.mulVec M x = largestEig M • x) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUUstar : U * U.transpose = 1 := by
    have := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hUstarU : U.transpose * U = 1 := by
    have := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hdiag : U.transpose * M * U = Matrix.diagonal hM.eigenvalues := by
    have := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.comp_id] using this
  let y : Fin n → ℝ := Matrix.mulVec U.transpose x
  have hUy : Matrix.mulVec U y = x := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, hUUstar, Matrix.one_mulVec]
  have hy_norm : ∑ i : Fin n, y i ^ 2 = 1 := by
    have hdot : dotProduct y y = dotProduct x x := by
      calc dotProduct y y
          = dotProduct (Matrix.mulVec U.transpose x) y := rfl
        _ = dotProduct y (Matrix.mulVec U.transpose x) := dotProduct_comm _ _
        _ = dotProduct (Matrix.vecMul y U.transpose) x := Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct x (Matrix.vecMul y U.transpose) := dotProduct_comm _ _
        _ = dotProduct x (Matrix.mulVec U y) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct x x := by rw [hUy]
    have h1 : dotProduct y y = ∑ i : Fin n, y i ^ 2 := by
      simp only [dotProduct, sq]
    have h2 : dotProduct x x = ∑ i : Fin n, x i ^ 2 := by
      simp only [dotProduct, sq]
    linarith
  have hray : dotProduct x (Matrix.mulVec M x) = ∑ i : Fin n, hM.eigenvalues i * y i ^ 2 := by
    calc dotProduct x (Matrix.mulVec M x)
        = dotProduct (Matrix.mulVec U y) (Matrix.mulVec M (Matrix.mulVec U y)) := by rw [hUy]
      _ = dotProduct (Matrix.mulVec M (Matrix.mulVec U y)) (Matrix.mulVec U y) := dotProduct_comm _ _
      _ = dotProduct (Matrix.vecMul (Matrix.mulVec M (Matrix.mulVec U y)) U) y :=
          Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct y (Matrix.vecMul (Matrix.mulVec M (Matrix.mulVec U y)) U) := dotProduct_comm _ _
      _ = dotProduct y (Matrix.mulVec U.transpose (Matrix.mulVec M (Matrix.mulVec U y))) := by
          rw [← Matrix.mulVec_transpose]
      _ = dotProduct y (Matrix.mulVec (U.transpose * M * U) y) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct y (Matrix.mulVec (Matrix.diagonal hM.eigenvalues) y) := by rw [hdiag]
      _ = ∑ i : Fin n, hM.eigenvalues i * y i ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ => by ring
  have hle : dotProduct x (Matrix.mulVec M x) ≤ largestEig M := by
    rw [hray]
    calc ∑ i : Fin n, hM.eigenvalues i * y i ^ 2
        ≤ ∑ i : Fin n, largestEig M * y i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (eigenvalues_le_largestEig hn hM i) (sq_nonneg _)
      _ = largestEig M * ∑ i : Fin n, y i ^ 2 := by rw [← Finset.mul_sum]
      _ = largestEig M := by rw [hy_norm, mul_one]
  refine ⟨hle, ?_⟩
  intro hge
  have hdiff_zero : ∑ i : Fin n, (largestEig M - hM.eigenvalues i) * y i ^ 2 = 0 := by
    have heq : dotProduct x (Matrix.mulVec M x) = largestEig M := le_antisymm hle hge
    rw [hray] at heq
    calc ∑ i : Fin n, (largestEig M - hM.eigenvalues i) * y i ^ 2
        = ∑ i : Fin n, (largestEig M * y i ^ 2 - hM.eigenvalues i * y i ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = largestEig M * (∑ i : Fin n, y i ^ 2) - ∑ i : Fin n, hM.eigenvalues i * y i ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = 0 := by rw [hy_norm, mul_one, heq, sub_self]
  have hterm_zero : ∀ i : Fin n, (largestEig M - hM.eigenvalues i) * y i ^ 2 = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg] at hdiff_zero
    · intro i
      exact hdiff_zero i (Finset.mem_univ i)
    · intro i _
      exact mul_nonneg (sub_nonneg.mpr (eigenvalues_le_largestEig hn hM i)) (sq_nonneg _)
  have hy_eig : ∀ i : Fin n, hM.eigenvalues i * y i = largestEig M * y i := by
    intro i
    have hi := hterm_zero i
    rw [mul_eq_zero, sq_eq_zero_iff] at hi
    rcases hi with hsub | hy0
    · rw [sub_eq_zero] at hsub
      rw [hsub]
    · rw [hy0, mul_zero, mul_zero]
  have hUy_diff : Matrix.mulVec U.transpose (Matrix.mulVec M x - largestEig M • x) = 0 := by
    calc Matrix.mulVec U.transpose (Matrix.mulVec M x - largestEig M • x)
        = Matrix.mulVec U.transpose (Matrix.mulVec M (Matrix.mulVec U y)) -
            largestEig M • Matrix.mulVec U.transpose x := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hUy]
      _ = Matrix.mulVec (U.transpose * M * U) y - largestEig M • y := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Matrix.mulVec (Matrix.diagonal hM.eigenvalues) y - largestEig M • y := by rw [hdiag]
      _ = 0 := by
          ext i
          simp only [Pi.sub_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [hy_eig i, sub_self]
  have hmul : Matrix.mulVec U (Matrix.mulVec U.transpose (Matrix.mulVec M x - largestEig M • x)) = 0 := by
    rw [hUy_diff, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, hUUstar, Matrix.one_mulVec, sub_eq_zero] at hmul
  exact hmul

private lemma matAα_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : Fin n) : 0 ≤ matAα G α i j := by
  simp only [matAα, matDeg, matAdj, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  refine add_nonneg (mul_nonneg hα0 ?_) (mul_nonneg (by linarith) ?_)
  · split_ifs <;> positivity
  · split_ifs <;> norm_num

theorem solution : Audit.A2192.claim_8 := by
  intro n G α u v w x hn hα0 hα1 huv huw Aα H lam0 hx_eig hxu hray_le
  have hG_herm : Aα.IsHermitian := matAα_isHermitian G α
  have hH_herm : (matAα H α).IsHermitian := matAα_isHermitian H α
  have hx_norm : ∑ i : Fin n, x i ^ 2 = 1 := hx_eig.1
  have hAα_ray : dotProduct x (Matrix.mulVec Aα x) = lam0 := by
    rw [hx_eig.2, dotProduct_smul, smul_eq_mul]
    have hxx : dotProduct x x = ∑ i : Fin n, x i ^ 2 := by simp [dotProduct, sq]
    rw [hxx, hx_norm, mul_one]
  have hlam_le_H : lam0 ≤ dotProduct x (Matrix.mulVec (matAα H α) x) := by
    simpa [hAα_ray] using hray_le
  have hH_ray := rayleigh_le_largestEig hn hH_herm x hx_norm
  have hlam0_le : lam0 ≤ largestEig (matAα H α) := le_trans hlam_le_H hH_ray.1
  by_contra hnot
  have hH_le_lam0 : largestEig (matAα H α) ≤ lam0 := le_of_not_gt hnot
  have hHeq : largestEig (matAα H α) = lam0 := le_antisymm hH_le_lam0 hlam0_le
  have hH_eig : Matrix.mulVec (matAα H α) x = lam0 • x := by
    rw [← hHeq]
    exact hH_ray.2 (by rw [hHeq]; exact hlam_le_H)
  -- Show 0 ≤ x v using |x|
  let ax : Fin n → ℝ := fun i => |x i|
  have hax_norm : ∑ i : Fin n, ax i ^ 2 = 1 := by
    simpa [ax, sq_abs] using hx_norm
  have hAα_le_abs : dotProduct x (Matrix.mulVec Aα x) ≤ dotProduct ax (Matrix.mulVec Aα ax) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hnonneg : 0 ≤ Aα i j := matAα_nonneg G hα0 hα1 i j
    have habs : x i * (Aα i j * x j) ≤ |x i| * (Aα i j * |x j|) := by
      have h1 : x i * x j ≤ |x i| * |x j| := by
        rw [← abs_mul]
        exact le_abs_self _
      nlinarith
    exact habs
  have hAα_ray_ax := rayleigh_le_largestEig hn hG_herm ax hax_norm
  have hax_eq : dotProduct ax (Matrix.mulVec Aα ax) = lam0 := by
    apply le_antisymm
    · exact hAα_ray_ax.1
    · rw [← hAα_ray]
      exact hAα_le_abs
  have hdiff_ax : (∑ i : Fin n, ∑ j : Fin n, Aα i j * (|x i| * |x j| - x i * x j)) = 0 := by
    have h1 : dotProduct ax (Matrix.mulVec Aα ax) - dotProduct x (Matrix.mulVec Aα x) = 0 := by
      rw [hax_eq, hAα_ray, sub_self]
    rw [← h1]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ax]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hterm_ax : Aα u v * (|x u| * |x v| - x u * x v) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg] at hdiff_ax
    · have hi := hdiff_ax u (Finset.mem_univ u)
      rw [Finset.sum_eq_zero_iff_of_nonneg] at hi
      · exact hi v (Finset.mem_univ v)
      · intro j _
        exact mul_nonneg (matAα_nonneg G hα0 hα1 u j) (sub_nonneg.mpr (by rw [← abs_mul]; exact le_abs_self _))
    · intro i _
      refine Finset.sum_nonneg fun j _ => ?_
      exact mul_nonneg (matAα_nonneg G hα0 hα1 i j) (sub_nonneg.mpr (by rw [← abs_mul]; exact le_abs_self _))
  have hAuv_pos : 0 < Aα u v := by
    have hne : u ≠ v := huv.ne
    simp only [Aα, matAα, matDeg, matAdj, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, if_neg hne, mul_zero, zero_add, SimpleGraph.adjMatrix_apply,
      if_pos huv, mul_one]
    linarith
  have hxv_nonneg : 0 ≤ x v := by
    rw [mul_eq_zero] at hterm_ax
    rcases hterm_ax with h0 | heq
    · linarith
    · rw [abs_of_pos hxu] at heq
      have habseq : |x v| = x v := by
        apply mul_left_cancel₀ (ne_of_gt hxu)
        linarith
      rw [← habseq]
      exact abs_nonneg _
  -- Compare row v of H and G
  have hvw : v ≠ w := by
    rintro rfl
    exact huw huv
  have hvu : v ≠ u := huv.ne.symm
  have hH_adj_v : ∀ z : Fin n, H.Adj v z ↔ G.Adj v z ∧ z ≠ u := by
    intro z
    simp only [H, swapEdge, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hvz, hrel⟩
      rcases hrel with (⟨hGvz, hnot1⟩ | ⟨hvu', _⟩) | (⟨hGzv, hnot2⟩ | ⟨hzu, hvw'⟩)
      · exact ⟨hGvz, fun h => hnot1 (by simp [h])⟩
      · exact absurd hvu' hvu
      · exact ⟨hGzv.symm, fun h => hnot2 (by simp [h])⟩
      · exact absurd hvw' hvw
    · rintro ⟨hGvz, hzu⟩
      refine ⟨hGvz.ne, Or.inl (Or.inl ⟨hGvz, fun h => ?_⟩)⟩
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hvu h1
      · exact hzu h2
  have hH_nf : H.neighborFinset v = (G.neighborFinset v).erase u := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, hH_adj_v z, and_comm]
  have hu_mem : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr huv.symm
  have hdeg_pos : 1 ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, hu_mem⟩
  have hdeg_H : H.degree v = G.degree v - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      hH_nf, Finset.card_erase_of_mem hu_mem]
  have hrow_diff : Matrix.mulVec (matAα G α) x v - Matrix.mulVec (matAα H α) x v =
      α * x v + (1 - α) * x u := by
    simp only [Matrix.mulVec, matAα, matDeg, matAdj, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    have hsplit : ∑ z : Fin n, ((α * (if v = z then (G.degree v : ℝ) else 0) +
        (1 - α) * (if G.Adj v z then (1 : ℝ) else 0)) * x z -
        (α * (if v = z then (H.degree v : ℝ) else 0) +
        (1 - α) * (if H.Adj v z then (1 : ℝ) else 0)) * x z) =
        ∑ z : Fin n, (if z = v then α * x v else 0) +
        ∑ z : Fin n, (if z = u then (1 - α) * x u else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzv : z = v
      · subst hzv
        have hzu : z ≠ u := hvu
        have hnotG : ¬ G.Adj z z := G.loopless.irrefl z
        have hnotH : ¬ H.Adj z z := H.loopless.irrefl z
        have hcast : (H.degree z : ℝ) = (G.degree z : ℝ) - 1 := by
          rw [hdeg_H, Nat.cast_sub hdeg_pos, Nat.cast_one]
        simp only [↓reduceIte, hnotG, hnotH, mul_zero, add_zero, hcast, hzu]
        ring
      · have hvz : v ≠ z := Ne.symm hzv
        simp only [if_neg hvz, if_neg hzv, mul_zero, zero_add]
        by_cases hzu : z = u
        · subst hzu
          have hnotH : ¬ H.Adj v z := by rw [hH_adj_v]; simp
          simp [huv.symm, hnotH]
        · have hiff : H.Adj v z ↔ G.Adj v z := by
            rw [hH_adj_v]
            simp [hzu]
          by_cases hGz : G.Adj v z
          · have hHz : H.Adj v z := hiff.mpr hGz
            simp only [hGz, hHz, ↓reduceIte]
            rw [if_neg hzu]
            ring
          · have hHz : ¬ H.Adj v z := by rw [hiff]; exact hGz
            simp only [hGz, hHz, ↓reduceIte]
            rw [if_neg hzu]
            ring
    dsimp only [dotProduct]
    rw [← Finset.sum_sub_distrib, hsplit]
    simp
  have hzero_diff : Matrix.mulVec (matAα G α) x v - Matrix.mulVec (matAα H α) x v = 0 := by
    have h1 : Matrix.mulVec Aα x v = lam0 * x v := congrFun hx_eig.2 v
    have h2 : Matrix.mulVec (matAα H α) x v = lam0 * x v := congrFun hH_eig v
    change Matrix.mulVec Aα x v - Matrix.mulVec (matAα H α) x v = 0
    rw [h1, h2, sub_self]
  rw [hrow_diff] at hzero_diff
  nlinarith

end Sub.S2503
