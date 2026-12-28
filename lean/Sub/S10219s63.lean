import Mathlib
import Audit.A10219
import Audit.A10219s63

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s63

open Audit.A10219 Audit.A10219s63 Matrix
variable {m n r : ℕ}

private def IsOrthogonalProjectionMatrix (P : RMat n n) (r : ℕ) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ P.trace = (r : ℝ)

private theorem cols_of_proj {P : RMat n n} (hp : IsOrthogonalProjectionMatrix P r) :
    r ≤ n ∧ ∃ W : RMat n r, frame W ∧ proj W = P := by
  classical
  obtain ⟨hs,hp,ht⟩ := hp
  have h : P.IsHermitian := by rw [isHermitian_iff_isSymm]; exact hs
  let U : RMat n n := h.eigenvectorUnitary
  let a := h.eigenvalues
  have hu : U * Uᵀ = 1 := Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property
  have hv : Uᵀ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  have he : Uᵀ * P * U = diagonal a := by
    have e := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at e
    exact e
  have hg : P = U * diagonal a * Uᵀ := by
    rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
      Matrix.mul_assoc, hu, Matrix.mul_one]
  have hsq : diagonal a * diagonal a = diagonal a := by
    rw [← he]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ, hu, Matrix.one_mul, ← Matrix.mul_assoc P P, hp]
  have heach (i : Fin n) : a i = 0 ∨ a i = 1 := by
    have z := congrArg (fun A : RMat n n => A i i) hsq
    simp only [diagonal_mul_diagonal, diagonal_apply_eq] at z
    have zz : a i * (a i - 1) = 0 := by rw [mul_sub, z, mul_one, sub_self]
    exact (mul_eq_zero.mp zz).imp_right sub_eq_zero.mp
  let S := Finset.univ.filter fun i => a i = 1
  have hc : S.card = r := by
    have e : ∑ i, a i = (r : ℝ) := h.trace_eq_sum_eigenvalues.symm.trans ht
    apply (Nat.cast_injective (R := ℝ))
    rw [← e]
    unfold S
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i _
    rcases heach i with hx | hx <;> simp [hx]
  let e : Fin r ≃ ↥S := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hc])
  let W : RMat n r := Matrix.of fun i k => U i (e k).val
  refine ⟨by rw [← hc]; simpa using Finset.card_le_univ S, W, ?_, ?_⟩
  · unfold frame
    ext i j
    change (Uᵀ * U) (e i).val (e j).val = _
    rw [hv, Matrix.one_apply, Matrix.one_apply]
    simp
  · rw [hg]
    ext i j
    rw [proj, Matrix.mul_apply, Matrix.mul_apply]
    let f := fun k => U i k * U j k
    have hw : (∑ k, W i k * Wᵀ k j) = ∑ k ∈ S, f k := by
      rw [Finset.sum_subtype S (fun k => Iff.rfl) f]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hw]
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_diagonal, transpose_apply]
    rcases heach k with hz | hz <;> simp [hz,f]

private theorem proj_of_cols {U : RMat n r} (hu : frame U) :
    IsOrthogonalProjectionMatrix (proj U) r := by
  unfold frame at hu
  unfold proj
  refine ⟨by rw [transpose_mul, transpose_transpose], ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]
  · rw [trace_mul_comm, hu, trace_one, Fintype.card_fin]

private theorem diag_row (U : RMat n r) (i : Fin n) : proj U i i = rowE U i := by
  simp [proj, Matrix.mul_apply, rowE, pow_two]

private theorem col_row {U : RMat n r} (hu : frame U) (i : Fin n) :
    mcVecNormSq (mcProjVec (proj U) i) = rowE U i := by
  obtain ⟨hs,hp,_⟩ := proj_of_cols hu
  have h (j : Fin n) : mcProjVec (proj U) i j = proj U j i := by
    simp [mcProjVec, mcMatVec, mcE, mul_ite]
  have e : mcVecNormSq (mcProjVec (proj U) i) = ((proj U)ᵀ * proj U) i i := by
    simp only [mcVecNormSq, h, Matrix.mul_apply, transpose_apply, pow_two]
  rw [e, hs, hp, diag_row]

private theorem coherence_rows {U : RMat n r} (hu : frame U) (hn : 0 < n) (hr : 0 < r) (t : ℝ) :
    mcCoherence n r (proj U) ≤ t ↔ ∀ i, rowE U i ≤ t * r / n := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold mcCoherence
  simp only [col_row hu]
  have e : {x : ℝ | ∃ i, x = rowE U i} = Set.range (rowE U) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact exists_congr fun _ => eq_comm
  rw [e, mul_comm, ← mul_div_assoc, div_le_iff₀ hr', ← le_div_iff₀ hn']
  exact csSup_le_iff (Finite.bddAbove_range _) (Set.range_nonempty _) |>.trans Set.forall_mem_range

private theorem unit_to_mc (i : Fin m) (j : Fin n) :
    mcRankOne i j = (unitEntry i j : RMat m n) := by
  funext a b
  by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [mcRankOne,mcOuter,mcE,unitEntry,ha,hb]

private theorem image_mc (U : RMat m r) (V : RMat n r) (i : Fin m) (j : Fin n) :
    mcCoordImage (proj U) (proj V) i j = tangentProj U V (unitEntry i j) := by
  exact congrArg (mcProjT (proj U) (proj V)) (unit_to_mc i j)

private theorem square_mc (X : RMat m n) : mcFrobSq X = energy X := by
  simp only [mcFrobSq, energy, pairing, pow_two]

private theorem mc_col_prod (P : RMat m m) (Q : RMat n n) (i : Fin m) (j : Fin n) :
    mcSub (mcAdd (mcOuter (mcProjVec P i) (mcE n j))
      (mcOuter (mcE m i) (mcProjVec Q j))) (mcOuter (mcProjVec P i) (mcProjVec Q j)) =
    (P * columnBasis i) * (columnBasis j)ᵀ + columnBasis i * (Q * columnBasis j)ᵀ -
      (P * columnBasis i) * (Q * columnBasis j)ᵀ := by
  funext a b
  simp [mcOuter, mcSub, mcAdd, mcProjVec, mcMatVec, mcE, Matrix.mul_apply, columnBasis]

theorem solution : Audit.A10219.claim_63 ↔ Audit.A10219s63.claim_1 := by
  constructor
  · intro h m n r hm hn hr hrm hrn u hu P Q hp hq tp tq hc i j
    obtain ⟨_,U,hU,he⟩ := cols_of_proj (P := Matrix.of P) (r := r) ⟨hp.1,hp.2,tp⟩
    obtain ⟨_,V,hV,hf⟩ := cols_of_proj (P := Matrix.of Q) (r := r) ⟨hq.1,hq.2,tq⟩
    have ep : P = (proj U : mcMat m m) := he.symm
    have eq : Q = (proj V : mcMat n n) := hf.symm
    subst P Q
    obtain ⟨cp,cq⟩ := max_le_iff.mp hc
    have ha : aZero U V u := ⟨(coherence_rows hU hm hr u).mp cp,
        (coherence_rows hV hn hr u).mp cq⟩
    obtain ⟨h1,h2,h3,h4⟩ := h m n r U V u hr hrm hrn hU hV hu ha i j
    rw [image_mc, mc_col_prod, unit_to_mc, square_mc, col_row hU, col_row hV]
    exact ⟨h1,h2,h2.symm.trans h3,h4⟩
  · intro h m n r U V u hr hrm hrn hU hV hu ha i j
    obtain ⟨hp,ht,hp'⟩ := proj_of_cols hU
    obtain ⟨hq,hs,hq'⟩ := proj_of_cols hV
    have hm := hr.trans_le hrm
    have hn := hr.trans_le hrn
    have t := h m n r hm hn hr hrm hrn u hu (proj U) (proj V) ⟨hp,ht⟩ ⟨hq,hs⟩ hp' hq'
      (max_le ((coherence_rows hU hm hr u).mpr ha.1) ((coherence_rows hV hn hr u).mpr ha.2)) i j
    rw [image_mc, mc_col_prod, unit_to_mc, square_mc, col_row hU, col_row hV] at t
    obtain ⟨h1,h2,h3,h4⟩ := t
    exact ⟨h1,h2,h2.trans h3,h4⟩

end Sub.S10219s63
