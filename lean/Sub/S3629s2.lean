import Mathlib
import Audit.A3629
import Audit.A3629s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3629s2

open Audit.A3629 Audit.A3629s2 Matrix

theorem pathCriterion {p : ℕ} (hp : 0 < p) (M : Matrix (Fin p) (Fin p) ℝ)
    (hs : M.IsSymm) : (graphOf M).Connected ↔ GraphIrredP M := by
  have rel : (graphOf M).Adj = (fun i j => i ≠ j ∧ M i j < 0) := by
    funext i j
    change (i ≠ j ∧ M i j < 0 ∧ M j i < 0) = _
    rw [hs.apply i j, and_self]
  constructor
  · intro hc i j
    rw [← rel, ← SimpleGraph.reachable_iff_reflTransGen]
    exact hc.preconnected i j
  · intro hg
    rw [SimpleGraph.connected_iff]
    refine ⟨fun i j => ?_, ⟨⟨0,hp⟩⟩⟩
    rw [SimpleGraph.reachable_iff_reflTransGen, rel]
    exact hg i j

theorem augmentEntries {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    augMat M (∑ i, AdjOf M i i) = augmentedLaplacian M := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [augMat, augmentedLaplacian, AdjOf, adjOf, Fin.isLt]

theorem truncSum {m n : ℕ} (hm : m ≤ n) (f : Fin m → ℝ) :
    (∑ i : Fin n, if h : i.val < m then f ⟨i.val, h⟩ else 0) = ∑ j, f j := by
  symm
  apply Finset.sum_of_injOn (Fin.castLE hm)
  · exact (Fin.castLE_injective hm).injOn
  · intro i _; exact Finset.mem_univ _
  · intro i _ hi
    have hn : ¬ i.val < m := fun h => hi ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩
    simp [hn]
  · intro i _; simp

theorem byValues {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (h : A.IsHermitian) (i : Fin p) :
    lamAsc A i = eigAsc h ⟨i.val,by simp⟩ := by
  have sorted : (Finset.univ.val.map h.eigenvalues).sort (· ≥ ·) = List.ofFn h.eigenvalues₀ := by
    simpa [h.roots_charpoly_eq_eigenvalues, Multiset.map_map, Function.comp_def] using
      h.sort_roots_charpoly_eq_eigenvalues₀
  have dual (s : Multiset ℝ) : s.sort (· ≤ ·) = (s.sort (· ≥ ·)).reverse := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
    · exact Multiset.pairwise_sort _ _
    · rw [List.pairwise_reverse]
      exact Multiset.pairwise_sort _ (· ≥ ·)
    · exact ((Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq, Multiset.sort_eq] :
           (↑(s.sort (· ≤ ·)) : Multiset ℝ) = ↑(s.sort (· ≥ ·))))).trans (List.reverse_perm _).symm
  have hi : i.val < Fintype.card (Fin p) := by simp
  unfold lamAsc
  rw [dif_pos h, dual, sorted, List.getElem?_reverse (by simpa using hi),
    List.length_ofFn, List.getElem?_ofFn, dif_pos (by omega)]
  apply congrArg h.eigenvalues₀
  apply Fin.ext
  simp [Fin.rev]
  <;> omega

theorem blocksChanged {p a b : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (s : Finset (Fin p))
    (r : Fin a ≃ {i // i ∈ s}) (t : Fin b ≃ {i // i ∈ sᶜ}) :
    schurMat M (fun i => (r i).1) (fun i => (t i).1) = (schurComp M s).submatrix r r := by
  change (subMat M s s).submatrix r r -
    (subMat M s sᶜ).submatrix r t * ((subMat M sᶜ sᶜ).submatrix t t)⁻¹ *
      (subMat M sᶜ s).submatrix t r = _
  rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

theorem reducedGround {n k : ℕ} (hm : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    schurMat (augmentedLaplacian M) (remEmbHat hm) (intEmbHat hm) = kronRedAug hm M := by
  have er : remEmbHat hm = fun i => (augBoundaryEquiv hm i).val := by
    funext i
    induction i using Fin.lastCases <;> simp [remEmbHat, augBoundaryEquiv, boundaryEmbed]
    rfl
  have et : intEmbHat hm = fun i => (augInteriorEquiv hm i).val := rfl
  rw [er, et, blocksChanged]
  rfl

theorem redPadding {n k : ℕ} (hm : k ≤ n) (M : Matrix (Fin k) (Fin k) ℝ) :
    augMat M (∑ i : Fin n, if h : i.val < k then AdjOf M ⟨i.val,h⟩ ⟨i.val,h⟩ else 0) =
    augmentedLaplacian M := by
  rw [truncSum hm (fun i => AdjOf M i i), augmentEntries]

theorem solution : Audit.A3629.claim_2 ↔ Audit.A3629s2.claim_1 := by
  constructor
  · intro h n k hm hkn hk Q hs hg
    have hi : IsIrreducibleLaplacian Q := ⟨hs.1,(pathCriterion (by omega) Q hs.1.1).mpr hg⟩
    obtain ⟨hi',hl',⟨hz,hpos,hinter⟩,heq⟩ := h n k hk hkn Q hi hs
    have hQ := isSymm_to_isHermitian hi.1.1
    have hA := isSymm_to_isHermitian hi'.1.1
    have red : schurMat Q (Fin.castLE hm) (intEmb hm) = kronRed hm Q := rfl
    dsimp only
    rw [augmentEntries Q, red, reducedGround, redPadding hm]
    refine ⟨⟨hl',(pathCriterion (by omega) _ hi'.1.1).mp hi'.2⟩,?_,heq⟩
    simp only [byValues _ hA,byValues _ hQ]
    refine ⟨hz,?_,hinter⟩
    rw [hz]
    exact hpos
  · intro h n k hk hkn Q hi hs
    have hg := (pathCriterion (by omega) _ hi.1.1).mp hi.2
    have hh := h n k hkn.le hkn hk Q hs hg
    have red : schurMat Q (Fin.castLE hkn.le) (intEmb hkn.le) = kronRed hkn.le Q := rfl
    dsimp only at hh
    rw [augmentEntries Q, red, reducedGround, redPadding hkn.le] at hh
    obtain ⟨⟨hl',hg'⟩,he,heq⟩ := hh
    have hQ := isSymm_to_isHermitian hi.1.1
    have hA := isSymm_to_isHermitian hl'.1.1
    simp only [byValues _ hA,byValues _ hQ] at he
    obtain ⟨hz,hpos,hinter⟩ := he
    rw [hz] at hpos
    exact ⟨⟨hl'.1,(pathCriterion (by omega) _ hl'.1.1).mpr hg'⟩,hl',⟨hz,hpos,hinter⟩,heq⟩

end Sub.S3629s2
