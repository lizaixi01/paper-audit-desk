import Audit.A4849
import Mathlib.Data.List.GetD
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Star

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5184

open Matrix
open scoped NNReal


variable {V : Type*} [Fintype V] [DecidableEq V]

lemma inner_lin_eq_sum (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ V) :
    inner ℝ x (Matrix.toEuclideanLin A x) =
      ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i *
        (inner ℝ (((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
          finrank_euclideanSpace) i) x) ^ 2 := by
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A
  let hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
  change inner ℝ x (T x) = ∑ i, hT.eigenvalues
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) i * (inner ℝ (b i) x) ^ 2
  nth_rewrite 2 [← b.sum_repr x]
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right,
    hT.apply_eigenvectorBasis, b.repr_apply_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [b, hT.apply_eigenvectorBasis, real_inner_smul_right, real_inner_comm,
    RCLike.ofReal_real_eq_id, id_eq]
  ring

lemma sum_sq_inner_eigenbasis (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ V) :
    (∑ i : Fin (Fintype.card V),
      (inner ℝ (((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
        finrank_euclideanSpace) i) x) ^ 2) = ‖x‖ ^ 2 := by
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A
  let hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
  exact b.sum_sq_inner_right x



variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def eigenList (M : Matrix V V ℝ) (hM : M.IsHermitian) : List ℝ :=
  (Finset.univ.val.map hM.eigenvalues).sort (fun a b => b ≤ a)

lemma eigenList_eq_ofFn (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    eigenList M hM = List.ofFn hM.eigenvalues₀ := by
  classical
  have hsort : (eigenList M hM).SortedGE := by
    unfold eigenList
    exact List.Pairwise.sortedGE (Multiset.pairwise_sort _ (fun a b => b ≤ a))
  have hsorted : (List.ofFn hM.eigenvalues₀).SortedGE :=
    List.sortedGE_ofFn_iff.mpr hM.eigenvalues₀_antitone
  apply List.Perm.eq_of_sortedGE hsort hsorted
  apply Multiset.coe_eq_coe.mp
  let e : V ≃ Fin (Fintype.card V) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  have he : hM.eigenvalues = hM.eigenvalues₀ ∘ e := by
    funext i
    simp [Matrix.IsHermitian.eigenvalues, e]
  have hu : Multiset.map e (Finset.univ.val : Multiset V) =
      (Finset.univ.val : Multiset (Fin (Fintype.card V))) :=
    Multiset.map_univ_val_equiv e
  calc
    ↑(eigenList M hM) = Multiset.map hM.eigenvalues Finset.univ.val :=
      Multiset.sort_eq _ _
    _ = Multiset.map (hM.eigenvalues₀ ∘ e) (Finset.univ.val : Multiset V) := by
      rw [he]
    _ = Multiset.map hM.eigenvalues₀
        (Multiset.map e (Finset.univ.val : Multiset V)) :=
      (Multiset.map_map _ _ _).symm
    _ = Multiset.map hM.eigenvalues₀ (Finset.univ.val : Multiset (Fin (Fintype.card V))) := by
      rw [hu]
    _ = ↑(List.ofFn hM.eigenvalues₀) := by
      rw [List.ofFn_eq_map, Finset.val_univ_fin]
      rfl



variable {V : Type*} [Fintype V] [DecidableEq V]

lemma eigenList_length (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    (eigenList M hM).length = Fintype.card V := by
  simp [eigenList, Multiset.length_sort]

noncomputable def lambdaK (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (k : Fin (Fintype.card V)) : ℝ :=
  (eigenList M hM).get (by rw [eigenList_length]; exact k)

noncomputable def lambdaK' (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (k : Fin (Fintype.card V)) : ℝ :=
  (eigenList M hM).getD k.val 0

lemma val_cast_fin {n m : ℕ} (h : n = m) (i : Fin n) :
    (cast (congrArg Fin h) i).val = i.val := by
  cases h
  rfl

lemma lambdaK_eq_lambdaK' (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (k : Fin (Fintype.card V)) :
    lambdaK M hM k = lambdaK' M hM k := by
  unfold lambdaK lambdaK'
  rw [List.get_eq_getElem, List.getD_eq_getElem _ _ (by rw [eigenList_length]; exact k.isLt)]
  congr 1
  exact val_cast_fin (eigenList_length M hM).symm k

lemma lambdaK_eq_eigenvalues₀ (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (k : Fin (Fintype.card V)) :
    lambdaK M hM k = hM.eigenvalues₀ k := by
  rw [lambdaK_eq_lambdaK', lambdaK', eigenList_eq_ofFn]
  rw [List.getD_eq_getElem _ _ (by simpa using k.isLt), List.getElem_ofFn]



variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def eb (A : Matrix V V ℝ) (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))

noncomputable def topSpan (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (m : ℕ) (hm : m ≤ Fintype.card V) : Submodule ℝ (EuclideanSpace ℝ V) :=
  Submodule.span ℝ (Set.range fun i : Fin m => eb A hA (Fin.castLE hm i))

lemma finrank_topSpan (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (m : ℕ) (hm : m ≤ Fintype.card V) :
    Module.finrank ℝ (topSpan A hA m hm) = m := by
  unfold topSpan
  rw [finrank_span_eq_card]
  · simp
  · exact ((eb A hA).orthonormal.comp _ (Fin.castLE_injective hm)).linearIndependent

lemma coord_eq_zero_of_mem_topSpan (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (m : ℕ) (hm : m ≤ Fintype.card V) (x : EuclideanSpace ℝ V)
    (hx : x ∈ topSpan A hA m hm) (j : Fin (Fintype.card V))
    (hj : m ≤ j.val) : inner ℝ (eb A hA j) x = 0 := by
  let f : EuclideanSpace ℝ V →ₗ[ℝ] ℝ :=
    { toFun := fun y => inner ℝ (eb A hA j) y
      map_add' := by intros; simp [inner_add_right]
      map_smul' := by intros; simp [real_inner_smul_right] }
  have hsub : topSpan A hA m hm ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    dsimp [f]
    apply (eb A hA).inner_eq_zero
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castLE] at hv
    omega
  exact LinearMap.mem_ker.mp (hsub hx)



variable {V : Type*} [Fintype V] [DecidableEq V]

lemma inner_eq_sum_eb (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ V) :
    inner ℝ x (Matrix.toEuclideanLin A x) =
      ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i *
        (inner ℝ (eb A hA i) x) ^ 2 :=
  inner_lin_eq_sum A hA x

lemma sum_sq_inner_eb (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ V) :
    (∑ i : Fin (Fintype.card V), (inner ℝ (eb A hA i) x) ^ 2) = ‖x‖ ^ 2 :=
  sum_sq_inner_eigenbasis A hA x

lemma inner_ge_of_coords_zero_after (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (k : Fin (Fintype.card V)) (x : EuclideanSpace ℝ V)
    (hzero : ∀ j : Fin (Fintype.card V), k < j → inner ℝ (eb A hA j) x = 0) :
    hA.eigenvalues₀ k * ‖x‖ ^ 2 ≤ inner ℝ x (Matrix.toEuclideanLin A x) := by
  rw [inner_eq_sum_eb A hA, ← sum_sq_inner_eb A hA, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hik : i ≤ k
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hik) (sq_nonneg _)
  · have hz := hzero i (lt_of_not_ge hik)
    simp [hz]

lemma inner_le_of_coords_zero_before (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (k : Fin (Fintype.card V)) (x : EuclideanSpace ℝ V)
    (hzero : ∀ i : Fin k.val, inner ℝ (eb A hA (Fin.castLE (Nat.le_of_lt k.isLt) i)) x = 0) :
    inner ℝ x (Matrix.toEuclideanLin A x) ≤ hA.eigenvalues₀ k * ‖x‖ ^ 2 := by
  rw [inner_eq_sum_eb A hA, ← sum_sq_inner_eb A hA, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hik : i.val < k.val
  · have hz := hzero ⟨i.val, hik⟩
    have hcast : Fin.castLE k.isLt.le ⟨i.val, hik⟩ = i := Fin.ext rfl
    rw [hcast] at hz
    simp [hz]
  · exact mul_le_mul_of_nonneg_right
      (hA.eigenvalues₀_antitone (show k ≤ i from Nat.le_of_not_gt hik)) (sq_nonneg _)



variable {V : Type*} [Fintype V] [DecidableEq V]

lemma exists_unit_of_ne_bot (S : Submodule ℝ (EuclideanSpace ℝ V)) (hS : S ≠ ⊥) :
    ∃ x : S, ‖x‖ = 1 := by
  obtain ⟨x, hxS, hx⟩ := (Submodule.ne_bot_iff S).mp hS
  let xs : S := ⟨x, hxS⟩
  have hxpos : 0 < ‖xs‖ := norm_pos_iff.mpr (by simpa [xs] using hx)
  refine ⟨‖xs‖⁻¹ • xs, ?_⟩
  simp [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hxpos, hxpos.ne']
  exact inv_mul_cancel₀ hxpos.ne'

lemma exists_unit_inner_ge (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (k : Fin (Fintype.card V)) (S : Submodule ℝ (EuclideanSpace ℝ V))
    (hS : Module.finrank ℝ S = Fintype.card V - k.val) :
    ∃ x : S, ‖x‖ = 1 ∧ hA.eigenvalues₀ k ≤
      inner ℝ (x : EuclideanSpace ℝ V) (Matrix.toEuclideanLin A x) := by
  let m := k.val + 1
  have hm : m ≤ Fintype.card V := by dsimp [m]; omega
  let T := topSpan A hA m hm
  let U : Submodule ℝ (EuclideanSpace ℝ V) := S ⊔ T
  let I : Submodule ℝ (EuclideanSpace ℝ V) := S ⊓ T
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S T
  change Module.finrank ℝ U + Module.finrank ℝ I =
    Module.finrank ℝ S + Module.finrank ℝ T at hdim
  have hsup : Module.finrank ℝ U ≤ Fintype.card V := by
    simpa only [finrank_euclideanSpace] using (Submodule.finrank_le (s := U))
  have hT : Module.finrank ℝ T = m := finrank_topSpan A hA m hm
  have hI : 0 < Module.finrank ℝ I := by
    rw [hS, hT] at hdim
    dsimp [m] at hdim
    omega
  have hIne : I ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨u, hu⟩ := exists_unit_of_ne_bot I hIne
  let us : S := ⟨u, u.property.1⟩
  refine ⟨us, hu, ?_⟩
  have hb : hA.eigenvalues₀ k * ‖u‖ ^ 2 ≤
      inner ℝ (u : EuclideanSpace ℝ V) (Matrix.toEuclideanLin A u) := by
    apply inner_ge_of_coords_zero_after A hA k u
    intro j hj
    apply coord_eq_zero_of_mem_topSpan A hA m hm u u.property.2 j
    dsimp [m]
    omega
  simpa [us, hu] using hb



variable {V : Type*} [Fintype V] [DecidableEq V]

lemma exists_unit_inner_le (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (k : Fin (Fintype.card V)) (S : Submodule ℝ (EuclideanSpace ℝ V))
    (hS : Module.finrank ℝ S = k.val + 1) :
    ∃ x : S, ‖x‖ = 1 ∧
      inner ℝ (x : EuclideanSpace ℝ V) (Matrix.toEuclideanLin A x) ≤
        hA.eigenvalues₀ k := by
  by_contra h
  push_neg at h
  have hstrict : ∀ z : S, z ≠ 0 →
      hA.eigenvalues₀ k * ‖z‖ ^ 2 <
        inner ℝ (z : EuclideanSpace ℝ V) (Matrix.toEuclideanLin A z) := by
    intro z hz
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : S := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, norm_inv, abs_of_pos hzpos, hzpos.ne']
      exact inv_mul_cancel₀ hzpos.ne'
    have hhu := h u hu
    have hscale : inner ℝ (u : EuclideanSpace ℝ V) (Matrix.toEuclideanLin A u) =
        (‖z‖⁻¹) ^ 2 * inner ℝ (z : EuclideanSpace ℝ V) (Matrix.toEuclideanLin A z) := by
      simp [u, map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hscale] at hhu
    have hzsq : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero hzpos.ne'
    calc
      hA.eigenvalues₀ k * ‖z‖ ^ 2 <
          ((‖z‖⁻¹) ^ 2 * inner ℝ (z : EuclideanSpace ℝ V)
            (Matrix.toEuclideanLin A z)) * ‖z‖ ^ 2 :=
        mul_lt_mul_of_pos_right hhu hzsq
      _ = inner ℝ (z : EuclideanSpace ℝ V) (Matrix.toEuclideanLin A z) := by
        field_simp
  let f : S →ₗ[ℝ] (Fin k.val → ℝ) :=
    { toFun := fun x i => inner ℝ
        (eb A hA (Fin.castLE (Nat.le_of_lt k.isLt) i)) (x : EuclideanSpace ℝ V)
      map_add' := by
        intro x y
        funext i
        simp [inner_add_right]
      map_smul' := by
        intro a x
        funext i
        simp [real_inner_smul_right] }
  have hf : Function.Injective f := by
    intro x y hxy
    let z : S := x - y
    have hfz : f z = 0 := by
      dsimp [z]
      rw [map_sub, hxy, sub_self]
    have hz : z = 0 := by
      by_contra hzne
      have hs := hstrict z hzne
      have hb := inner_le_of_coords_zero_before A hA k (z : EuclideanSpace ℝ V)
        (fun i => congrFun hfz i)
      exact (not_lt_of_ge hb) hs
    exact sub_eq_zero.mp hz
  have hdim := LinearMap.finrank_le_finrank_of_injective hf
  rw [hS, Module.finrank_fin_fun] at hdim
  omega



variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def lastIdx (hn : 0 < Fintype.card V) : Fin (Fintype.card V) :=
  ⟨Fintype.card V - 1, by omega⟩

noncomputable def firstIdx (hn : 0 < Fintype.card V) : Fin (Fintype.card V) :=
  ⟨0, hn⟩

lemma inner_ge_min (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hn : 0 < Fintype.card V) (x : EuclideanSpace ℝ V) :
    hA.eigenvalues₀ (lastIdx hn) * ‖x‖ ^ 2 ≤
      inner ℝ x (Matrix.toEuclideanLin A x) := by
  rw [inner_eq_sum_eb A hA, ← sum_sq_inner_eb A hA, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply hA.eigenvalues₀_antitone
  apply Fin.mk_le_mk.mpr
  change i.val ≤ Fintype.card V - 1
  omega

lemma inner_le_max (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hn : 0 < Fintype.card V) (x : EuclideanSpace ℝ V) :
    inner ℝ x (Matrix.toEuclideanLin A x) ≤
      hA.eigenvalues₀ (firstIdx hn) * ‖x‖ ^ 2 := by
  rw [inner_eq_sum_eb A hA, ← sum_sq_inner_eb A hA, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact hA.eigenvalues₀_antitone (show firstIdx hn ≤ i from by
    apply Fin.mk_le_mk.mpr
    simp [firstIdx])

lemma weyl_lower (A E : Matrix V V ℝ) (hA : A.IsHermitian) (hE : E.IsHermitian)
    (k : Fin (Fintype.card V)) :
    hA.eigenvalues₀ k + hE.eigenvalues₀ (lastIdx (by have := k.isLt; omega)) ≤
      (hA.add hE).eigenvalues₀ k := by
  have hn : 0 < Fintype.card V := by have := k.isLt; omega
  let m := k.val + 1
  have hm : m ≤ Fintype.card V := by dsimp [m]; omega
  let S := topSpan A hA m hm
  have hS : Module.finrank ℝ S = k.val + 1 := finrank_topSpan A hA m hm
  obtain ⟨x, hxnorm, hx⟩ := exists_unit_inner_le (A + E) (hA.add hE) k S hS
  have hxnormE : ‖(x : EuclideanSpace ℝ V)‖ = 1 := hxnorm
  have hxA : hA.eigenvalues₀ k ≤ inner ℝ (x : EuclideanSpace ℝ V)
      (Matrix.toEuclideanLin A x) := by
    have hb := inner_ge_of_coords_zero_after A hA k (x : EuclideanSpace ℝ V) (by
      intro j hj
      apply coord_eq_zero_of_mem_topSpan A hA m hm x x.property j
      dsimp [m]
      omega)
    rw [hxnormE] at hb
    simpa using hb
  have hxE := inner_ge_min E hE hn (x : EuclideanSpace ℝ V)
  rw [hxnormE] at hxE
  simp only [one_pow, mul_one] at hxE
  have hsum : inner ℝ (x : EuclideanSpace ℝ V) (Matrix.toEuclideanLin (A + E) x) =
      inner ℝ (x : EuclideanSpace ℝ V) (Matrix.toEuclideanLin A x) +
        inner ℝ (x : EuclideanSpace ℝ V) (Matrix.toEuclideanLin E x) := by
    simp [map_add, inner_add_right]
  rw [hsum] at hx
  linarith

lemma weyl_upper (A E : Matrix V V ℝ) (hA : A.IsHermitian) (hE : E.IsHermitian)
    (k : Fin (Fintype.card V)) :
    (hA.add hE).eigenvalues₀ k ≤
      hA.eigenvalues₀ k + hE.eigenvalues₀ (firstIdx (by have := k.isLt; omega)) := by
  have hn : 0 < Fintype.card V := by have := k.isLt; omega
  have hk : k.val ≤ Fintype.card V := Nat.le_of_lt k.isLt
  let T := topSpan A hA k.val hk
  let S : Submodule ℝ (EuclideanSpace ℝ V) := Tᗮ
  have hS : Module.finrank ℝ S = Fintype.card V - k.val := by
    have hd := Submodule.finrank_add_finrank_orthogonal T
    change Module.finrank ℝ T + Module.finrank ℝ S = _ at hd
    rw [finrank_topSpan, finrank_euclideanSpace] at hd
    change k.val + Module.finrank ℝ S = Fintype.card V at hd
    omega
  obtain ⟨x, hxnorm, hx⟩ := exists_unit_inner_ge (A + E) (hA.add hE) k S hS
  have hxnormE : ‖(x : EuclideanSpace ℝ V)‖ = 1 := hxnorm
  have hxA : inner ℝ (x : EuclideanSpace ℝ V) (Matrix.toEuclideanLin A x) ≤
      hA.eigenvalues₀ k := by
    have hb := inner_le_of_coords_zero_before A hA k (x : EuclideanSpace ℝ V) (by
      intro i
      have hi : eb A hA (Fin.castLE hk i) ∈ T := by
        apply Submodule.subset_span
        exact ⟨i, rfl⟩
      exact Submodule.inner_right_of_mem_orthogonal hi x.property)
    rw [hxnormE] at hb
    simpa using hb
  have hxE := inner_le_max E hE hn (x : EuclideanSpace ℝ V)
  rw [hxnormE] at hxE
  simp only [one_pow, mul_one] at hxE
  have hsum : inner ℝ (x : EuclideanSpace ℝ V) (Matrix.toEuclideanLin (A + E) x) =
      inner ℝ (x : EuclideanSpace ℝ V) (Matrix.toEuclideanLin A x) +
        inner ℝ (x : EuclideanSpace ℝ V) (Matrix.toEuclideanLin E x) := by
    simp [map_add, inner_add_right]
  rw [hsum] at hx
  linarith



variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def eigenSetS (M : Matrix V V ℝ) : Set ℝ :=
  {μ : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ M.mulVec x = μ • x}

noncomputable def lambdaMaxS (M : Matrix V V ℝ) : ℝ := sSup (eigenSetS M)

noncomputable def lambdaMinS (M : Matrix V V ℝ) : ℝ := sInf (eigenSetS M)

lemma eigenSetS_eq_spectrum (M : Matrix V V ℝ) : eigenSetS M = spectrum ℝ M := by
  ext μ
  constructor
  · rintro ⟨x, hx, hμ⟩
    rw [← Matrix.spectrum_toLin']
    apply (Module.End.hasEigenvalue_iff_mem_spectrum (f := Matrix.toLin' M) (μ := μ)).mp
    apply Module.End.hasEigenvalue_of_hasEigenvector
    exact ⟨by simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hμ, hx⟩
  · intro hμ
    rw [← Matrix.spectrum_toLin'] at hμ
    have he := (Module.End.hasEigenvalue_iff_mem_spectrum (f := Matrix.toLin' M) (μ := μ)).mpr hμ
    obtain ⟨x, hxmem, hx⟩ := he.exists_hasEigenvector
    have hμ := Module.End.mem_eigenspace_iff.mp hxmem
    exact ⟨x, hx, by simpa [Matrix.toLin'_apply] using hμ⟩

lemma lambdaMaxS_eq_first (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (hn : 0 < Fintype.card V) :
    lambdaMaxS M = hM.eigenvalues₀ (firstIdx hn) := by
  let e : V ≃ Fin (Fintype.card V) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  have he : hM.eigenvalues = hM.eigenvalues₀ ∘ e := by
    funext i
    simp [Matrix.IsHermitian.eigenvalues, e]
  unfold lambdaMaxS
  rw [eigenSetS_eq_spectrum, hM.spectrum_real_eq_range_eigenvalues]
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · refine ⟨hM.eigenvalues₀ (firstIdx hn), ?_⟩
    exact ⟨e.symm (firstIdx hn), by rw [he]; simp⟩
  · rintro μ ⟨i, rfl⟩
    rw [he]
    exact hM.eigenvalues₀_antitone (show firstIdx hn ≤ e i from by
      apply Fin.mk_le_mk.mpr
      simp [firstIdx])
  · intro w hw
    refine ⟨hM.eigenvalues₀ (firstIdx hn), ?_, hw⟩
    exact ⟨e.symm (firstIdx hn), by rw [he]; simp⟩

lemma lambdaMinS_eq_last (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (hn : 0 < Fintype.card V) :
    lambdaMinS M = hM.eigenvalues₀ (lastIdx hn) := by
  let e : V ≃ Fin (Fintype.card V) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  have he : hM.eigenvalues = hM.eigenvalues₀ ∘ e := by
    funext i
    simp [Matrix.IsHermitian.eigenvalues, e]
  unfold lambdaMinS
  rw [eigenSetS_eq_spectrum, hM.spectrum_real_eq_range_eigenvalues]
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · refine ⟨hM.eigenvalues₀ (lastIdx hn), ?_⟩
    exact ⟨e.symm (lastIdx hn), by rw [he]; simp⟩
  · rintro μ ⟨i, rfl⟩
    rw [he]
    exact hM.eigenvalues₀_antitone (show e i ≤ lastIdx hn from by
      apply Fin.mk_le_mk.mpr
      change (e i).val ≤ Fintype.card V - 1
      omega)
  · intro w hw
    refine ⟨hM.eigenvalues₀ (lastIdx hn), ?_, hw⟩
    exact ⟨e.symm (lastIdx hn), by rw [he]; simp⟩



variable {V : Type*} [Fintype V] [DecidableEq V]

lemma spectrum_nonempty_of_card_pos (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (hn : 0 < Fintype.card V) : (spectrum ℝ M).Nonempty := by
  letI : Nonempty V := Fintype.card_pos_iff.mp hn
  exact ⟨hM.eigenvalues (Classical.choice ‹Nonempty V›),
    hM.eigenvalues_mem_spectrum_real _⟩

lemma lambdaMaxS_smul_nonneg (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (hn : 0 < Fintype.card V) (c : ℝ) (hc : 0 ≤ c) :
    lambdaMaxS (c • M) = c * lambdaMaxS M := by
  letI : Nonempty V := Fintype.card_pos_iff.mp hn
  unfold lambdaMaxS
  rw [eigenSetS_eq_spectrum, eigenSetS_eq_spectrum,
    spectrum.smul_eq_smul c M (spectrum_nonempty_of_card_pos M hM hn)]
  exact Real.sSup_smul_of_nonneg hc _

lemma lambdaMinS_smul_nonneg (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (hn : 0 < Fintype.card V) (c : ℝ) (hc : 0 ≤ c) :
    lambdaMinS (c • M) = c * lambdaMinS M := by
  letI : Nonempty V := Fintype.card_pos_iff.mp hn
  unfold lambdaMinS
  rw [eigenSetS_eq_spectrum, eigenSetS_eq_spectrum,
    spectrum.smul_eq_smul c M (spectrum_nonempty_of_card_pos M hM hn)]
  exact Real.sInf_smul_of_nonneg hc _

lemma lambdaMaxS_smul_nonpos (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (hn : 0 < Fintype.card V) (c : ℝ) (hc : c ≤ 0) :
    lambdaMaxS (c • M) = c * lambdaMinS M := by
  letI : Nonempty V := Fintype.card_pos_iff.mp hn
  unfold lambdaMaxS lambdaMinS
  rw [eigenSetS_eq_spectrum, eigenSetS_eq_spectrum,
    spectrum.smul_eq_smul c M (spectrum_nonempty_of_card_pos M hM hn)]
  exact Real.sSup_smul_of_nonpos hc _

lemma lambdaMinS_smul_nonpos (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (hn : 0 < Fintype.card V) (c : ℝ) (hc : c ≤ 0) :
    lambdaMinS (c • M) = c * lambdaMaxS M := by
  letI : Nonempty V := Fintype.card_pos_iff.mp hn
  unfold lambdaMinS lambdaMaxS
  rw [eigenSetS_eq_spectrum, eigenSetS_eq_spectrum,
    spectrum.smul_eq_smul c M (spectrum_nonempty_of_card_pos M hM hn)]
  exact Real.sInf_smul_of_nonpos hc _




open scoped NNReal

open Matrix

noncomputable def aMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Matrix V V ℝ :=
  α • SimpleGraph.degMatrix ℝ G + (1 - α) • SimpleGraph.adjMatrix ℝ G

theorem aMatrix_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (aMatrix G α).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  exact (SimpleGraph.isSymm_degMatrix ℝ G).smul α |>.add
    ((SimpleGraph.isSymm_adjMatrix (α := ℝ) G).smul (1 - α))

noncomputable def eigenSet {V : Type*} [Fintype V] (M : Matrix V V ℝ) : Set ℝ :=
  {μ : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ M.mulVec x = μ • x}

noncomputable def lambdaMax {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  sSup (eigenSet M)

noncomputable def lambdaMin {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  sInf (eigenSet M)

noncomputable def lambdaKG {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (k : Fin (Fintype.card V)) : ℝ :=
  lambdaK (aMatrix G α) (aMatrix_isHermitian G α) k

noncomputable def qform {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  dotProduct x (M.mulVec x)

def IsUnitVec {V : Type*} [Fintype V] (x : V → ℝ) : Prop :=
  ∑ v, (x v) ^ 2 = 1

noncomputable def degreeList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map (fun v => G.degree v)).sort (fun a b => b ≤ a)

theorem degreeList_length {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeList G).length = Fintype.card V := by
  simp [degreeList]

noncomputable def degreeK {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) : ℕ :=
  (degreeList G).get (by rw [degreeList_length]; exact k)

noncomputable def componentLambdaMax {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent) (α : ℝ) : ℝ :=
  letI : Fintype C := Fintype.ofFinite C
  letI : DecidableEq C := Classical.decEq C
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  lambdaMax (aMatrix C.toSimpleGraph α)

noncomputable def componentLambdaMin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent) (α : ℝ) : ℝ :=
  letI : Fintype C := Fintype.ofFinite C
  letI : DecidableEq C := Classical.decEq C
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  lambdaMin (aMatrix C.toSimpleGraph α)

def joinGraph {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V ⊕ W) :=
  SimpleGraph.mk (fun x y => match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inr a, Sum.inr b => H.Adj a b
    | _, _ => True)
    (symm := ⟨by
      intro x y h
      cases x with
      | inl a =>
        cases y with
        | inl b => exact G.adj_symm h
        | inr b => trivial
      | inr a =>
        cases y with
        | inl b => trivial
        | inr b => exact H.adj_symm h⟩)
    (loopless := ⟨by
      intro x h
      cases x with
      | inl a => exact G.irrefl h
      | inr a => exact H.irrefl h⟩)

def switchEdge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u v w : V) :
    SimpleGraph V :=
  SimpleGraph.mk (fun x y => x ≠ y ∧
    ((G.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ s(x, y) = s(u, w)))
    (symm := ⟨by
      intro x y h
      rcases h with ⟨hxy, h | h⟩
      · exact ⟨Ne.symm hxy, Or.inl ⟨G.adj_symm h.1, by simpa [Sym2.eq_swap] using h.2⟩⟩
      · exact ⟨Ne.symm hxy, Or.inr (by simpa [Sym2.eq_swap] using h)⟩⟩)
    (loopless := ⟨by
      intro x h
      exact h.1 rfl⟩)

noncomputable def neighborDegreeSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℝ :=
  ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)

noncomputable def merrisRow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (u : V) : ℝ :=
  α * (G.degree u : ℝ) + (1 - α) * neighborDegreeSum G u / (G.degree u : ℝ)

noncomputable def secondBoundTerm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (u : V) : ℝ :=
  α * (G.degree u : ℝ) ^ 2 + (1 - α) * neighborDegreeSum G u

noncomputable def edgeTerm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (u v : V) : ℝ :=
  α * (G.degree u : ℝ) + (1 - α) * (G.degree v : ℝ)

def HasNonnegEigen {V : Type*} [Fintype V] (M : Matrix V V ℝ) (μ : ℝ) (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ (∀ v, 0 ≤ x v) ∧ M.mulVec x = μ • x

def positiveSet {V : Type*} (x : V → ℝ) : Set V := {v | 0 < x v}

theorem adjMatrix_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (SimpleGraph.adjMatrix ℝ G).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  exact SimpleGraph.isSymm_adjMatrix (α := ℝ) G

noncomputable def lambdaKAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) : ℝ :=
  lambdaK (SimpleGraph.adjMatrix ℝ G) (adjMatrix_isHermitian G) k

noncomputable def subgraphLambdaMax {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : G.Subgraph) (α : ℝ) : ℝ :=
  letI : Fintype H.verts := Fintype.ofFinite H.verts
  letI : DecidableEq H.verts := Classical.decEq H.verts
  letI : DecidableRel H.coe.Adj := Classical.decRel _
  lambdaMax (aMatrix H.coe α)

def componentRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent) (d : ℕ) : Prop :=
  letI : Fintype C := Fintype.ofFinite C
  letI : DecidableEq C := Classical.decEq C
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  C.toSimpleGraph.IsRegularOfDegree d

noncomputable def joinQuotientMatrix (r1 r2 n1 n2 α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r1 + α * n2, (1 - α) ^ 2 * n1 * n2;
     (1 - α) ^ 2 * n1 * n2, r2 + α * n1]

def edgePairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter (fun p => G.Adj p.1 p.2)

def claim_1 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      lambdaMax (aMatrix G α) = sSup {r : ℝ | ∃ x : V → ℝ, IsUnitVec x ∧
        r = qform (aMatrix G α) x} ∧
      lambdaMin (aMatrix G α) = sInf {r : ℝ | ∃ x : V → ℝ, IsUnitVec x ∧
        r = qform (aMatrix G α) x} ∧
      ∀ x : V → ℝ, IsUnitVec x →
        (lambdaMax (aMatrix G α) = qform (aMatrix G α) x ↔
          (aMatrix G α).mulVec x = lambdaMax (aMatrix G α) • x) ∧
        (lambdaMin (aMatrix G α) = qform (aMatrix G α) x ↔
          (aMatrix G α).mulVec x = lambdaMin (aMatrix G α) • x)

def claim_2 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V) (instN : Nonempty V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : Nonempty V := instN
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, α < 1 →
      (∀ C : G.ConnectedComponent, lambdaMax (aMatrix G α) ≤ componentLambdaMax G C α) ∧
      (∃ C : G.ConnectedComponent, componentLambdaMax G C α = lambdaMax (aMatrix G α)) ∧
      (∀ C : G.ConnectedComponent, componentLambdaMin G C α ≤ lambdaMin (aMatrix G α)) ∧
      (∃ C : G.ConnectedComponent, componentLambdaMin G C α = lambdaMin (aMatrix G α))

def claim_3 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α β : ℝ, 0 ≤ β → β ≤ α → α ≤ 1 →
      ∀ k : Fin (Fintype.card V),
        lambdaKG G β k ≤ lambdaKG G α k ∧
        (G.Connected →
          lambdaKG G β k < lambdaKG G α k ∨
          (k.val = 0 ∧ ∃ d : ℕ, G.IsRegularOfDegree d))

def claim_4 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    (∀ k : Fin (Fintype.card V), ∃ L : ℝ≥0,
      LipschitzOnWith L (fun α => lambdaKG G α k) (Set.Icc 0 1)) ∧
    ConvexOn ℝ (Set.Icc 0 1) (fun α => lambdaMax (aMatrix G α)) ∧
    ConcaveOn ℝ (Set.Icc 0 1) (fun α => lambdaMin (aMatrix G α))

def claim_5 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 1 / 2 < α →
      (aMatrix G α).PosSemidef ∧
      ((∀ v : V, ∃ w : V, G.Adj v w) → (aMatrix G α).PosDef)

def claim_6 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, (∃ d : ℕ, G.IsRegularOfDegree d) →
      G.chromaticNumber ≠ ⊤ → 0 < G.chromaticNumber.toNat →
      α < 1 / (G.chromaticNumber.toNat : ℝ) →
      ¬ (aMatrix G α).PosSemidef

def claim_7 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    (∀ α : ℝ, ∀ k : Fin (Fintype.card V),
      lambdaKG G α k ≤ (degreeK G k : ℝ)) ∧
    (∀ α : ℝ, lambdaMax (aMatrix G α) ≤ (G.maxDegree : ℝ))

def claim_8 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ k : Fin (Fintype.card V),
      α * (G.minDegree : ℝ) + (1 - α) * lambdaKAdj G k ≤ lambdaKG G α k ∧
      lambdaKG G α k ≤ α * (G.maxDegree : ℝ) + (1 - α) * lambdaKAdj G k

def claim_9 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ,
      let Δ : ℝ := G.maxDegree
      (1 / 2) * (α * (Δ + 1) + Real.sqrt (α ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * α)))
        ≤ lambdaMax (aMatrix G α) ∧
      (G.Connected →
        (lambdaMax (aMatrix G α) =
          (1 / 2) * (α * (Δ + 1) + Real.sqrt (α ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * α))) ↔
          ∃ r : V, G = SimpleGraph.starGraph r ∧ Fintype.card V = G.maxDegree + 1))

def claim_10 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ,
      (0 ≤ α → α ≤ 1 / 2 → α * ((G.maxDegree : ℝ) + 1) ≤ lambdaMax (aMatrix G α)) ∧
      (1 / 2 ≤ α → α < 1 → α * (G.maxDegree : ℝ) + 1 - α ≤ lambdaMax (aMatrix G α))

def claim_11 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α < 1 →
      ∀ x : V → ℝ, HasNonnegEigen (aMatrix G α) (lambdaMax (aMatrix G α)) x →
        (G.Connected →
          (∀ v : V, 0 < x v) ∧
          (∀ y : V → ℝ, HasNonnegEigen (aMatrix G α) (lambdaMax (aMatrix G α)) y →
            ∃ c : ℝ, c ≠ 0 ∧ y = c • x)) ∧
        (¬ G.Connected →
          let P : Set V := positiveSet x
          letI : Fintype P := Fintype.ofFinite P
          letI : DecidableEq P := Classical.decEq P
          letI : DecidableRel (G.induce P).Adj := Classical.decRel _
          ∀ C : (G.induce P).ConnectedComponent,
            Maximal (fun s : Set V => (G.induce s).Connected) (Subtype.val '' C.supp) ∧
            componentLambdaMax (G.induce P) C α = lambdaMax (aMatrix G α)) ∧
        (G.Connected →
          ∀ μ : ℝ, ∀ y : V → ℝ, HasNonnegEigen (aMatrix G α) μ y →
            μ = lambdaMax (aMatrix G α)) ∧
        (G.Connected →
          ∀ H : G.Subgraph, H.verts ≠ Set.univ →
            subgraphLambdaMax G H α < lambdaMax (aMatrix G α))

def claim_12 : Prop :=
  ∀ (V W : Type*) (instFV : Fintype V) (instFW : Fintype W)
    (instDV : DecidableEq V) (instDW : DecidableEq W)
    (G : SimpleGraph V) (H : SimpleGraph W)
    (instAdjG : DecidableRel G.Adj) (instAdjH : DecidableRel H.Adj),
    letI : Fintype V := instFV
    letI : Fintype W := instFW
    letI : DecidableEq V := instDV
    letI : DecidableEq W := instDW
    letI : DecidableRel G.Adj := instAdjG
    letI : DecidableRel H.Adj := instAdjH
    letI : G.LocallyFinite := fun v => Fintype.ofFinite (G.neighborSet v)
    letI : H.LocallyFinite := fun v => Fintype.ofFinite (H.neighborSet v)
    letI : DecidableRel (joinGraph G H).Adj := Classical.decRel _
    ∀ (r1 r2 : ℕ), G.IsRegularOfDegree r1 → H.IsRegularOfDegree r2 →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        lambdaMax (aMatrix (joinGraph G H) α) =
          lambdaMax (joinQuotientMatrix (r1 : ℝ) (r2 : ℝ)
            (Fintype.card V : ℝ) (Fintype.card W : ℝ) α)

def claim_13 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α < 1 → ∀ u v w : V,
      letI : DecidableRel (switchEdge G u v w).Adj := Classical.decRel _
      G.Adj u v → ¬ G.Adj u w →
      ∀ x : V → ℝ, IsUnitVec x →
        (aMatrix G α).mulVec x = lambdaMax (aMatrix G α) • x → 0 < x u →
        qform (aMatrix (switchEdge G u v w) α) x ≥ qform (aMatrix G α) x →
        lambdaMax (aMatrix (switchEdge G u v w) α) > lambdaMax (aMatrix G α)

def claim_14 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → G.Connected →
      ∀ u v : V, (∃ e : G ≃g G, e u = v) →
        ∀ x : V → ℝ, (aMatrix G α).mulVec x = lambdaMax (aMatrix G α) • x → x u = x v

def claim_15 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → G.Connected →
      ∀ u v : V, (∃ e : G ≃g G, e u = v) →
        ∀ x : V → ℝ, (aMatrix G α).mulVec x = lambdaMax (aMatrix G α) • x → x u = x v

def claim_16 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      lambdaMax (SimpleGraph.adjMatrix ℝ G) ≤ lambdaMax (aMatrix G α) ∧
      lambdaMax (aMatrix G α) ≤ α * (G.maxDegree : ℝ) +
        (1 - α) * lambdaMax (SimpleGraph.adjMatrix ℝ G) ∧
      (lambdaMax (aMatrix G α) = lambdaMax (SimpleGraph.adjMatrix ℝ G) →
        ∃ C : G.ConnectedComponent, ∃ d : ℕ,
          componentRegular G C d ∧ (d : ℝ) = lambdaMax (SimpleGraph.adjMatrix ℝ G)) ∧
      (lambdaMax (aMatrix G α) = α * (G.maxDegree : ℝ) +
        (1 - α) * lambdaMax (SimpleGraph.adjMatrix ℝ G) →
        ∃ C : G.ConnectedComponent, componentRegular G C G.maxDegree)

def claim_18 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V) (instN : Nonempty V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : Nonempty V := instN
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → (∀ v : V, ∃ w : V, G.Adj v w) →
      lambdaMax (aMatrix G α) ≤ Finset.univ.sup' Finset.univ_nonempty (merrisRow G α) ∧
      Finset.univ.inf' Finset.univ_nonempty (merrisRow G α) ≤ lambdaMin (aMatrix G α) ∧
      (1 / 2 < α → α < 1 → G.Connected →
        (lambdaMax (aMatrix G α) = Finset.univ.sup' Finset.univ_nonempty (merrisRow G α) ↔
          ∃ d : ℕ, G.IsRegularOfDegree d) ∧
        (lambdaMin (aMatrix G α) = Finset.univ.inf' Finset.univ_nonempty (merrisRow G α) ↔
          ∃ d : ℕ, G.IsRegularOfDegree d))

def claim_19 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ hE : (edgePairs G).Nonempty,
      lambdaMax (aMatrix G α) ≤ (edgePairs G).sup' hE (fun p => edgeTerm G α p.1 p.2) ∧
      (edgePairs G).inf' hE (fun p => edgeTerm G α p.1 p.2) ≤ lambdaMax (aMatrix G α)

def claim_20 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V) (instN : Nonempty V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : Nonempty V := instN
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ hcard : 2 ≤ Fintype.card V,
      let k2 : Fin (Fintype.card V) := ⟨1, Nat.lt_of_lt_of_le (by decide) hcard⟩
      lambdaKG G α k2 ≤ Finset.univ.sup' Finset.univ_nonempty (secondBoundTerm G α) ∧
      Finset.univ.inf' Finset.univ_nonempty (secondBoundTerm G α) ≤ lambdaKG G α k2



open Matrix
open scoped NNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma lambdaKG_eq_eigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (k : Fin (Fintype.card V)) :
    lambdaKG G α k = (aMatrix_isHermitian G α).eigenvalues₀ k := by
  exact lambdaK_eq_eigenvalues₀ _ _ _

lemma lambdaMaxGX7f31a9_eq_first (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (hn : 0 < Fintype.card V) :
    lambdaMax (aMatrix G α) = (aMatrix_isHermitian G α).eigenvalues₀ (firstIdx hn) := by
  exact lambdaMaxS_eq_first _ _ hn

lemma lambdaMinG_eq_last (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (hn : 0 < Fintype.card V) :
    lambdaMin (aMatrix G α) = (aMatrix_isHermitian G α).eigenvalues₀ (lastIdx hn) := by
  exact lambdaMinS_eq_last _ _ hn

lemma lambdaMaxGX7f31a9_eq_zero_of_isEmpty (G : SimpleGraph V) [DecidableRel G.Adj]
    [IsEmpty V] (α : ℝ) : lambdaMax (aMatrix G α) = 0 := by
  have hset : eigenSet (aMatrix G α) = ∅ := by
    ext μ
    constructor
    · rintro ⟨x, hx, hμ⟩
      apply hx
      funext v
      exact isEmptyElim v
    · simp
  simp [lambdaMax, hset]

lemma lambdaMinG_eq_zero_of_isEmpty (G : SimpleGraph V) [DecidableRel G.Adj]
    [IsEmpty V] (α : ℝ) : lambdaMin (aMatrix G α) = 0 := by
  have hset : eigenSet (aMatrix G α) = ∅ := by
    ext μ
    constructor
    · rintro ⟨x, hx, hμ⟩
      apply hx
      funext v
      exact isEmptyElim v
    · simp
  simp [lambdaMin, hset]



open Matrix
open scoped NNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma lambdaKAdj_eq_eigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : Fin (Fintype.card V)) :
    lambdaKAdj G k = (adjMatrix_isHermitian G).eigenvalues₀ k := by
  exact lambdaK_eq_eigenvalues₀ _ _ _

lemma inner_degMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : EuclideanSpace ℝ V) :
    inner ℝ x (Matrix.toEuclideanLin (SimpleGraph.degMatrix ℝ G) x) =
      ∑ v, (G.degree v : ℝ) * (x.ofLp v) ^ 2 := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct, SimpleGraph.degMatrix,
    Matrix.mulVec_diagonal, dotProduct, star_trivial]
  apply Finset.sum_congr rfl
  intro v hv
  ring

lemma inner_degMatrix_ge_min (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : EuclideanSpace ℝ V) :
    (G.minDegree : ℝ) * ‖x‖ ^ 2 ≤
      inner ℝ x (Matrix.toEuclideanLin (SimpleGraph.degMatrix ℝ G) x) := by
  rw [inner_degMatrix, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.minDegree_le_degree v) (sq_nonneg _)

lemma inner_degMatrix_le_max (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : EuclideanSpace ℝ V) :
    inner ℝ x (Matrix.toEuclideanLin (SimpleGraph.degMatrix ℝ G) x) ≤
      (G.maxDegree : ℝ) * ‖x‖ ^ 2 := by
  rw [inner_degMatrix, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree_le_maxDegree v) (sq_nonneg _)

lemma inner_aMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (x : EuclideanSpace ℝ V) :
    inner ℝ x (Matrix.toEuclideanLin (aMatrix G α) x) =
      α * inner ℝ x (Matrix.toEuclideanLin (SimpleGraph.degMatrix ℝ G) x) +
        (1 - α) * inner ℝ x (Matrix.toEuclideanLin (SimpleGraph.adjMatrix ℝ G) x) := by
  simp [aMatrix, map_add, map_smul, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]



variable {V : Type*} [Fintype V] [DecidableEq V]

lemma coord_zero_of_mem_orthogonal_topSpan (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (k : Fin (Fintype.card V)) (hk : k.val ≤ Fintype.card V)
    (x : EuclideanSpace ℝ V) (hx : x ∈ (topSpan A hA k.val hk)ᗮ)
    (i : Fin k.val) :
    inner ℝ (eb A hA (Fin.castLE hk i)) x = 0 := by
  apply Submodule.inner_right_of_mem_orthogonal (K := topSpan A hA k.val hk) _ hx
  apply Submodule.subset_span
  exact ⟨i, rfl⟩

lemma inner_le_of_mem_orthogonal_topSpan (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (k : Fin (Fintype.card V)) (hk : k.val ≤ Fintype.card V)
    (x : EuclideanSpace ℝ V) (hx : x ∈ (topSpan A hA k.val hk)ᗮ) :
    inner ℝ x (Matrix.toEuclideanLin A x) ≤ hA.eigenvalues₀ k * ‖x‖ ^ 2 := by
  apply inner_le_of_coords_zero_before A hA k x
  intro i
  exact coord_zero_of_mem_orthogonal_topSpan A hA k hk x hx i



open Matrix
open scoped NNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxRecDepth 2000 in
theorem copy_prove_claim_8 : claim_8 := by
  intro V instF instD G instAdj
  letI : Fintype V := instF
  letI : DecidableEq V := instD
  letI : DecidableRel G.Adj := instAdj
  intro α hα0 hα1 k
  rw [lambdaKG_eq_eigenvalues, lambdaKAdj_eq_eigenvalues]
  constructor
  · let m := k.val + 1
    have hm : m ≤ Fintype.card V := by dsimp [m]; omega
    let S := topSpan (SimpleGraph.adjMatrix ℝ G) (adjMatrix_isHermitian G) m hm
    have hS : Module.finrank ℝ S = k.val + 1 :=
      finrank_topSpan _ _ m hm
    obtain ⟨x, hxnorm, hx⟩ := exists_unit_inner_le (aMatrix G α)
      (aMatrix_isHermitian G α) k S hS
    have hxnormE : ‖(x : EuclideanSpace ℝ V)‖ = 1 := hxnorm
    have hxA : (adjMatrix_isHermitian G).eigenvalues₀ k ≤
        inner ℝ (x : EuclideanSpace ℝ V)
          (Matrix.toEuclideanLin (SimpleGraph.adjMatrix ℝ G) x) := by
      have hb := inner_ge_of_coords_zero_after (SimpleGraph.adjMatrix ℝ G)
        (adjMatrix_isHermitian G) k (x : EuclideanSpace ℝ V) (by
          intro j hj
          apply coord_eq_zero_of_mem_topSpan _ _ m hm x x.property j
          dsimp [m]
          omega)
      rw [hxnormE] at hb
      simpa using hb
    have hxD := inner_degMatrix_ge_min G x
    rw [hxnormE] at hxD
    simp only [one_pow, mul_one] at hxD
    rw [inner_aMatrix] at hx
    have h1 := mul_le_mul_of_nonneg_left hxD hα0
    have h2 := mul_le_mul_of_nonneg_left hxA (sub_nonneg.mpr hα1)
    nlinarith
  · have hk : k.val ≤ Fintype.card V := Nat.le_of_lt k.isLt
    let T := topSpan (SimpleGraph.adjMatrix ℝ G) (adjMatrix_isHermitian G) k.val hk
    have hS : Module.finrank ℝ Tᗮ = Fintype.card V - k.val := by
      have hd := Submodule.finrank_add_finrank_orthogonal T
      change Module.finrank ℝ T + Module.finrank ℝ Tᗮ = _ at hd
      rw [finrank_topSpan, finrank_euclideanSpace] at hd
      change k.val + Module.finrank ℝ Tᗮ = Fintype.card V at hd
      omega
    obtain ⟨x, hxnorm, hx⟩ := exists_unit_inner_ge (aMatrix G α)
      (aMatrix_isHermitian G α) k Tᗮ hS
    have hxnormE : ‖(x : EuclideanSpace ℝ V)‖ = 1 := hxnorm
    have hxA : inner ℝ (x : EuclideanSpace ℝ V)
        (Matrix.toEuclideanLin (SimpleGraph.adjMatrix ℝ G) x) ≤
        (adjMatrix_isHermitian G).eigenvalues₀ k := by
      have hb := inner_le_of_mem_orthogonal_topSpan
        (SimpleGraph.adjMatrix ℝ G) (adjMatrix_isHermitian G) k hk x x.property
      rw [hxnormE] at hb
      simpa using hb
    have hxD := inner_degMatrix_le_max G x
    rw [hxnormE] at hxD
    simp only [one_pow, mul_one] at hxD
    rw [inner_aMatrix] at hx
    have h1 := mul_le_mul_of_nonneg_left hxD hα0
    have h2 := mul_le_mul_of_nonneg_left hxA (sub_nonneg.mpr hα1)
    nlinarith



variable {V : Type*} [Fintype V] [DecidableEq V]

lemma isHermitian_smul_real (A : Matrix V V ℝ) (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian :=
  hA.smul (isSelfAdjoint_iff.mpr (star_trivial c))

lemma toEuclideanLin_add (A B : Matrix V V ℝ) :
    Matrix.toEuclideanLin (A + B) = Matrix.toEuclideanLin A + Matrix.toEuclideanLin B := by
  exact map_add (Matrix.toEuclideanLin (𝕜 := ℝ) (m := V) (n := V)) A B

lemma toEuclideanLin_smul (A : Matrix V V ℝ) (c : ℝ) :
    Matrix.toEuclideanLin (c • A) = c • Matrix.toEuclideanLin A := by
  exact map_smul (Matrix.toEuclideanLin (𝕜 := ℝ) (m := V) (n := V)) c A

lemma inner_eigenbasis_self (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (i : Fin (Fintype.card V)) :
    inner ℝ (eb A hA i) (Matrix.toEuclideanLin A (eb A hA i)) = hA.eigenvalues₀ i := by
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A
  let hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
  change inner ℝ (b i) (T (b i)) = hA.eigenvalues₀ i
  rw [hT.apply_eigenvectorBasis, real_inner_smul_right]
  simp [b, OrthonormalBasis.norm_eq_one]
  rfl

lemma lambdaMaxS_le_of_forall_unit (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hn : 0 < Fintype.card V) (r : ℝ)
    (h : ∀ x : EuclideanSpace ℝ V, ‖x‖ = 1 →
      inner ℝ x (Matrix.toEuclideanLin A x) ≤ r) :
    lambdaMaxS A ≤ r := by
  rw [lambdaMaxS_eq_first A hA hn]
  have hb := h (eb A hA (firstIdx hn)) (OrthonormalBasis.norm_eq_one (eb A hA) (firstIdx hn))
  rwa [inner_eigenbasis_self] at hb

lemma le_lambdaMinS_of_forall_unit (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hn : 0 < Fintype.card V) (r : ℝ)
    (h : ∀ x : EuclideanSpace ℝ V, ‖x‖ = 1 →
      r ≤ inner ℝ x (Matrix.toEuclideanLin A x)) :
    r ≤ lambdaMinS A := by
  rw [lambdaMinS_eq_last A hA hn]
  have hb := h (eb A hA (lastIdx hn)) (OrthonormalBasis.norm_eq_one (eb A hA) (lastIdx hn))
  rwa [inner_eigenbasis_self] at hb

lemma lambdaMaxS_convex_affine (A B : Matrix V V ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hn : 0 < Fintype.card V) :
    ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ => lambdaMaxS (t • A + (1 - t) • B)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  let Ax := x • A + (1 - x) • B
  let By := y • A + (1 - y) • B
  have hAx : Ax.IsHermitian :=
    (isHermitian_smul_real A hA x).add (isHermitian_smul_real B hB (1 - x))
  have hBy : By.IsHermitian :=
    (isHermitian_smul_real A hA y).add (isHermitian_smul_real B hB (1 - y))
  dsimp only
  rw [lambdaMaxS_eq_first Ax hAx hn, lambdaMaxS_eq_first By hBy hn]
  have hC : ((a • x + b • y) • A + (1 - (a • x + b • y)) • B).IsHermitian :=
    (isHermitian_smul_real A hA (a • x + b • y)).add
      (isHermitian_smul_real B hB (1 - (a • x + b • y)))
  apply lambdaMaxS_le_of_forall_unit _ hC hn
  intro u hu
  have hscalar : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
    calc
      1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
      _ = a * (1 - x) + b * (1 - y) := by ring
  have hmat : (a • x + b • y) • A + (1 - (a • x + b • y)) • B =
      a • Ax + b • By := by
    dsimp [Ax, By]
    rw [hscalar]
    module
  rw [hmat]
  have hAu := inner_le_max Ax hAx hn u
  have hBu := inner_le_max By hBy hn u
  rw [hu] at hAu hBu
  simp only [one_pow, mul_one] at hAu hBu
  simp only [toEuclideanLin_add, toEuclideanLin_smul, LinearMap.add_apply,
    LinearMap.smul_apply, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hAu ha)
    (mul_le_mul_of_nonneg_left hBu hb)

lemma lambdaMinS_concave_affine (A B : Matrix V V ℝ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hn : 0 < Fintype.card V) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun t : ℝ => lambdaMinS (t • A + (1 - t) • B)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  let Ax := x • A + (1 - x) • B
  let By := y • A + (1 - y) • B
  have hAx : Ax.IsHermitian :=
    (isHermitian_smul_real A hA x).add (isHermitian_smul_real B hB (1 - x))
  have hBy : By.IsHermitian :=
    (isHermitian_smul_real A hA y).add (isHermitian_smul_real B hB (1 - y))
  dsimp only
  rw [lambdaMinS_eq_last Ax hAx hn, lambdaMinS_eq_last By hBy hn]
  have hC : ((a • x + b • y) • A + (1 - (a • x + b • y)) • B).IsHermitian :=
    (isHermitian_smul_real A hA (a • x + b • y)).add
      (isHermitian_smul_real B hB (1 - (a • x + b • y)))
  apply le_lambdaMinS_of_forall_unit _ hC hn
  intro u hu
  have hscalar : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
    calc
      1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
      _ = a * (1 - x) + b * (1 - y) := by ring
  have hmat : (a • x + b • y) • A + (1 - (a • x + b • y)) • B =
      a • Ax + b • By := by
    dsimp [Ax, By]
    rw [hscalar]
    module
  rw [hmat]
  have hAu := inner_ge_min Ax hAx hn u
  have hBu := inner_ge_min By hBy hn u
  rw [hu] at hAu hBu
  simp only [one_pow, mul_one] at hAu hBu
  simp only [toEuclideanLin_add, toEuclideanLin_smul, LinearMap.add_apply,
    LinearMap.smul_apply, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hAu ha)
    (mul_le_mul_of_nonneg_left hBu hb)



open Matrix
open scoped NNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma lambdaMaxGX7f31a9_convex (G : SimpleGraph V) [DecidableRel G.Adj] :
    ConvexOn ℝ (Set.Icc 0 1) (fun α => lambdaMax (aMatrix G α)) := by
  by_cases hV : Nonempty V
  · letI : Nonempty V := hV
    have hn : 0 < Fintype.card V := Fintype.card_pos
    exact lambdaMaxS_convex_affine (SimpleGraph.degMatrix ℝ G)
      (SimpleGraph.adjMatrix ℝ G) (SimpleGraph.isHermitian_degMatrix ℝ G)
      (adjMatrix_isHermitian G) hn
  · haveI : IsEmpty V := ⟨fun v => hV ⟨v⟩⟩
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    simp [lambdaMaxGX7f31a9_eq_zero_of_isEmpty]

lemma lambdaMinG_concave (G : SimpleGraph V) [DecidableRel G.Adj] :
    ConcaveOn ℝ (Set.Icc 0 1) (fun α => lambdaMin (aMatrix G α)) := by
  by_cases hV : Nonempty V
  · letI : Nonempty V := hV
    have hn : 0 < Fintype.card V := Fintype.card_pos
    exact lambdaMinS_concave_affine (SimpleGraph.degMatrix ℝ G)
      (SimpleGraph.adjMatrix ℝ G) (SimpleGraph.isHermitian_degMatrix ℝ G)
      (adjMatrix_isHermitian G) hn
  · haveI : IsEmpty V := ⟨fun v => hV ⟨v⟩⟩
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    simp [lambdaMinG_eq_zero_of_isEmpty]



variable {V : Type*} [Fintype V] [DecidableEq V]

lemma scalar_extreme_bounds (H : Matrix V V ℝ) (hH : H.IsHermitian)
    (hn : 0 < Fintype.card V) (d : ℝ) :
    -( |d| * (|lambdaMaxS H| + |lambdaMinS H|)) ≤ lambdaMinS (d • H) ∧
      lambdaMaxS (d • H) ≤ |d| * (|lambdaMaxS H| + |lambdaMinS H|) := by
  let M := |lambdaMaxS H| + |lambdaMinS H|
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hmin : -M ≤ lambdaMinS H := by
    dsimp [M]
    linarith [neg_abs_le (lambdaMinS H), abs_nonneg (lambdaMaxS H)]
  have hmax : lambdaMaxS H ≤ M := by
    dsimp [M]
    linarith [le_abs_self (lambdaMaxS H), abs_nonneg (lambdaMinS H)]
  have hmaxAbsBound : |lambdaMaxS H| ≤ M := by
    dsimp [M]
    linarith [le_abs_self (lambdaMaxS H), abs_nonneg (lambdaMinS H)]
  have hminAbsBound : |lambdaMinS H| ≤ M := by
    dsimp [M]
    linarith [le_abs_self (lambdaMinS H), abs_nonneg (lambdaMaxS H)]
  by_cases hd : 0 ≤ d
  · rw [lambdaMinS_smul_nonneg H hH hn d hd,
      lambdaMaxS_smul_nonneg H hH hn d hd, abs_of_nonneg hd]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hmin hd]
    · exact mul_le_mul_of_nonneg_left hmax hd
  · have hd' : d ≤ 0 := le_of_not_ge hd
    rw [lambdaMinS_smul_nonpos H hH hn d hd',
      lambdaMaxS_smul_nonpos H hH hn d hd', abs_of_nonpos hd']
    have hminAbs : |d * lambdaMaxS H| ≤ (-d) * M := by
      rw [abs_mul, abs_of_nonpos hd']
      exact mul_le_mul_of_nonneg_left hmaxAbsBound (neg_nonneg.mpr hd')
    have hmaxAbs : |d * lambdaMinS H| ≤ (-d) * M := by
      rw [abs_mul, abs_of_nonpos hd']
      exact mul_le_mul_of_nonneg_left hminAbsBound (neg_nonneg.mpr hd')
    constructor
    · have h := neg_abs_le (d * lambdaMaxS H)
      linarith
    · have h := le_abs_self (d * lambdaMinS H)
      linarith



open Matrix
open scoped NNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma lambdaKG_weyl_bounds (G : SimpleGraph V) [DecidableRel G.Adj]
    (α β : ℝ) (k : Fin (Fintype.card V)) :
    lambdaKG G β k + lambdaMinS (aMatrix G α - aMatrix G β) ≤
        lambdaKG G α k ∧
      lambdaKG G α k ≤ lambdaKG G β k +
        lambdaMaxS (aMatrix G α - aMatrix G β) := by
  have hA := aMatrix_isHermitian G β
  have hE : (aMatrix G α - aMatrix G β).IsHermitian :=
    (aMatrix_isHermitian G α).sub (aMatrix_isHermitian G β)
  have hsum : aMatrix G β + (aMatrix G α - aMatrix G β) = aMatrix G α := by
    abel
  have hl := weyl_lower (aMatrix G β) (aMatrix G α - aMatrix G β) hA hE k
  have hu := weyl_upper (aMatrix G β) (aMatrix G α - aMatrix G β) hA hE k
  simp only [hsum] at hl hu
  have hn : 0 < Fintype.card V := by have := k.isLt; omega
  constructor
  · simpa only [lambdaKG_eq_eigenvalues,
      lambdaMinS_eq_last _ hE hn] using hl
  · simpa only [lambdaKG_eq_eigenvalues,
      lambdaMaxS_eq_first _ hE hn] using hu

lemma lambdaKG_lipschitz (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : Fin (Fintype.card V)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun α => lambdaKG G α k) (Set.Icc 0 1) := by
  let H : Matrix V V ℝ := SimpleGraph.degMatrix ℝ G - SimpleGraph.adjMatrix ℝ G
  have hH : H.IsHermitian :=
    (SimpleGraph.isHermitian_degMatrix ℝ G).sub (adjMatrix_isHermitian G)
  have hn : 0 < Fintype.card V := by have := k.isLt; omega
  let M := |lambdaMaxS H| + |lambdaMinS H|
  let L : ℝ≥0 := ⟨M, add_nonneg (abs_nonneg _) (abs_nonneg _)⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro α hα β hβ
  have hb := lambdaKG_weyl_bounds G α β k
  have hE : aMatrix G α - aMatrix G β = (α - β) • H := by
    dsimp [H]
    ext i j
    by_cases hij : G.Adj i j <;> simp [aMatrix, hij] <;> ring
  rw [hE] at hb
  have hs := scalar_extreme_bounds H hH hn (α - β)
  change -( |α - β| * M) ≤ lambdaMinS ((α - β) • H) ∧
    lambdaMaxS ((α - β) • H) ≤ |α - β| * M at hs
  have hlo : -( |α - β| * M) ≤ lambdaKG G α k - lambdaKG G β k := by
    linarith [hb.1, hs.1]
  have hhi : lambdaKG G α k - lambdaKG G β k ≤ |α - β| * M := by
    linarith [hb.2, hs.2]
  have habs : |lambdaKG G α k - lambdaKG G β k| ≤ |α - β| * M :=
    abs_le.mpr ⟨hlo, hhi⟩
  simp only [Real.dist_eq]
  dsimp [L]
  change |lambdaKG G α k - lambdaKG G β k| ≤ M * |α - β|
  simpa [mul_comm] using habs



open Matrix
open scoped NNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma qform_eq_inner (A : Matrix V V ℝ) (x : V → ℝ) :
    qform A x = inner ℝ (WithLp.toLp 2 x)
      (Matrix.toEuclideanLin A (WithLp.toLp 2 x)) := by
  simp [qform, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct, star_trivial, mul_comm]

lemma isUnitVec_iff_norm_one (x : EuclideanSpace ℝ V) :
    IsUnitVec x.ofLp ↔ ‖x‖ = 1 := by
  rw [IsUnitVec]
  have hsq := EuclideanSpace.norm_sq_eq x
  simp only [Real.norm_eq_abs, sq_abs] at hsq ⊢
  constructor
  · intro h
    have hnorm : ‖x‖ ^ 2 = 1 := by rw [hsq]; exact h
    nlinarith [norm_nonneg x]
  · intro h
    rw [← hsq, h]
    norm_num

lemma qform_eq_of_eigen (A : Matrix V V ℝ) (μ : ℝ) (x : V → ℝ)
    (hx : IsUnitVec x) (heig : A.mulVec x = μ • x) : qform A x = μ := by
  rw [qform, heig, dotProduct_smul]
  change μ * dotProduct x x = μ
  have h : dotProduct x x = 1 := by
    change (∑ v, x v ^ 2) = 1 at hx
    simpa [dotProduct, pow_two, mul_comm] using hx
  rw [h, mul_one]

lemma mulVec_eb (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (i : Fin (Fintype.card V)) :
    A.mulVec (eb A hA i).ofLp = hA.eigenvalues₀ i • (eb A hA i).ofLp := by
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A
  let hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have h := hT.apply_eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) i
  change (Matrix.toEuclideanLin A) (eb A hA i) =
    hA.eigenvalues₀ i • eb A hA i at h
  have h' := congrArg (fun z : EuclideanSpace ℝ V => z.ofLp) h
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h'

lemma eigenvector_of_qform_eq_lambdaMaxS (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hn : 0 < Fintype.card V) (x : V → ℝ) (hx : IsUnitVec x)
    (hq : qform A x = lambdaMaxS A) :
    A.mulVec x = lambdaMaxS A • x := by
  let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hxnorm : ‖xE‖ = 1 := (isUnitVec_iff_norm_one xE).mp hx
  have hmax : lambdaMaxS A = hA.eigenvalues₀ (firstIdx hn) :=
    lambdaMaxS_eq_first A hA hn
  have hinner : inner ℝ xE (Matrix.toEuclideanLin A xE) = lambdaMaxS A := by
    rwa [← qform_eq_inner]
  have hsum : (∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i *
      (inner ℝ (eb A hA i) xE) ^ 2) = lambdaMaxS A := by
    rwa [inner_eq_sum_eb A hA xE] at hinner
  have hnorm : (∑ i : Fin (Fintype.card V),
      (inner ℝ (eb A hA i) xE) ^ 2) = 1 := by
    have h := sum_sq_inner_eb A hA xE
    rw [hxnorm] at h
    simpa using h
  let d : Fin (Fintype.card V) → ℝ := fun i =>
    (lambdaMaxS A - hA.eigenvalues₀ i) * (inner ℝ (eb A hA i) xE) ^ 2
  have hdnonneg : ∀ i ∈ Finset.univ, 0 ≤ d i := by
    intro i hi
    have hi : firstIdx hn ≤ i := Fin.mk_le_mk.mpr (by simp [firstIdx])
    have hle : hA.eigenvalues₀ i ≤ lambdaMaxS A := by
      rw [hmax]
      exact hA.eigenvalues₀_antitone hi
    exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
  have hdsum : (∑ i, d i) = 0 := by
    calc
      (∑ i, d i) = lambdaMaxS A * (∑ i, (inner ℝ (eb A hA i) xE) ^ 2) -
          (∑ i, hA.eigenvalues₀ i * (inner ℝ (eb A hA i) xE) ^ 2) := by
            simp only [d, Finset.mul_sum]
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hnorm, hsum]; ring
  have hdzero := (Finset.sum_eq_zero_iff_of_nonneg hdnonneg).mp hdsum
  have hc0 : ∀ i : Fin (Fintype.card V), hA.eigenvalues₀ i < lambdaMaxS A →
      inner ℝ (eb A hA i) xE = 0 := by
    intro i hi
    have hdi : d i = 0 := hdzero i (Finset.mem_univ i)
    have hfactor : lambdaMaxS A - hA.eigenvalues₀ i ≠ 0 := sub_ne_zero.mpr (ne_of_gt hi)
    have hc2 : (inner ℝ (eb A hA i) xE) ^ 2 = 0 :=
      (mul_eq_zero.mp hdi).resolve_left hfactor
    exact sq_eq_zero_iff.mp hc2
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A
  let hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hrepr : (∑ i : Fin (Fintype.card V),
      inner ℝ (eb A hA i) xE • eb A hA i) = xE := by
    exact (eb A hA).sum_repr' xE
  have hbasis : ∀ i : Fin (Fintype.card V),
      T (eb A hA i) = hA.eigenvalues₀ i • eb A hA i := by
    intro i
    have h := hT.apply_eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) i
    change (Matrix.toEuclideanLin A) (eb A hA i) =
      hA.eigenvalues₀ i • eb A hA i at h
    exact h
  have hTxi : T xE = lambdaMaxS A • xE := by
    calc
      T xE = T (∑ i : Fin (Fintype.card V),
          inner ℝ (eb A hA i) xE • eb A hA i) := by rw [hrepr]
      _ = ∑ i : Fin (Fintype.card V),
          inner ℝ (eb A hA i) xE • T (eb A hA i) := by simp
      _ = ∑ i : Fin (Fintype.card V),
          inner ℝ (eb A hA i) xE • (hA.eigenvalues₀ i • eb A hA i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hbasis i]
      _ = ∑ i : Fin (Fintype.card V),
          (lambdaMaxS A * inner ℝ (eb A hA i) xE) • eb A hA i := by
            apply Finset.sum_congr rfl
            intro i hi
            by_cases hlt : hA.eigenvalues₀ i < lambdaMaxS A
            · simp [hc0 i hlt]
            · have heq : hA.eigenvalues₀ i = lambdaMaxS A := by
                apply le_antisymm
                · rw [hmax]
                  exact hA.eigenvalues₀_antitone (show firstIdx hn ≤ i from
                    Fin.mk_le_mk.mpr (by simp [firstIdx]))
                · exact le_of_not_gt hlt
              rw [heq]
              module
      _ = lambdaMaxS A • (∑ i : Fin (Fintype.card V),
          inner ℝ (eb A hA i) xE • eb A hA i) := by simp [Finset.smul_sum, smul_smul]
      _ = lambdaMaxS A • xE := by rw [hrepr]
  have h' := congrArg (fun z : EuclideanSpace ℝ V => z.ofLp) hTxi
  simpa [T, xE, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h'

lemma eigenvector_of_qform_eq_lambdaMinS (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (hn : 0 < Fintype.card V) (x : V → ℝ) (hx : IsUnitVec x)
    (hq : qform A x = lambdaMinS A) :
    A.mulVec x = lambdaMinS A • x := by
  let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hxnorm : ‖xE‖ = 1 := (isUnitVec_iff_norm_one xE).mp hx
  have hmin : lambdaMinS A = hA.eigenvalues₀ (lastIdx hn) :=
    lambdaMinS_eq_last A hA hn
  have hinner : inner ℝ xE (Matrix.toEuclideanLin A xE) = lambdaMinS A := by
    rwa [← qform_eq_inner]
  have hsum : (∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i *
      (inner ℝ (eb A hA i) xE) ^ 2) = lambdaMinS A := by
    rwa [inner_eq_sum_eb A hA xE] at hinner
  have hnorm : (∑ i : Fin (Fintype.card V),
      (inner ℝ (eb A hA i) xE) ^ 2) = 1 := by
    have h := sum_sq_inner_eb A hA xE
    rw [hxnorm] at h
    simpa using h
  let d : Fin (Fintype.card V) → ℝ := fun i =>
    (hA.eigenvalues₀ i - lambdaMinS A) * (inner ℝ (eb A hA i) xE) ^ 2
  have hdnonneg : ∀ i ∈ Finset.univ, 0 ≤ d i := by
    intro i hi
    have hi : i ≤ lastIdx hn := Fin.mk_le_mk.mpr (by
      change i.val ≤ Fintype.card V - 1
      omega)
    have hle : lambdaMinS A ≤ hA.eigenvalues₀ i := by
      rw [hmin]
      exact hA.eigenvalues₀_antitone hi
    exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)
  have hdsum : (∑ i, d i) = 0 := by
    calc
      (∑ i, d i) = (∑ i, hA.eigenvalues₀ i *
          (inner ℝ (eb A hA i) xE) ^ 2) -
          lambdaMinS A * (∑ i, (inner ℝ (eb A hA i) xE) ^ 2) := by
            simp only [d, Finset.mul_sum]
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hnorm, hsum]; ring
  have hdzero := (Finset.sum_eq_zero_iff_of_nonneg hdnonneg).mp hdsum
  have hc0 : ∀ i : Fin (Fintype.card V), lambdaMinS A < hA.eigenvalues₀ i →
      inner ℝ (eb A hA i) xE = 0 := by
    intro i hi
    have hdi : d i = 0 := hdzero i (Finset.mem_univ i)
    have hfactor : hA.eigenvalues₀ i - lambdaMinS A ≠ 0 := sub_ne_zero.mpr (ne_of_gt hi)
    have hc2 : (inner ℝ (eb A hA i) xE) ^ 2 = 0 :=
      (mul_eq_zero.mp hdi).resolve_left hfactor
    exact sq_eq_zero_iff.mp hc2
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A
  let hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hrepr : (∑ i : Fin (Fintype.card V),
      inner ℝ (eb A hA i) xE • eb A hA i) = xE := by
    exact (eb A hA).sum_repr' xE
  have hbasis : ∀ i : Fin (Fintype.card V),
      T (eb A hA i) = hA.eigenvalues₀ i • eb A hA i := by
    intro i
    have h := hT.apply_eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) i
    change (Matrix.toEuclideanLin A) (eb A hA i) =
      hA.eigenvalues₀ i • eb A hA i at h
    exact h
  have hTxi : T xE = lambdaMinS A • xE := by
    calc
      T xE = T (∑ i : Fin (Fintype.card V),
          inner ℝ (eb A hA i) xE • eb A hA i) := by rw [hrepr]
      _ = ∑ i : Fin (Fintype.card V),
          inner ℝ (eb A hA i) xE • T (eb A hA i) := by simp
      _ = ∑ i : Fin (Fintype.card V),
          inner ℝ (eb A hA i) xE • (hA.eigenvalues₀ i • eb A hA i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hbasis i]
      _ = ∑ i : Fin (Fintype.card V),
          (lambdaMinS A * inner ℝ (eb A hA i) xE) • eb A hA i := by
            apply Finset.sum_congr rfl
            intro i hi
            by_cases hlt : lambdaMinS A < hA.eigenvalues₀ i
            · simp [hc0 i hlt]
            · have heq : hA.eigenvalues₀ i = lambdaMinS A := by
                apply le_antisymm
                · exact le_of_not_gt hlt
                · rw [hmin]
                  exact hA.eigenvalues₀_antitone (show i ≤ lastIdx hn from
                    Fin.mk_le_mk.mpr (by change i.val ≤ Fintype.card V - 1; omega))
              rw [heq]
              module
      _ = lambdaMinS A • (∑ i : Fin (Fintype.card V),
          inner ℝ (eb A hA i) xE • eb A hA i) := by simp [Finset.smul_sum, smul_smul]
      _ = lambdaMinS A • xE := by rw [hrepr]
  have h' := congrArg (fun z : EuclideanSpace ℝ V => z.ofLp) hTxi
  simpa [T, xE, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h'

theorem copy_prove_claim_1 : claim_1 := by
  intro V instF instD G instAdj
  letI : Fintype V := instF
  letI : DecidableEq V := instD
  letI : DecidableRel G.Adj := instAdj
  intro α hα0 hα1
  by_cases hV : Nonempty V
  · letI : Nonempty V := hV
    have hn : 0 < Fintype.card V := Fintype.card_pos
    let A := aMatrix G α
    have hA : A.IsHermitian := aMatrix_isHermitian G α
    have hmax : lambdaMax (aMatrix G α) = hA.eigenvalues₀ (firstIdx hn) :=
      lambdaMaxGX7f31a9_eq_first G α hn
    have hmin : lambdaMin (aMatrix G α) = hA.eigenvalues₀ (lastIdx hn) :=
      lambdaMinG_eq_last G α hn
    let xmax : V → ℝ := (eb A hA (firstIdx hn)).ofLp
    let xmin : V → ℝ := (eb A hA (lastIdx hn)).ofLp
    have hxmax : IsUnitVec xmax :=
      (isUnitVec_iff_norm_one (eb A hA (firstIdx hn))).mpr
        (OrthonormalBasis.norm_eq_one (eb A hA) (firstIdx hn))
    have hxmin : IsUnitVec xmin :=
      (isUnitVec_iff_norm_one (eb A hA (lastIdx hn))).mpr
        (OrthonormalBasis.norm_eq_one (eb A hA) (lastIdx hn))
    have heigmax : A.mulVec xmax = lambdaMax (aMatrix G α) • xmax := by
      dsimp [xmax]
      rw [mulVec_eb, hmax]
    have heigmin : A.mulVec xmin = lambdaMin (aMatrix G α) • xmin := by
      dsimp [xmin]
      rw [mulVec_eb, hmin]
    have hqmax : qform A xmax = lambdaMax (aMatrix G α) := qform_eq_of_eigen A _ xmax hxmax heigmax
    have hqmin : qform A xmin = lambdaMin (aMatrix G α) := qform_eq_of_eigen A _ xmin hxmin heigmin
    have hupper : ∀ x : V → ℝ, IsUnitVec x → qform A x ≤ lambdaMax (aMatrix G α) := by
      intro x hx
      have hxnorm : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ V)‖ = 1 :=
        (isUnitVec_iff_norm_one _).mp hx
      have h := inner_le_max A hA hn (WithLp.toLp 2 x)
      rw [hxnorm] at h
      simp only [one_pow, mul_one] at h
      rw [qform_eq_inner, hmax]
      exact h
    have hlower : ∀ x : V → ℝ, IsUnitVec x → lambdaMin (aMatrix G α) ≤ qform A x := by
      intro x hx
      have hxnorm : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ V)‖ = 1 :=
        (isUnitVec_iff_norm_one _).mp hx
      have h := inner_ge_min A hA hn (WithLp.toLp 2 x)
      rw [hxnorm] at h
      simp only [one_pow, mul_one] at h
      rw [qform_eq_inner, hmin]
      exact h
    refine ⟨?_, ?_, ?_⟩
    · symm
      apply le_antisymm
      · apply csSup_le (s := {r : ℝ | ∃ x : V → ℝ, IsUnitVec x ∧ r = qform A x})
        · exact ⟨lambdaMax (aMatrix G α), xmax, hxmax, hqmax.symm⟩
        · rintro r ⟨x, hx, rfl⟩
          exact hupper x hx
      · apply le_csSup (s := {r : ℝ | ∃ x : V → ℝ, IsUnitVec x ∧ r = qform A x})
        · exact ⟨lambdaMax (aMatrix G α), by rintro r ⟨x, hx, rfl⟩; exact hupper x hx⟩
        · exact ⟨xmax, hxmax, hqmax.symm⟩
    · symm
      apply le_antisymm
      · apply csInf_le (s := {r : ℝ | ∃ x : V → ℝ, IsUnitVec x ∧ r = qform A x})
        · exact ⟨lambdaMin (aMatrix G α), by rintro r ⟨x, hx, rfl⟩; exact hlower x hx⟩
        · exact ⟨xmin, hxmin, hqmin.symm⟩
      · apply le_csInf (s := {r : ℝ | ∃ x : V → ℝ, IsUnitVec x ∧ r = qform A x})
        · exact ⟨lambdaMin (aMatrix G α), xmin, hxmin, hqmin.symm⟩
        · rintro r ⟨x, hx, rfl⟩
          exact hlower x hx
    · intro x hx
      constructor
      · constructor
        · intro hq
          apply eigenvector_of_qform_eq_lambdaMaxS A hA hn x hx
          simpa [lambdaMax, lambdaMaxS, eigenSet, eigenSetS] using hq.symm
        · intro heig
          exact (qform_eq_of_eigen A _ x hx heig).symm
      · constructor
        · intro hq
          apply eigenvector_of_qform_eq_lambdaMinS A hA hn x hx
          simpa [lambdaMin, lambdaMinS, eigenSet, eigenSetS] using hq.symm
        · intro heig
          exact (qform_eq_of_eigen A _ x hx heig).symm
  · haveI : IsEmpty V := ⟨fun v => hV ⟨v⟩⟩
    have hmax0 : lambdaMax (aMatrix G α) = 0 := lambdaMaxGX7f31a9_eq_zero_of_isEmpty G α
    have hmin0 : lambdaMin (aMatrix G α) = 0 := lambdaMinG_eq_zero_of_isEmpty G α
    have hunit : ∀ x : V → ℝ, ¬ IsUnitVec x := by
      intro x hx
      change (∑ v, (x v) ^ 2) = 1 at hx
      have h : (0 : ℝ) = 1 := by simpa using hx
      norm_num at h
    refine ⟨?_, ?_, ?_⟩
    · simp [hmax0, hunit]
    · simp [hmin0, hunit]
    · intro x hx
      exact (hunit x hx).elim

theorem refute_claim_10 : ¬ Audit.A4849.claim_10 := by
  intro h
  have hb := h PEmpty inferInstance inferInstance
    (⊥ : SimpleGraph PEmpty) (Classical.decRel _) (1 / 2)
  have hz : lambdaMax (aMatrix (⊥ : SimpleGraph PEmpty) (1 / 2)) = 0 :=
    lambdaMaxGX7f31a9_eq_zero_of_isEmpty _ _
  have hd : (⊥ : SimpleGraph PEmpty).maxDegree = 0 := SimpleGraph.maxDegree_bot_eq_zero
  have hb' := hb.1 (by norm_num) (by norm_num)
  have hb0 : (1 / 2 : ℝ) * ((⊥ : SimpleGraph PEmpty).maxDegree + 1) ≤ 0 :=
    hb'.trans_eq hz
  rw [hd] at hb0
  norm_num at hb0

theorem prove_claim_1 : Audit.A4849.claim_1 := copy_prove_claim_1

end Sub.S5184
