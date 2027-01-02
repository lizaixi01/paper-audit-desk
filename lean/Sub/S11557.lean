import Mathlib
import Audit.A3313

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11557

-- S11332
open Matrix Finset Polynomial Audit.A3313
open scoped Matrix Kronecker Classical

-- Work with characteristic polynomials throughout, retaining all multiplicities.
lemma s11332_tensorDetEval {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} {z : J → ℂ} (h : rdRoots A z) (f : ℂ[X]) :
    (aeval A f).det = ∏ j, f.eval (z j) := by
  have hf := IsAlgClosed.splits f
  induction hf using Submonoid.closure_induction with
  | mem p hp =>
    obtain (⟨r, rfl⟩ | ⟨a, rfl⟩) := hp
    · simp [aeval_C, Algebra.algebraMap_eq_smul_one]
    · have eh : (aeval A) (X + C a) = -(Matrix.scalar J (-a) - A) := by
        rw [map_add, aeval_X, aeval_C, map_neg, neg_sub, sub_neg_eq_add]
        rfl
      unfold rdRoots at h
      rw [eh, Matrix.det_neg, ← Matrix.eval_charpoly, h, eval_prod]
      rw [show (-1 : ℂ) ^ Fintype.card J = ∏ _ : J, (-1 : ℂ) by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      simp only [eval_sub, eval_add, eval_X, eval_C]
      ring
  | one => simp
  | mul f g _ _ hf hg =>
    rw [map_mul, Matrix.det_mul, hf, hg, ← Finset.prod_mul_distrib]
    simp only [eval_mul]

lemma s11332_tensorRootsPow {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} {z : J → ℂ} (h : rdRoots A z) (n : ℕ) :
    rdRoots (A ^ n) (fun j => z j ^ n) := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly, eval_prod]
  have he := s11332_tensorDetEval h (C t - X ^ n)
  simp only [map_sub, aeval_C, map_pow, aeval_X, eval_sub, eval_C, eval_pow, eval_X] at he ⊢
  exact he

lemma s11332_tensorTracePow {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} {z : J → ℂ} (h : rdRoots A z) (n : ℕ) :
    (A ^ n).trace = ∑ j, z j ^ n := by
  have hp := s11332_tensorRootsPow h n
  unfold rdRoots at hp
  rw [Matrix.trace_eq_sum_roots_charpoly, hp]
  have hr := Polynomial.roots_multiset_prod_X_sub_C
    ((Finset.univ : Finset J).val.map fun j => z j ^ n)
  rw [Multiset.map_map] at hr
  exact congrArg Multiset.sum hr

lemma s11332_tensorEnum (J : Type) [Fintype J] [DecidableEq J] (A : Matrix J J ℂ) :
    ∃ z, rdRoots A z := by
  have hs := IsAlgClosed.splits A.charpoly
  have hcard : Fintype.card J = Fintype.card A.charpoly.roots.ToType := by
    rw [Multiset.card_coe, ← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨fun i => (e i).fst, ?_⟩
  unfold rdRoots
  refine (hs.eq_prod_roots_of_monic A.charpoly_monic).trans ?_
  rw [← Multiset.map_univ]
  exact (Fintype.prod_equiv e (fun i => X - C (e i).fst)
    (fun j => X - C j.fst) (fun _ => rfl)).symm

-- Power sums determine each multiplicity by interpolation on the union
-- of the two candidate spectra.
lemma s11332_tensorFactorUnique {J : Type} [Fintype J] {w z : J → ℂ}
    (h : ∀ n : ℕ, ∑ j, w j ^ n = ∑ j, z j ^ n) :
    ∏ j, (X - C (w j)) = ∏ j, (X - C (z j)) := by
  have hpoly : ∀ f : ℂ[X], ∑ j, f.eval (w j) = ∑ j, f.eval (z j) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [eval_add, Finset.sum_add_distrib, hf, hg]
    | monomial n c => simp only [eval_monomial, ← Finset.mul_sum, h n]
  let s := Finset.univ.image w ∪ Finset.univ.image z
  have hw : ∀ i ∈ Finset.univ, w i ∈ s :=
    fun i hi => mem_union_left _ (mem_image_of_mem w hi)
  have hz : ∀ i ∈ Finset.univ, z i ∈ s :=
    fun i hi => mem_union_right _ (mem_image_of_mem z hi)
  let f : ℂ → ℂ[X] := fun a => X - C a
  refine (Finset.prod_fiberwise_of_maps_to' hw f).symm.trans ?_
  refine Eq.trans ?_ (Finset.prod_fiberwise_of_maps_to' hz f)
  refine Finset.prod_congr rfl (fun a ha => ?_)
  let b := Lagrange.basis s (id : ℂ → ℂ) a
  have he : ∀ x ∈ s, b.eval x = if x = a then 1 else 0 := by
    intro x hx
    by_cases e : x = a
    · subst x
      rw [ite_eq_left rfl]
      exact Lagrange.eval_basis_self (v := id) (Set.injOn_id _) ha
    · rw [ite_eq_right e]
      exact Lagrange.eval_basis_of_ne (v := id) (Ne.symm e) hx
  have hc : (#{j | w j = a} : ℂ) = (#{j | z j = a} : ℂ) := by
    rw [← Finset.sum_boole, ← Finset.sum_boole]
    refine Eq.trans ?_ ((hpoly b).trans ?_)
    · exact Finset.sum_congr rfl (fun i hi => (he _ (hw i hi)).symm)
    · exact Finset.sum_congr rfl (fun i hi => he _ (hz i hi))
  have hc' : #{j | w j = a} = #{j | z j = a} := by exact_mod_cast hc
  rw [Finset.prod_const, Finset.prod_const, hc']

lemma s11332_tensorRootsOfTracePow {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} {z : J → ℂ}
    (h : ∀ n : ℕ, (A ^ n).trace = ∑ j, z j ^ n) : rdRoots A z := by
  obtain ⟨w, hw⟩ := s11332_tensorEnum J A
  exact Eq.trans hw (s11332_tensorFactorUnique (fun n => (s11332_tensorTracePow hw n).symm.trans (h n)))

-- Mixed moments of a sum follow from the multiplication law and the
-- traces of individual terms. No eigenbasis is required.
lemma s11332_tensorSumRoots {J K F : Type} [Fintype J] [DecidableEq J] [Add K] [Fintype F]
    (T : K → Matrix J J ℂ) (v : K → J → ℂ)
    (hT : ∀ k l, T k * T l = T (k + l))
    (hv : ∀ k l j, v k j * v l j = v (k + l) j)
    (ht : ∀ k, (T k).trace = ∑ j, v k j) (p : F → K) :
    rdRoots (∑ a, T (p a)) (fun j => ∑ a, v (p a) j) := by
  let S := ∑ a, T (p a)
  let x := fun j => ∑ a, v (p a) j
  have hmul (k : K) : T k * S = ∑ a, T (k + p a) := by
    dsimp [S]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => hT _ _)
  have mixed : ∀ (n : ℕ) (k : K), (T k * S ^ n).trace = ∑ j, v k j * x j ^ n := by
    intro n
    induction n with
    | zero => intro k; simp [ht k]
    | succ n hn =>
      intro k
      rw [pow_succ', ← mul_assoc, hmul, Finset.sum_mul, Matrix.trace_sum]
      simp_rw [hn, ← hv]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.sum_mul, ← Finset.mul_sum, pow_succ', ← mul_assoc]

  apply s11332_tensorRootsOfTracePow
  intro n
  change (S ^ n).trace = ∑ j, x j ^ n
  cases n with
  | zero => simp
  | succ n =>
    have he : S * S ^ n = ∑ a, T (p a) * S ^ n := Finset.sum_mul _ _ _
    rw [pow_succ', he, Matrix.trace_sum]
    simp_rw [mixed]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_mul, pow_succ']

-- [REPAIR] Lemma 2.7 prints i in the range following μ_j. The two
-- formulas and the order n of B identify j as the second index, 1 to n.
-- Spectra are taken over ℂ with multiplicity. The frozen statement also
-- allows a matrix of order zero, in which case both output lists are empty.
-- The proof does not require the asserted simultaneous diagonalization.
-- 隐含条件与退化情形：复谱按重数计，第二个下标遍历第二个矩阵。任一矩阵为零阶时，两个结果谱都为空。
theorem prove_claim_7 : Audit.A3313.claim_7 := by
  intro U W _ _ _ _ A B z w hz hw
  let T := fun k : ℕ × ℕ => (A ^ k.1) ⊗ₖ (B ^ k.2)
  let v := fun (k : ℕ × ℕ) (j : U × W) => z j.1 ^ k.1 * w j.2 ^ k.2
  have hT : ∀ k l, T k * T l = T (k + l) := by
    intro k l
    dsimp [T]
    rw [← Matrix.mul_kronecker_mul, ← pow_add, ← pow_add]
  have hv : ∀ k l j, v k j * v l j = v (k + l) j := by
    intro k l j
    dsimp [v]
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
  have ht : ∀ k, (T k).trace = ∑ j, v k j := by
    intro k
    dsimp [T, v]
    rw [Matrix.trace_kronecker, s11332_tensorTracePow hz, s11332_tensorTracePow hw, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  constructor
  · simpa [T, v] using s11332_tensorSumRoots T v hT hv ht (fun _ : Unit => (1, 1))
  · simpa [T, v, Fintype.sum_bool] using s11332_tensorSumRoots T v hT hv ht
      (fun b : Bool => if b then (1, 0) else (0, 1))

-- [REPAIR] In Lemma 2.8, the factors 1 to ν form a nonempty finite family.
-- As in Lemma 2.7, a factor of order zero gives an empty spectrum for the
-- full product. The frozen statement includes q = 0. Then the matrix sum
-- is zero and each index tuple contributes the empty scalar sum, also zero.
-- All spectra are over ℂ with multiplicity. Commuting matrices need not
-- be simultaneously diagonalizable, so we use their mixed traces instead.
-- 隐含条件与退化情形：指标族非空，因子可为零阶。若求和项数为零，矩阵和与每个指标元组对应的标量和均为零。
theorem prove_claim_8 : Audit.A3313.claim_8 := by
  intro I _ _ _ X _ _ M z hz
  let v := fun (k : I → ℕ) (u : ∀ i, X i) => ∏ i, z i (u i) ^ k i
  have hT : ∀ k l, rdMon M k * rdMon M l = rdMon M (k + l) := by
    intro k l
    ext u w
    simp only [Matrix.mul_apply, rdMon, Matrix.of_apply, Pi.add_apply, pow_add]
    simp only [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum
      (fun i (j : X i) => (M i ^ k i) (u i) j * (M i ^ l i) j (w i))).symm
  have hv : ∀ k l u, v k u * v l u = v (k + l) u := by
    intro k l u
    simp only [v, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  have ht : ∀ k, (rdMon M k).trace = ∑ u, v k u := by
    intro k
    have he : (rdMon M k).trace = ∏ i, (M i ^ k i).trace := by
      exact (Fintype.prod_sum (fun i (x : X i) => (M i ^ k i) x x)).symm
    rw [he]
    simp_rw [fun i => s11332_tensorTracePow (hz i) (k i)]
    exact Fintype.prod_sum (fun i (x : X i) => z i x ^ k i)
  constructor
  · intro k
    simpa only [Fintype.sum_unique] using s11332_tensorSumRoots (rdMon M) v hT hv ht (fun _ : Unit => k)
  · intro q p
    exact s11332_tensorSumRoots (rdMon M) v hT hv ht p

-- S11333
open Audit.A3313 Finset Matrix


variable {V₃₃ W : Type} {n₃₃ m r s : ℕ}

def s11333_idx (hn : 0 < n₃₃) (i : ℕ) : Fin n₃₃ := ⟨i % n₃₃, Nat.mod_lt _ hn⟩

lemma s11333_idx_val (hn : 0 < n₃₃) (i : Fin n₃₃) : s11333_idx hn i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/- Distinct real eigenvalues, one per column, exhaust the characteristic
   roots with multiplicity. This does not require a spectral theorem. -/
lemma s11333_read_eigenvectors [Fintype V₃₃] [DecidableEq V₃₃] (A : SgM V₃₃) (f : V₃₃ → ℝ)
    (hf : Function.Injective f)
    (h : ∀ i, ∃ u : V₃₃ → ℝ, u ≠ 0 ∧ A *ᵥ u = f i • u) :
    sgSpec A = sgValues f := by
  choose v hv he using h
  let U : SgM V₃₃ := Matrix.of fun i j => v j i
  have hu : LinearIndependent ℝ U.col := by
    apply Module.End.eigenvectors_linearIndependent' A.mulVecLin f hf v
    intro i
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨he i, hv i⟩
  have u := (Matrix.isUnit_iff_isUnit_det U).mp (linearIndependent_col_iff_isUnit.mp hu)
  have e : A * U = U * diagonal f := by
    ext i j
    rw [mul_diagonal]
    exact (congrFun (he j) i).trans (mul_comm (f j) (v j i))
  have eq : A.charpoly = (diagonal f).charpoly := by
    rw [← mul_one A, ← mul_nonsing_inv U u, ← Matrix.mul_assoc, e,
      charpoly_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul U u, one_mul]
  rw [sgSpec, eq, charpoly_diagonal, Polynomial.roots_prod _ _ (by
    simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
  simp [sgValues]

/- Products of edge signs along the initial segment give a nonzero
   switching factor at each vertex. -/


lemma s11333_path_switch {A : SgM (Fin n₃₃)} (h : sgPath A r) :
    ∃ f : Fin n₃₃ → ℝ, (∀ i, f i ≠ 0) ∧
      ∀ i j, A i j * f j = f i * (sgNext i j + sgNext j i) := by
  obtain ⟨hn, _, ha, _, he⟩ := h
  let f := fun i : Fin n₃₃ => sgProd A i.val (s11333_idx hn)
  have forward (i j : Fin n₃₃) (e : i.val+1 = j.val) : f i * A i j = f j := by
    unfold f sgProd
    conv => rhs; rw [← e, prod_range_succ]
    rw [s11333_idx_val, e, s11333_idx_val]
  have nz (i j : Fin n₃₃) (e : i.val+1 = j.val) : A i j ≠ 0 := by
    intro hh
    have t := he i j
    simp [hh, sgNext, e, show j.val+1 ≠ i.val by omega] at t
  refine ⟨f, ?_, ?_⟩
  · intro i
    apply prod_ne_zero_iff.mpr
    intro k hk
    have h := mem_range.mp hk
    apply nz
    simp only [s11333_idx, Nat.mod_eq_of_lt (show k < n₃₃ by omega),
      Nat.mod_eq_of_lt (show k+1 < n₃₃ by omega)]
  · intro i j
    by_cases p : i.val+1 = j.val
    · rw [← forward i j p, mul_left_comm, show A i j * A i j = 1 by
          rcases ha.2.2 i j with h|h|h
          · exact (nz i j p h).elim
          · simp [h]
          · simp [h]]
      simp [sgNext, p, show j.val+1 ≠ i.val by omega]
    by_cases q : j.val+1 = i.val
    · rw [ha.2.1, mul_comm, forward j i q]
      simp [sgNext, q, p]
    have hz : A i j = 0 := abs_eq_zero.mp (by simp [he, sgNext, p, q])
    simp [hz, sgNext, p, q]

/- At vertex i, a scalar mode w is sampled at i+1. The two boundary
   values are w 0 and w (n+1), both omitted from the adjacency sum. -/
lemma s11333_right_step (w : ℕ → ℝ) (i : Fin n₃₃) :
    (∑ j : Fin n₃₃, sgNext i j * w (j.val+1)) =
      w (i.val+2) - (if i.val+1=n₃₃ then 1 else 0)*w (n₃₃+1) := by
  by_cases h : i.val+1 = n₃₃
  · have hz (j : Fin n₃₃) : n₃₃ ≠ j.val := by omega
    simp [sgNext, hz, h, show i.val+2 = n₃₃+1 by omega]
  let k : Fin n₃₃ := ⟨i.val+1, by omega⟩
  have e (j : Fin n₃₃) : i.val+1 = j.val ↔ k = j := by rw [Fin.ext_iff]
  simp [sgNext, e, h, k]

lemma s11333_left_step (w : ℕ → ℝ) (i : Fin n₃₃) :
    (∑ j : Fin n₃₃, sgNext j i * w (j.val+1)) =
      w i.val - (if i.val=0 then 1 else 0)*w 0 := by
  by_cases h : i.val = 0
  · simp [sgNext,h]
  let k : Fin n₃₃ := ⟨i.val-1, by omega⟩
  have e (j : Fin n₃₃) : j.val+1 = i.val ↔ k = j := by rw [Fin.ext_iff]; unfold k; dsimp; omega
  simp [sgNext, e, h, k, Nat.sub_add_cancel (show 1 ≤ i.val by omega)]

noncomputable def s11333_mode (f : Fin n₃₃ → ℝ) (w : ℕ → ℝ) (i : Fin n₃₃) := f i * w (i.val+1)

lemma s11333_mode_ne (hn : 0 < n₃₃) {f : Fin n₃₃ → ℝ} (hf : ∀ i, f i ≠ 0) {w : ℕ → ℝ}
    (hw : w 1 ≠ 0) : s11333_mode f w ≠ 0 :=
  fun h => mul_ne_zero (hf ⟨0,hn⟩) hw (congrFun h ⟨0,hn⟩)

lemma s11333_apply_mode {A : SgM (Fin n₃₃)} {f : Fin n₃₃ → ℝ}
    (h : ∀ i j, A i j * f j = f i * (sgNext i j + sgNext j i))
    (w : ℕ → ℝ) (i : Fin n₃₃) :
    (A *ᵥ s11333_mode f w) i = f i * (w i.val + w (i.val+2) -
      (if i.val=0 then 1 else 0)*w 0 - (if i.val+1=n₃₃ then 1 else 0)*w (n₃₃+1)) := by
  change (∑ j, A i j * (f j * w (j.val+1))) = _
  simp_rw [← mul_assoc, h, mul_assoc, add_mul]
  rw [← Finset.mul_sum, sum_add_distrib, s11333_right_step, s11333_left_step]
  ring

lemma s11333_path_average {A : SgM (Fin n₃₃)} (h : sgPath A r) :
    sgAvg A = 2-2/(n₃₃:ℝ) := by
  have hn := h.1
  have e (i : Fin n₃₃) : i.val+1=n₃₃ ↔ n₃₃-1=i.val := by omega
  have z (i : Fin n₃₃) : i.val=0 ↔ 0=i.val := eq_comm
  unfold sgAvg
  simp_rw [sgPdeg h, e, z]
  rw [sum_sub_distrib, sum_add_distrib, sgPosSum, sgPosSum, ite_eq_left hn,
    ite_eq_left (show n₃₃-1<n₃₃ by omega)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n₃₃:ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma s11333_path_lap {A : SgM (Fin n₃₃)} (h : sgPath A r) :
    sgL A = (2:ℝ) • (1:SgM (Fin n₃₃)) - sgEnds n₃₃ - A := by
  unfold sgL sgD sgEnds
  congr 1
  ext i j
  by_cases e : i = j <;> simp [e,sgPdeg h]

/- The angle families for the two matrices share the same strictly
   monotone cosine ordering on the closed interval [0, π]. -/
noncomputable def s11333_angle (d : ℝ) (j : Fin n₃₃) : ℝ := Real.pi * sgI j / d

lemma s11333_idx_bounds (j : Fin n₃₃) : 0 < sgI j ∧ sgI j ≤ n₃₃ := by
  unfold sgI
  exact ⟨by positivity, by exact_mod_cast j.isLt⟩

lemma s11333_angle_pos {d : ℝ} (hd : (n₃₃:ℝ) ≤ d) (j : Fin n₃₃) : 0 < s11333_angle d j := by
  obtain ⟨h, hi⟩ := s11333_idx_bounds j
  exact div_pos (mul_pos Real.pi_pos h) (h.trans_le (hi.trans hd))

lemma s11333_angle_le {d : ℝ} (hd : (n₃₃:ℝ) ≤ d) (j : Fin n₃₃) : s11333_angle d j ≤ Real.pi := by
  obtain ⟨h, hi⟩ := s11333_idx_bounds j
  rw [s11333_angle, div_le_iff₀ (h.trans_le (hi.trans hd))]
  exact mul_le_mul_of_nonneg_left (hi.trans hd) Real.pi_pos.le

lemma s11333_angle_lt {d : ℝ} {j : Fin n₃₃} (h : sgI j < d) : s11333_angle d j < Real.pi := by
  rw [s11333_angle, div_lt_iff₀ ((s11333_idx_bounds j).1.trans h)]
  exact mul_lt_mul_of_pos_left h Real.pi_pos

lemma s11333_cosine_injective {d : ℝ} (hd : (n₃₃:ℝ) ≤ d) :
    Function.Injective (fun j : Fin n₃₃ => Real.cos (s11333_angle d j)) := by
  intro i j e
  have hx (k : Fin n₃₃) : s11333_angle d k ∈ Set.Icc 0 Real.pi :=
    ⟨(s11333_angle_pos hd k).le, s11333_angle_le hd k⟩
  have eq := Real.strictAntiOn_cos.injOn (hx i) (hx j) e
  obtain ⟨h, hi⟩ := s11333_idx_bounds i
  have hz := (h.trans_le (hi.trans hd)).ne'
  have ee := mul_left_cancel₀ Real.pi_pos.ne' ((div_left_inj₀ hz).mp eq)
  unfold sgI at ee
  apply Fin.ext
  exact_mod_cast add_right_cancel ee

lemma s11333_lap_zero (i : Fin n₃₃) :
    (sgLast i → 2*(1+sgPC i) = 0) ∧ (¬sgLast i → 0 < 2*(1+sgPC i)) := by
  have hp := s11333_angle_pos (le_refl (n₃₃:ℝ)) i
  constructor
  · intro h
    have he : sgI i = (n₃₃:ℝ) := by unfold sgI; exact_mod_cast h
    have hn : (n₃₃:ℝ) ≠ 0 := ((s11333_idx_bounds i).1.trans_le (s11333_idx_bounds i).2).ne'
    rw [sgPC, he, mul_div_cancel_right₀ _ hn, Real.cos_pi]
    norm_num
  · intro h
    have hu : sgI i < (n₃₃:ℝ) := by
      unfold sgLast at h
      unfold sgI
      exact_mod_cast (show i.val+1 < n₃₃ by omega)
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hp.le le_rfl (s11333_angle_lt hu)
    rw [Real.cos_pi] at hcos
    change 0 < 2*(1 + Real.cos (s11333_angle n₃₃ i))
    linarith

/- The sine recurrence with zero boundary values diagonalizes adjacency. -/
lemma s11333_sine_mode {A : SgM (Fin n₃₃)} (h : sgPath A r) (j : Fin n₃₃) :
    ∃ u : Fin n₃₃ → ℝ, u ≠ 0 ∧ A *ᵥ u = (2 * sgPathCos j) • u := by
  obtain ⟨f, hf, he⟩ := s11333_path_switch h
  let a := s11333_angle ((n₃₃:ℝ)+1) j
  let w (m : ℕ) := Real.sin (m*a)
  have ap : 0 < a := s11333_angle_pos (by linarith) j
  have au : a < Real.pi := s11333_angle_lt (by linarith [(s11333_idx_bounds j).2])
  have hw : w 1 ≠ 0 := by
    simpa [w] using (Real.sin_pos_of_pos_of_lt_pi ap au).ne'
  have hl : w 0 = 0 := by simp [w]
  have hr : w (n₃₃+1) = 0 := by
    have ee : ((n₃₃+1:ℕ):ℝ)*a = ((j.val+1:ℕ):ℝ)*Real.pi := by
      unfold a s11333_angle sgI
      push_cast
      have hn : (n₃₃:ℝ)+1 ≠ 0 := by positivity
      field_simp
    rw [show w (n₃₃+1) = Real.sin (((n₃₃+1:ℕ):ℝ)*a) from rfl, ee, Real.sin_nat_mul_pi]
  have recw (m : ℕ) : w m + w (m+2) = 2 * Real.cos a * w (m+1) := by
    unfold w
    push_cast
    rw [add_comm, Real.sin_add_sin,
      show (((m:ℝ)+2)*a + m*a)/2 = ((m:ℝ)+1)*a by ring,
      show (((m:ℝ)+2)*a - m*a)/2 = a by ring]
    ring
  refine ⟨s11333_mode f w, s11333_mode_ne h.1 hf hw, ?_⟩
  funext i
  rw [s11333_apply_mode he, hl, hr, recw]
  change _ = (2*Real.cos a) * (f i * w (i.val+1))
  ring

lemma s11333_path_adjacency {A : SgM (Fin n₃₃)} (h : sgPath A r) :
    sgSpec A = sgValues (fun i : Fin n₃₃ => 2*sgPathCos i) := by
  apply s11333_read_eigenvectors A _ _ (s11333_sine_mode h)
  intro i j e
  exact s11333_cosine_injective (d := (n₃₃:ℝ)+1) (by linarith) (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e)

/- For the Laplacian, use a half-shifted cosine with reflecting
   boundaries. The complementary angle keeps the paper's indexing. -/
lemma s11333_cosine_mode {A : SgM (Fin n₃₃)} (h : sgPath A r) (j : Fin n₃₃) :
    ∃ u : Fin n₃₃ → ℝ, u ≠ 0 ∧ sgL A *ᵥ u = (2 * (1 + sgPC j)) • u := by
  obtain ⟨f, hf, he⟩ := s11333_path_switch h
  let a := Real.pi - s11333_angle n₃₃ j
  let w (m : ℕ) := Real.cos (((m:ℝ)-1/2)*a)
  have ap : 0 ≤ a := sub_nonneg.mpr (s11333_angle_le le_rfl j)
  have au : a < Real.pi := sub_lt_self _ (s11333_angle_pos le_rfl j)
  have hw : w 1 ≠ 0 := by
    apply (Real.cos_pos_of_mem_Ioo _).ne'
    push_cast
    constructor <;> linarith [Real.pi_pos]
  have hl : w 0 = w 1 := by
    unfold w
    push_cast
    rw [show ((0:ℝ) - 1/2)*a = -((1 - 1/2)*a) by ring, Real.cos_neg]
  have hr : w (n₃₃+1) = w n₃₃ := by
    have hn : (n₃₃:ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
    have hn0 : Real.sin (n₃₃*a) = 0 := by
      have ee : (n₃₃:ℝ)*a = (n₃₃:ℝ)*Real.pi - ((j.val+1:ℕ):ℝ)*Real.pi := by
        unfold a s11333_angle sgI
        push_cast
        field_simp
      rw [ee, Real.sin_sub, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
      ring
    unfold w
    push_cast
    rw [show ((n₃₃:ℝ)+1-1/2)*a = n₃₃*a + a/2 by ring,
      show ((n₃₃:ℝ)-1/2)*a = n₃₃*a - a/2 by ring, Real.cos_add, Real.cos_sub, hn0]
    ring
  have recw (m : ℕ) : w m + w (m+2) = -(2 * sgPC j) * w (m+1) := by
    unfold w
    push_cast
    rw [add_comm, Real.cos_add_cos,
      show (((m:ℝ)+2-1/2)*a + (m-1/2)*a)/2 = ((m:ℝ)+1-1/2)*a by ring,
      show (((m:ℝ)+2-1/2)*a - (m-1/2)*a)/2 = a by ring,
      show Real.cos a = -sgPC j from Real.cos_pi_sub _]
    ring
  refine ⟨s11333_mode f w, s11333_mode_ne h.1 hf hw, ?_⟩
  funext i
  have cl : (if i.val=0 then (1:ℝ) else 0)*w 0 =
      (if i.val=0 then (1:ℝ) else 0)*w (i.val+1) := by
    by_cases hi : i.val=0 <;> simp [hi,hl]
  have cr : (if i.val+1=n₃₃ then (1:ℝ) else 0)*w (n₃₃+1) =
      (if i.val+1=n₃₃ then (1:ℝ) else 0)*w (i.val+1) := by
    by_cases hi : i.val+1=n₃₃ <;> simp [hi,hr]
  rw [sgL, sgD, sub_mulVec, Pi.sub_apply, mulVec_diagonal, sgPdeg h,
    s11333_apply_mode he, cl, cr, recw, Pi.smul_apply, smul_eq_mul]
  unfold s11333_mode
  ring

lemma s11333_path_laplacian {A : SgM (Fin n₃₃)} (h : sgPath A r) :
    sgSpec (sgL A) = sgValues (fun i : Fin n₃₃ => 2*(1+sgPC i)) := by
  apply s11333_read_eigenvectors (sgL A) _ _ (s11333_cosine_mode h)
  intro i j e
  apply s11333_cosine_injective (le_refl (n₃₃:ℝ))
  change sgPC i = sgPC j
  dsimp at e
  linarith

-- 退化情形：路径可只有一个顶点，此时两个端点重合，两项端点修正都要计入。
theorem prove_claim_23 : Audit.A3313.claim_23 := by
  -- L586 and L597-606 include a path with a single vertex. Its two endpoint corrections coincide.
  intro n₃₃ r A h
  exact ⟨s11333_path_average h, s11333_path_adjacency h, s11333_path_lap h, s11333_path_laplacian h, s11333_lap_zero⟩

lemma s11333_idx_end (hn : 0 < n₃₃) : s11333_idx hn n₃₃ = s11333_idx hn 0 := by
  ext; simp [s11333_idx]

lemma s11333_consecutive (hn : 0 < n₃₃) (i j : Fin n₃₃) :
    j = s11333_idx hn (i.val+1) ↔ i.val + 1 = j.val ∨ i.val+1 = n₃₃ ∧ j.val = 0 := by
  rw [Fin.ext_iff]
  by_cases h : i.val+1 = n₃₃
  · simp [s11333_idx,h]; omega
  · simp [s11333_idx,Nat.mod_eq_of_lt (by omega : i.val + 1 < n₃₃),h,eq_comm]

lemma s11333_ring_edges {A : SgM (Fin n₃₃)} (h : sgRing A r) (hn : 0 < n₃₃) (i j : Fin n₃₃) :
    A i j ≠ 0 ↔ j = s11333_idx hn (i.val+1) ∨ i = s11333_idx hn (j.val+1) := by
  rw [s11333_consecutive,s11333_consecutive,← abs_ne_zero, h.2.2.2.2]
  unfold sgNext
  split_ifs <;> norm_num <;> omega

lemma s11333_ring_data {A : SgM (Fin n₃₃)} (h : sgRing A r) (hn : 0 < n₃₃) :
    sgCycle A n₃₃ (s11333_idx hn) ∧ sgProd A n₃₃ (s11333_idx hn) = (-1 : ℝ) ^ r := by
  have hc : sgCycle A n₃₃ (s11333_idx hn) := by
    refine ⟨h.1,s11333_idx_end hn,?_,?_⟩
    · intro i hi j hj e
      have eq := congrArg Fin.val e
      change i < n₃₃ at hi
      change j < n₃₃ at hj
      simpa only [s11333_idx,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using eq
    · intro i hi
      apply (s11333_ring_edges h hn _ _).mpr
      exact .inl (by simp [s11333_idx,Nat.mod_eq_of_lt hi])
  let b : Fin n₃₃ → Fin n₃₃ → ℝ := fun i j =>
    if j = s11333_idx hn (i.val+1) ∧ A i j = -1 then 1 else 0
  have both (i j : Fin n₃₃) :
      (if A i j = -1 then (1:ℝ) else 0) = b i j + b j i := by
    have hg := h.1
    dsimp [b]
    rw [h.2.2.1.2.1 j i]
    by_cases e : A i j = -1
    · have hor := (s11333_ring_edges h hn i j).mp (by rw [e]; norm_num)
      have dis : ¬(j = s11333_idx hn (i.val+1) ∧ i = s11333_idx hn (j.val+1)) := by
        rw [s11333_consecutive,s11333_consecutive]; omega
      rcases hor with k|k
      · rw [ite_eq_left e, ite_eq_left ⟨k,e⟩, ite_eq_right (fun q => dis ⟨k,q.1⟩),add_zero]
      · rw [ite_eq_left e, ite_eq_right (fun q => dis ⟨q.1,k⟩), ite_eq_left ⟨k,e⟩,zero_add]
    · simp [e]
  let Q := fun i : ℕ => A (s11333_idx hn i) (s11333_idx hn (i+1)) = -1
  have row (i : Fin n₃₃) : (∑ j, b i j) = if Q i.val then (1:ℝ) else 0 := by
    simp [b,Q,ite_and,s11333_idx_val]
  have count : ((range n₃₃).filter Q).card = r := by
    have rev : (∑ i, ∑ j, b j i) = ∑ i, ∑ j, b i j := sum_comm
    have k := h.2.2.2.1
    simp only [sgNegEdges,both,sum_add_distrib,rev,row] at k
    rw [Fin.sum_univ_eq_sum_range (fun i => if Q i then (1:ℝ) else 0),← sum_filter] at k
    simp only [sum_const,nsmul_eq_mul,mul_one] at k
    exact_mod_cast (show (((range n₃₃).filter Q).card : ℝ) = r by linarith)
  refine ⟨hc,?_⟩
  rw [← count,sgProd,← prod_const,prod_filter]
  refine prod_congr rfl fun i hi => ?_
  rcases h.2.2.1.2.2 (s11333_idx hn i) (s11333_idx hn (i+1)) with e|e|e
  · exact (hc.2.2.2 _ (mem_range.mp hi) e).elim
  · norm_num [e]
  · simp [e]

open Matrix
open scoped Kronecker

def s11333_basisFor {V₃₃ : Type} [Fintype V₃₃] [DecidableEq V₃₃] (A : SgM V₃₃) (f : V₃₃ → ℝ) : Prop :=
  ∃ U : Matrix V₃₃ V₃₃ ℂ, U.det ≠ 0 ∧
    A.map Complex.ofRealHom * U = U * diagonal (fun i => (f i : ℂ))

lemma s11333_read_spectrum [Fintype V₃₃] [DecidableEq V₃₃] {A : SgM V₃₃} {f : V₃₃ → ℝ}
    (h : s11333_basisFor A f) : sgSpec A = sgValues f := by
  obtain ⟨U,hu,he⟩ := h
  have eq : A.charpoly = (diagonal f).charpoly := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [← charpoly_map,← charpoly_map]
    have hd : (diagonal f).map Complex.ofRealHom = diagonal (fun i => (f i : ℂ)) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    have u := isUnit_iff_ne_zero.mpr hu
    rw [hd,← mul_one (A.map Complex.ofRealHom),← mul_nonsing_inv U u,← Matrix.mul_assoc,
      he,charpoly_mul_comm,← Matrix.mul_assoc,nonsing_inv_mul U u,one_mul]
  rw [sgSpec,eq,charpoly_diagonal,Polynomial.roots_prod _ _ (by
    simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero])]
  simp [sgValues]

lemma s11333_degree_lap [DecidableEq V₃₃] [Fintype V₃₃] {A : SgM V₃₃} {d : ℝ}
    (h : ∀ i, sgDeg A i = d) : sgL A = d • (1:SgM V₃₃) - A := by
  unfold sgL sgD
  congr 1
  ext i j
  by_cases e : i = j <;> simp [e,h]

lemma s11333_lap_basis [DecidableEq V₃₃] [Fintype V₃₃] {A : SgM V₃₃} {d : ℝ}
    {f : V₃₃ → ℝ} (h : ∀ i, sgDeg A i = d) (b : s11333_basisFor A f) :
    s11333_basisFor (sgL A) (fun i => d - f i) := by
  obtain ⟨U,hu,he⟩ := b
  refine ⟨U,hu,?_⟩
  have diag : (sgL A).map Complex.ofRealHom =
      (d:ℂ) • (1 : Matrix V₃₃ V₃₃ ℂ) - A.map Complex.ofRealHom := by
    rw [s11333_degree_lap h]
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [diag,sub_mul,smul_mul_assoc,one_mul,he]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mul_diagonal,Complex.ofReal_sub]
  ring

noncomputable def s11333_theta (r : ℕ) (j : Fin n₃₃) : ℝ :=
  (2 * sgI j - (r%2:ℕ)) * Real.pi / (n₃₃:ℝ)
noncomputable def s11333_freq (r : ℕ) (j : Fin n₃₃) : ℂ :=
  Complex.exp ((s11333_theta r j : ℂ) * Complex.I)

lemma s11333_theta_range (r : ℕ) (j : Fin n₃₃) : 0 < s11333_theta r j ∧ s11333_theta r j ≤ 2 * Real.pi := by
  have hn : (0:ℝ) < n₃₃ := by exact_mod_cast (show 0 < n₃₃ from Nat.zero_lt_of_lt j.isLt)
  have hq : ((r%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show r%2 ≤ 1 by omega)
  have hj : (j.val:ℝ) + 1 ≤ n₃₃ := by exact_mod_cast j.isLt
  unfold s11333_theta sgI
  constructor
  · apply div_pos _ hn
    exact mul_pos (by linarith [Nat.cast_nonneg (α:=ℝ) j.val]) Real.pi_pos
  · rw [div_le_iff₀ hn,show 2 * Real.pi * n₃₃ = 2 * (n₃₃:ℝ) * Real.pi by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) (r%2)]) Real.pi_pos.le

lemma s11333_freq_inj (r : ℕ) : Function.Injective (s11333_freq (n₃₃:=n₃₃) r) := by
  intro i j e
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  have eq : s11333_theta r i = s11333_theta r j + (k:ℝ) * (2 * Real.pi) := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ Complex.I_ne_zero
    push_cast
    rw [hk]; ring
  obtain ⟨ip,iu⟩ := s11333_theta_range r i
  obtain ⟨jp,ju⟩ := s11333_theta_range r j
  have hz : k = 0 := by
    rcases lt_trichotomy k 0 with hn|he|hp
    · have h : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [Real.pi_pos]
    · exact he
    · have h : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
      nlinarith [Real.pi_pos]
  simp only [hz,Int.cast_zero,zero_mul,add_zero,s11333_theta] at eq
  have hn : (n₃₃:ℝ) ≠ 0 := by exact_mod_cast (show n₃₃ ≠ 0 from (Nat.zero_lt_of_lt i.isLt).ne')
  have e' := mul_right_cancel₀ Real.pi_pos.ne' ((div_left_inj₀ hn).mp eq)
  unfold sgI at e'
  apply Fin.ext
  exact_mod_cast (show (i.val:ℝ) = j.val by linarith)

lemma s11333_theta_eq (r : ℕ) (j : Fin n₃₃) : sgRC r j = 1 ↔ sgLast j ∧ Even r := by
  change Real.cos (s11333_theta r j) = 1 ↔ _
  obtain ⟨hp,hu⟩ := s11333_theta_range r j
  have hn : (0:ℝ) < n₃₃ := by exact_mod_cast (show 0 < n₃₃ from Nat.zero_lt_of_lt j.isLt)
  have iff : Real.cos (s11333_theta r j) = 1 ↔ s11333_theta r j = 2 * Real.pi := by
    constructor
    · intro e
      obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp e
      have h : k = 1 := by
        rcases lt_trichotomy k 1 with h|h|h
        · have k0 : (k:ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
          nlinarith [Real.pi_pos]
        · exact h
        · have k2 : (2:ℝ) ≤ k := by exact_mod_cast (show (2:ℤ) ≤ k by omega)
          nlinarith [Real.pi_pos]
      simpa [h] using hk.symm
    · intro e; rw [e,Real.cos_two_pi]
  rw [iff,s11333_theta,div_eq_iff hn.ne',show 2*Real.pi*n₃₃ = (2*(n₃₃:ℝ))*Real.pi by ring,
    mul_left_inj' Real.pi_pos.ne',sgLast,Nat.even_iff,sgI]
  rw [sub_eq_iff_eq_add]
  norm_cast
  omega


lemma s11333_freq_nz (r : ℕ) (j : Fin n₃₃) : s11333_freq r j ≠ 0 := Complex.exp_ne_zero _

lemma s11333_freq_sum (r : ℕ) (j : Fin n₃₃) :
    s11333_freq r j + (s11333_freq r j)⁻¹ = ((2 * sgRC r j : ℝ) : ℂ) := by
  change _ = ((2 * Real.cos (s11333_theta r j) : ℝ) : ℂ)
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cos,Complex.two_cos,
    neg_mul,Complex.exp_neg]
  rfl

lemma s11333_freq_pow (r : ℕ) (j : Fin n₃₃) : s11333_freq r j ^ n₃₃ = (-1 : ℂ) ^ r := by
  have hn : (n₃₃:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
  have law : (n₃₃:ℂ) * ((s11333_theta r j:ℂ) * Complex.I) =
      ((j.val+1:ℕ):ℂ) * (2 * Real.pi * Complex.I) +
        ((r%2:ℕ):ℂ) * (-(Real.pi * Complex.I)) := by
    unfold s11333_theta sgI
    push_cast
    field_simp
    ring
  rw [s11333_freq,← Complex.exp_nat_mul,law,Complex.exp_add,
    Complex.exp_nat_mul,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,Complex.exp_neg,
    Complex.exp_pi_mul_I,one_pow,one_mul,inv_neg,inv_one]
  conv => rhs; rw [← Nat.mod_add_div r 2,pow_add,pow_mul]
  simp

lemma s11333_sgn_square {A : SgM V₃₃} (ha : sgGraph A) {i j : V₃₃} (e : A i j ≠ 0) :
    (A i j:ℂ) * A i j = 1 := by
  rcases ha.2.2 i j with t|t|t
  · contradiction
  · simp [t]
  · simp [t]

noncomputable def s11333_ph (A : SgM (Fin n₃₃)) (hn : 0 < n₃₃) (i : Fin n₃₃) : ℂ :=
  (sgProd A i.val (s11333_idx hn) : ℂ)

lemma s11333_ph_ne {A : SgM (Fin n₃₃)} (h : sgRing A r) (hn : 0 < n₃₃) (i : Fin n₃₃) :
    s11333_ph A hn i ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  apply prod_ne_zero_iff.mpr
  intro k hk
  exact (s11333_ring_data h hn).1.2.2.2 _ (lt_trans (mem_range.mp hk) i.isLt)

noncomputable def s11333_waves (A : SgM (Fin n₃₃)) (hn : 0 < n₃₃) (r : ℕ) : Matrix (Fin n₃₃) (Fin n₃₃) ℂ :=
  (diagonal (s11333_ph A hn)) * (vandermonde (s11333_freq (n₃₃:=n₃₃) r))ᵀ

lemma s11333_waves_entry (A : SgM (Fin n₃₃)) (hn : 0 < n₃₃) (r : ℕ) (i j : Fin n₃₃) :
    s11333_waves A hn r i j = s11333_ph A hn i * s11333_freq r j ^ i.val := by
  rw [s11333_waves,diagonal_mul,transpose_apply,vandermonde_apply]

lemma s11333_waves_det {A : SgM (Fin n₃₃)} (h : sgRing A r) (hn : 0 < n₃₃) :
    (s11333_waves A hn r).det ≠ 0 := by
  rw [s11333_waves,det_mul,det_transpose,det_diagonal]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => s11333_ph_ne h hn i)
    (det_vandermonde_ne_zero_iff.mpr (s11333_freq_inj r))


lemma s11333_left_vertex (hn : 0 < n₃₃) (i : Fin n₃₃) : ∃ p : Fin n₃₃, i = s11333_idx hn (p.val + 1) := by
  by_cases e : i.val = 0
  · refine ⟨⟨n₃₃-1,by omega⟩, (s11333_consecutive hn _ _).mpr (Or.inr ⟨?_, e⟩)⟩
    simp only; omega
  · refine ⟨⟨i.val-1,by omega⟩,(s11333_consecutive hn _ _).mpr (Or.inl ?_)⟩
    simp only; omega

lemma s11333_wave_forward {A : SgM (Fin n₃₃)} (h : sgRing A r) (hn : 0 < n₃₃) (i j : Fin n₃₃) :
    (A i (s11333_idx hn (i.val+1)):ℂ) * s11333_waves A hn r (s11333_idx hn (i.val+1)) j =
      s11333_waves A hn r i j * s11333_freq r j := by
  let k := s11333_idx hn (i.val+1)
  have e : A i k ≠ 0 := (s11333_ring_edges h hn i k).mpr (.inl rfl)
  have sq := s11333_sgn_square h.2.2.1 e
  have c : s11333_waves A hn r k j =
      (sgProd A (i.val+1) (s11333_idx hn) : ℂ) * s11333_freq r j ^ (i.val+1) := by
    rw [s11333_waves_entry]
    by_cases last : i.val+1 = n₃₃
    · have ek : k.val = 0 := by simp [k,s11333_idx,last]
      rw [s11333_ph,ek,last,(s11333_ring_data h hn).2,s11333_freq_pow]
      simp only [sgProd,range_zero,prod_empty,Complex.ofReal_one,pow_zero,
        Complex.ofReal_pow,Complex.ofReal_neg,mul_one,← mul_pow]
      simp
    · have ek : k.val = i.val+1 := Nat.mod_eq_of_lt (by omega)
      rw [s11333_ph,ek]
  change (A i k : ℂ) * s11333_waves A hn r k j = _
  rw [c,s11333_waves_entry,s11333_ph,sgProd,sgProd,prod_range_succ,s11333_idx_val,Complex.ofReal_mul,pow_succ]
  change (A i k:ℂ) * ((_ * (A i k:ℂ)) * _) = _
  linear_combination
    (↑(∏ x ∈ range i.val, A (s11333_idx hn x) (s11333_idx hn (x+1))) * s11333_freq r j ^ i.val * s11333_freq r j) * sq

lemma s11333_wave_row {A : SgM (Fin n₃₃)} (h : sgRing A r) (hn : 0 < n₃₃) (i j : Fin n₃₃) :
    (A.map Complex.ofRealHom * s11333_waves A hn r) i j =
      s11333_waves A hn r i j * ((2 * sgRC r j : ℝ):ℂ) := by
  obtain ⟨p,hp⟩ := s11333_left_vertex hn i
  let k := s11333_idx hn (i.val+1)
  have hk : k = s11333_idx hn (i.val+1) := rfl
  have pk : p ≠ k := by
    have b := h.1
    rw [s11333_consecutive] at hp hk
    intro he; subst p; omega
  have v : (A i p:ℂ) * s11333_waves A hn r p j = s11333_waves A hn r i j * (s11333_freq r j)⁻¹ := by
    have g := s11333_wave_forward h hn p j
    rw [← hp,h.2.2.1.2.1 p i] at g
    have q : A i p ≠ 0 := (s11333_ring_edges h hn i p).mpr (.inr hp)
    apply mul_right_cancel₀ (s11333_freq_nz r j)
    rw [mul_assoc,← g,← mul_assoc,s11333_sgn_square h.2.2.1 q,one_mul,
      mul_assoc,inv_mul_cancel₀ (s11333_freq_nz r j),mul_one]
  let F : Fin n₃₃ → ℂ := fun l => (A i l:ℂ) * s11333_waves A hn r l j
  have sub : (∑ l, F l) = ∑ l ∈ ({p,k} : Finset (Fin n₃₃)), F l := by
    apply (sum_subset (subset_univ _) ?_).symm
    intro l _ hl
    have z : A i l = 0 := by
      by_contra e
      rcases (s11333_ring_edges h hn i l).mp e with a|a
      · exact hl (by simp [a,hk])
      · have eq : l = p := by
          rw [s11333_consecutive] at hp a
          omega
        exact hl (by simp [eq])
    simp [F,z]
  rw [Matrix.mul_apply]
  change ∑ l, F l = _
  rw [sub,sum_pair pk]
  unfold F
  rw [v,hk,s11333_wave_forward h hn,← s11333_freq_sum,mul_add,add_comm]

lemma s11333_cycle_basis {A : SgM (Fin n₃₃)} (h : sgRing A r) : s11333_basisFor A (fun i => 2 * sgRC r i) := by
  have hn : 0 < n₃₃ := lt_of_lt_of_le (by decide : 0 < 3) h.1
  refine ⟨s11333_waves A hn r,s11333_waves_det h hn,?_⟩
  ext i j
  rw [s11333_wave_row h hn,mul_diagonal]


lemma s11333_cycle_le (r : ℕ) (j : Fin n₃₃) : sgRC r j ≤ 1 := Real.cos_le_one _

-- 隐含条件：简单环至少有三个顶点。仅当负边数为偶数且指标为末项时，对应的拉普拉斯特征值为零。
theorem prove_claim_24 : Audit.A3313.claim_24 := by
  -- L73 and L585-587 concern simple graphs, so each cycle has at least three vertices.
  -- L113 defines [r] by parity. The frequencies use the paper's indices 1 through n.
  intro n₃₃ r A h
  have b := s11333_cycle_basis h
  have d := sgRdeg h
  refine ⟨s11333_read_spectrum b,s11333_degree_lap d,?_,?_⟩
  · rw [s11333_read_spectrum (s11333_lap_basis d b)]
    congr 1
    funext i; ring
  · intro i
    rw [← s11333_theta_eq]
    constructor
    · intro e; rw [e]; norm_num
    · intro e
      exact mul_pos (by norm_num) (sub_pos.mpr (lt_of_le_of_ne (s11333_cycle_le _ _) e))


lemma s11333_cart_map [DecidableEq V₃₃] [DecidableEq W] {A : SgM V₃₃} (B : SgM W)
    (h : sgGraph A) :
    (sgCartesian A B).map Complex.ofRealHom =
    (A.map Complex.ofRealHom) ⊗ₖ (1 : Matrix W W ℂ) +
    (1 : Matrix V₃₃ V₃₃ ℂ) ⊗ₖ (B.map Complex.ofRealHom) := by
  ext ⟨i,j⟩ ⟨u,v⟩
  by_cases a : i=u <;> by_cases b : j=v <;>
    simp [sgCartesian,kroneckerMap_apply,h.1,a,b]

lemma s11333_cart_diag [DecidableEq V₃₃] [DecidableEq W] (f : V₃₃ → ℝ) (g : W → ℝ) :
    diagonal (fun p : V₃₃ × W => ((f p.1 + g p.2:ℝ):ℂ)) =
    diagonal (fun i => (f i:ℂ)) ⊗ₖ (1 : Matrix W W ℂ) +
    (1 : Matrix V₃₃ V₃₃ ℂ) ⊗ₖ diagonal (fun j => (g j:ℂ)) := by
  ext ⟨i,j⟩ ⟨u,v⟩
  by_cases a : i=u <;> by_cases b : j=v <;>
    simp [kroneckerMap_apply,a,b]

lemma s11333_cart_basis [Fintype V₃₃] [Fintype W] [DecidableEq V₃₃] [DecidableEq W]
    {A : SgM V₃₃} {B : SgM W} {f : V₃₃ → ℝ} {g : W → ℝ} (ha : sgGraph A)
    (a : s11333_basisFor A f) (b : s11333_basisFor B g) :
    s11333_basisFor (sgCartesian A B) (fun p => f p.1 + g p.2) := by
  obtain ⟨U,hu,eu⟩ := a
  obtain ⟨V',hv,ev⟩ := b
  refine ⟨U ⊗ₖ V',?_,?_⟩
  · rw [det_kronecker]; exact mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)
  · rw [s11333_cart_map B ha,s11333_cart_diag f g,add_mul,mul_add,← mul_kronecker_mul,
      ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,
      eu,ev,one_mul,one_mul,mul_one,mul_one]


lemma s11333_sum_values [Fintype V₃₃] (f : V₃₃ → ℝ) (g : ℝ → ℝ) :
    ((sgValues f).map g).sum = ∑ i, g (f i) := by
  rw [sgValues,Multiset.map_map]
  rfl

lemma s11333_torus_zero (r s : ℕ) (p : Fin m × Fin n₃₃) :
    (sgEndPair p ∧ Even r ∧ Even s → 4 - 2 * (sgRC r p.1 + sgRC s p.2) = 0) ∧
    (¬(sgEndPair p ∧ Even r ∧ Even s) → 0 < 4 - 2 * (sgRC r p.1 + sgRC s p.2)) := by
  constructor
  · rintro ⟨⟨i,j⟩,a,b⟩
    rw [(s11333_theta_eq r _).mpr ⟨i,a⟩,(s11333_theta_eq s _).mpr ⟨j,b⟩]
    norm_num
  · intro h
    have u := s11333_cycle_le r p.1
    have v := s11333_cycle_le s p.2
    by_contra! he
    have a := (s11333_theta_eq r p.1).mp (by linarith)
    have b := (s11333_theta_eq s p.2).mp (by linarith)
    exact h ⟨⟨a.1,b.1⟩,a.2,b.2⟩

-- 隐含条件：两个因子均为简单环，乘积谱保留重数。零值要求两指标均为末项，且两个环的负边数均为偶数。
theorem prove_claim_29 : Audit.A3313.claim_29 := by
  -- L720-736 use two simple cycles. The tensor product retains all multiplicities.
  intro m n₃₃ r s A B a b
  let G := sgCartesian A B
  let x := fun p : Fin m × Fin n₃₃ => sgRC r p.1 + sgRC s p.2
  let y := fun p => 4 - 2 * x p
  have d (p : Fin m × Fin n₃₃) : sgDeg G p = 4 := by
    rw [sgCartDeg B a.2.2.1,sgRdeg a,sgRdeg b]
    norm_num
  have e : s11333_basisFor G (fun p => 2 * x p) := by
    simpa only [G,x,mul_add] using s11333_cart_basis a.2.2.1 (s11333_cycle_basis a) (s11333_cycle_basis b)
  have u := s11333_read_spectrum e
  have v : sgSpec (sgL G) = sgValues y := s11333_read_spectrum (s11333_lap_basis d e)
  have avg : sgAvg G = 4 := by
    have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 3) a.1
    have hn : 0 < n₃₃ := lt_of_lt_of_le (by decide : 0 < 3) b.1
    simp only [sgAvg,d,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin]
    rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨u,v,s11333_torus_zero r s,?_,?_⟩
  · change sgEnergy G = sgLE G
    rw [sgEnergy,sgLE,u,v,avg,s11333_sum_values,s11333_sum_values]
    apply sum_congr rfl
    intro p _
    dsimp only [y]
    rw [show 4-2*x p-4 = -(2*x p) by ring, abs_neg]
  · change sgLE G = 2 * ∑ i : Fin m, ∑ j : Fin n₃₃, |x (i,j)|
    rw [sgLE,v,avg,s11333_sum_values,Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [y]
    rw [show 4-2*x (i,j)-4 = -(2*x (i,j)) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

-- S11334
open Audit.A3313 Matrix Finset

/- A pair of distinct edges has at most one common endpoint. Thus the
   absolute value in the signed line graph can be taken term by term.
   The diagonal removes two incidences from each column total. -/
lemma s11334_lineDegree {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {A : SgM V} {H : Matrix V E ℝ} {k : ℝ} (h : sgInc A H) (d : sgRegular A k) :
    sgRegular (sgLine H) (2*k-2) := by
  classical
  have row (i : V) : ∑ f, |H i f| = k := by
    have eq := congrArg (fun M : SgM V => M i i) (prove_claim_43 V E A H h)
    simp only [Matrix.mul_apply, transpose_apply, sgL, sgD, Matrix.sub_apply,
      diagonal_apply_eq, h.1.1, sub_zero, d i] at eq
    simp_rw [fun e => (sgAbs (h.2.1 i e)).1] at eq
    exact eq
  have unit (i : V) (e : E) (nz : H i e ≠ 0) : |H i e| = 1 := by
    rcases h.2.1 i e with a|a|a
    · exact (nz a).elim
    · simp [a]
    · simp [a]
  intro e
  have pair (f : E) : |sgLine H e f| =
      (∑ i, |H i e| * |H i f|) - (if e=f then 2 else 0) := by
    by_cases ef : e = f
    · subst f
      simp only [sgLine, of_apply, ite_true, abs_zero]
      simp_rw [fun i => (sgAbs (h.2.1 i e)).2, h.2.2.1, sub_self]
    simp only [sgLine, of_apply, ite_eq_right ef, abs_neg, sub_zero]
    by_cases hv : ∃ i, H i e * H i f ≠ 0
    · obtain ⟨i, hi⟩ := hv
      have rest (j : V) (ji : j ≠ i) : H j e * H j f = 0 := by
        by_contra hj
        obtain ⟨ie,ife⟩ := mul_ne_zero_iff.mp hi
        obtain ⟨je,jf⟩ := mul_ne_zero_iff.mp hj
        have bound : (∑ t ∈ ({e,f} : Finset E), |H i t| * |H j t|) ≤
            ∑ t, |H i t| * |H j t| :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => by positivity)
        rw [(h.2.2.2 i j ji.symm).1, sum_pair ef, unit i e ie, unit j e je,
          unit i f ife, unit j f jf] at bound
        rcases h.1.2.2 i j with a|a|a <;> norm_num [a] at bound
      rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => rest j hj), abs_mul]
      symm
      exact sum_eq_single_of_mem i (mem_univ _) fun j _ hj => by rw [← abs_mul, rest j hj, abs_zero]
    · push Not at hv
      simp_rw [← abs_mul, hv, abs_zero, sum_const_zero, abs_zero]
  unfold sgDeg
  simp_rw [pair]
  rw [sum_sub_distrib, sum_comm]
  simp_rw [← Finset.mul_sum, row, ← Finset.sum_mul, h.2.2.1]
  simp



open Audit.A3313 Finset SimpleGraph
open scoped Classical Matrix

-- The support graph forgets the signs and retains exactly the nonzero entries.
def s11334_forestGraph {V : Type} {A : SgM V} (h : sgGraph A) : SimpleGraph V where
  Adj i j := A i j ≠ 0
  symm := ⟨fun i j hij => by rw [h.2.1]; exact hij⟩
  loopless := ⟨fun i hii => hii (h.1 i)⟩

lemma s11334_forestAcyclic {V : Type} {A : SgM V} {G : SimpleGraph V}
    (h : ∀ i j, G.Adj i j ↔ A i j ≠ 0) : sgAcyclic A ↔ G.IsAcyclic := by
  constructor
  · intro ha x p hp
    apply ha p.length p.getVert
    refine ⟨hp.three_le_length, by rw [p.getVert_length, p.getVert_zero], ?_,
      fun i hi => (h _ _).mp (p.adj_getVert_succ hi)⟩
    exact hp.getVert_injOn'.mono (fun i hi => Nat.le_sub_one_of_lt hi)
  · intro ha n v hc
    obtain ⟨hn, hend, hinj, hedges⟩ := hc
    have key {i j : Fin n} (he : (j - i).val = 1) : G.Adj (v i) (v j) := by
      apply (h _ _).mpr
      have e := hedges i i.isLt
      by_cases hij : j < i
      · rw [Fin.coe_sub_iff_lt.mpr hij] at he
        rw [show i.val + 1 = n by omega, hend] at e
        rw [show j.val = 0 by omega]
        exact e
      · rw [Fin.sub_val_of_le (le_of_not_gt hij)] at he
        rw [show j.val = i.val + 1 by omega]
        exact e
    apply (SimpleGraph.isAcyclic_iff_free_cycleGraph.mp ha) n hn
    refine ⟨⟨fun i => v i, fun hij => ?_⟩, fun i j hij => ?_⟩
    · exact (SimpleGraph.cycleGraph_adj'.mp hij).elim (fun e => (key e).symm) key
    · exact Fin.ext (hinj i.isLt j.isLt hij)

lemma s11334_forestSupp {V : Type} {A : SgM V} {G : SimpleGraph V}
    (hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0)) (v : V) :
    (G.connectedComponentMk v).supp =
      {j | Relation.ReflTransGen (fun i j => A i j ≠ 0) v j} := by
  ext j
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm, hr]
  rfl

lemma s11334_forestComponent {V : Type} {A : SgM V} {G : SimpleGraph V}
    (hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0))
    (c : G.ConnectedComponent) : sgComp A c.supp := by
  induction c using ConnectedComponent.ind with
  | _ i => exact ⟨i, s11334_forestSupp hr i⟩

lemma s11334_forestComponentCount {V : Type} {A : SgM V} {G : SimpleGraph V}
    (hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0)) :
    Nat.card G.ConnectedComponent = sgC A := by
  let f : G.ConnectedComponent → {s : Set V // sgComp A s} :=
    fun c => ⟨c.supp, s11334_forestComponent hr c⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · exact fun _ _ e => ConnectedComponent.supp_injective (congrArg Subtype.val e)
  · rintro ⟨s, i, he⟩
    exact ⟨G.connectedComponentMk i, Subtype.ext ((s11334_forestSupp hr i).trans he.symm)⟩

lemma s11334_forestDegree {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A) (x : V) :
    sgDeg A x = ((s11334_forestGraph h).degree x : ℝ) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, ← sum_boole]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rcases h.2.2 x y with e | e | e <;> norm_num [s11334_forestGraph, e]

lemma s11334_forestSizeEdges {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A) :
    sgSize A = ((s11334_forestGraph h).edgeSet.ncard : ℝ) := by
  unfold sgSize
  simp_rw [s11334_forestDegree h]
  rw [← Nat.cast_sum, sum_degrees_eq_twice_card_edges, edgeFinset_card,
    ← Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_ofNat]
  change 2 * ((s11334_forestGraph h).edgeSet.ncard : ℝ) / 2 = _
  ring

lemma s11334_forestIncSize {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (h : sgInc A H) : sgSize A = Fintype.card E := by
  have he := Matrix.trace_mul_comm H Hᵀ
  rw [prove_claim_43 V E A H h, sgL, sgD, Matrix.trace_sub, Matrix.trace_diagonal] at he
  have hd : A.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, h.1.1]
  have he' : (Hᵀ * H).trace = ∑ _ : E, (2 : ℝ) := by
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [fun i => (sgAbs (h.2.1 i e)).1, h.2.2.1]
  rw [hd, sub_zero, he', Finset.sum_const, nsmul_eq_mul, card_univ] at he
  rw [sgSize, he]
  ring

-- Equality holds precisely when a spanning forest already uses every edge.
lemma s11334_forestEquality {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A) :
    (s11334_forestGraph h).edgeSet.ncard + sgC A = Fintype.card V ↔ sgAcyclic A := by
  let G := s11334_forestGraph h
  have hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0) :=
    SimpleGraph.reachable_eq_reflTransGen
  rw [s11334_forestAcyclic (G := G) (A := A) (fun _ _ => Iff.rfl), ← Nat.card_eq_fintype_card]
  constructor
  · intro he
    obtain ⟨F, hle, hf, hre⟩ := SimpleGraph.exists_isAcyclic_reachable_eq_le (G := G)
    have hcard := hf.ncard_edgeSet_add_card_connectedComponent
    rw [s11334_forestComponentCount (hre.trans hr)] at hcard
    have eq : F = G := by
      apply SimpleGraph.edgeSet_injective
      exact Set.eq_of_subset_of_ncard_le (edgeSet_mono hle)
        (Nat.le_of_eq (Nat.add_right_cancel (he.trans hcard.symm)))
    exact eq ▸ hf
  · intro ha
    rw [← s11334_forestComponentCount hr]
    exact ha.ncard_edgeSet_add_card_connectedComponent

-- [REPAIR] The forest criterion in the proof of Corollary 4.14 is a
-- graph identity. It holds in both directions without the surrounding
-- regularity or positive-degree assumptions, including isolated vertices
-- and the empty graph. We write m + c(G) = n to avoid truncated subtraction.

variable {V E : Type} [Fintype V] [Fintype E]
  {A : SgM V} {H : Matrix V E ℝ} {a b n : ℕ} {k : ℝ}

lemma s11334_cardComponents (A : SgM V) : sgC A ≤ Fintype.card V := by
  classical
  let f : {s : Set V // sgComp A s} → V := fun s => s.property.choose
  rw [sgC,← Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_injective f
  intro s t h
  apply Subtype.ext
  have e : s.val = {j | Relation.ReflTransGen (fun v w => A v w ≠ 0) (f s) j} := s.property.choose_spec
  rw [e,h]; exact t.property.choose_spec.symm

lemma s11334_cardBalanced (A : SgM V) : sgB A ≤ Fintype.card V := by
  refine le_trans ?_ (s11334_cardComponents A)
  unfold sgC sgB
  apply Nat.card_le_card_of_injective (fun s => ⟨s.val,s.property.1⟩)
  intro s t e
  have q := congrArg (fun u : {s : Set V // sgComp A s} => u.val) e
  exact Subtype.ext q

lemma s11334_zeroBalanced (d : sgRegular A 0) : Fintype.card V ≤ sgB A := by
  have z (i j : V) : A i j = 0 := by
    apply abs_eq_zero.mp
    exact (single_le_sum (f:=fun x => |A i x|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans (d i).le |>.antisymm (abs_nonneg _)
  let f := fun i : V => ({i} : Set V)
  have g (i : V) : sgComp A (f i) := by
    refine ⟨i,?_⟩
    ext x
    change x = i ↔ Relation.ReflTransGen (fun v w => A v w ≠ 0) i x
    constructor
    · rintro rfl; exact .refl
    · intro h
      cases h with
      | refl => rfl
      | tail _ e => exact (e (z _ _)).elim
  have u (i : V) : sgBalanced (A.submatrix (Subtype.val : f i → V) Subtype.val) := by
    intro j v c
    exact (c.2.2.2 0 (by have := c.1; omega) (z _ _)).elim
  rw [← Nat.card_eq_fintype_card,sgB]
  apply Nat.card_le_card_of_injective (fun i => ⟨f i,g i,u i⟩)
  intro i j e
  exact Set.singleton_injective (congrArg Subtype.val e)

lemma s11334_firstCount (hb : b ≤ n) : (sgFirst (n:=n) b).card = n - b := by
  by_cases e : b = 0
  · simp [sgFirst,e]
  let i : Fin n := ⟨n-b,by omega⟩
  have h : sgFirst b = Iio i := by
    ext j
    simp [sgFirst, Fin.lt_def,i]
  rw [h,Fin.card_Iio]


lemma s11334_tail_split (hb : b ≤ n) (u : Fin n → ℝ)
    (hu : ∀ i : Fin n, n-b ≤ i.val → u i = 0) :
    sgValues u = (sgFirst b).val.map u + Multiset.replicate b 0 := by
  let p := fun i : Fin n => i.val < n-b
  let s := (univ : Finset (Fin n)).val
  let t := s.filter (fun i => ¬ p i)
  have hc : t.card = b := by
    have he := congrArg Multiset.card (Multiset.filter_add_not p s)
    rw [Multiset.card_add] at he
    change (sgFirst (n:=n) b).card + t.card = (univ : Finset (Fin n)).card at he
    rw [s11334_firstCount hb,card_fin] at he
    omega
  have hm : t.map u = Multiset.replicate b 0 := by
    rw [← hc,← Multiset.map_const]
    apply Multiset.map_congr rfl
    intro i hi
    exact hu i (le_of_not_gt (Multiset.mem_filter.mp hi).2)
  change s.map u = _
  rw [← Multiset.filter_add_not p s,Multiset.map_add]
  exact congrArg ((sgFirst b).val.map u + ·) hm

variable [DecidableEq E]

lemma s11334_lineLapSpec [DecidableEq V] (g : sgGraph A) (d : sgRegular A k) :
    sgSpec (sgL A) = (sgSpec A).map (fun u => k-u) := by
  have he : sgL A = k • (1:SgM V) - A := by
    unfold sgL sgD
    congr 1
    ext i j
    by_cases e : i=j <;> simp [e,d j]
  rw [he]; exact sgRef A (sgHerm g) k

lemma s11334_regData [DecidableEq V] (g : sgGraph A) (d : sgRegular A k) (hb : b ≤ Fintype.card V)
    (pos : Fintype.card V > b → 0 < k)
    {f : Fin (Fintype.card V) → ℝ} (v : sgRData A k a b f) :
    sgLData A b ((sgFirst b).val.map (fun i => k - f i)) := by
  constructor
  · rw [s11334_lineLapSpec g d,v.1,sgValues,Multiset.map_map]
    apply s11334_tail_split hb (fun i => k - f i)
    intro i hi
    rw [(v.2 i).2.2 hi,sub_self]
  · intro x hx
    obtain ⟨i,h,e⟩ := Multiset.mem_map.mp hx
    rw [← e]
    have hi : i.val < Fintype.card V - b := by simpa [sgFirst] using h
    by_cases c : i.val < a
    · rw [(v.2 i).1 c]
      linarith [pos (by omega)]
    · exact sub_pos.mpr ((v.2 i).2.1 (le_of_not_gt c) hi).2

lemma s11334_lineSymmetric (h : sgInc A H) : (sgLine H).IsHermitian := by
  rw [sgLineId A H h]
  exact (show ((2:ℝ) • (1:SgM E)).IsHermitian by simp [Matrix.IsHermitian]).sub (sgHt H)

lemma s11334_lineLap (h : sgInc A H) (d : sgRegular A k) :
    sgSpec (sgL (sgLine H)) = (sgSpec (sgLine H)).map (fun t => 2*k-2-t) := by
  have r := s11334_lineDegree h d
  have e : sgL (sgLine H) = (2*k-2) • (1:SgM E) - sgLine H := by
    unfold sgL sgD
    congr 1
    ext i j
    by_cases a : i=j <;> simp [a,r j]
  rw [e]
  exact sgRef _ (s11334_lineSymmetric h) _

lemma s11334_regularEnergy (h : sgInc A H) (d : sgRegular A k) :
    sgEnergy (sgLine H) = sgLE (sgLine H) := by
  rw [sgEnergy,sgLE,s11334_lineLap h d,Multiset.map_map]
  by_cases he : Nonempty E
  · have avg : sgAvg (sgLine H) = 2*k-2 := by
      unfold sgAvg
      simp_rw [show ∀ i, sgDeg (sgLine H) i = 2*k-2 from s11334_lineDegree h d]
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
    rw [avg]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro x _
    simp only [Function.comp_apply]
    rw [show 2*k-2-x-(2*k-2) = -x by ring,abs_neg]
  · have e : sgSpec (sgLine H) = 0 := by
      rw [← Multiset.card_eq_zero,sgCard (s11334_lineSymmetric h)]
      exact Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp he)
    rw [e]; simp


lemma s11334_regularResult [DecidableEq V] (h : sgInc A H) (d : sgRegular A k)
    (hb : b ≤ Fintype.card V) (pos : Fintype.card V > b → 0 < k)
    {f : Fin (Fintype.card V) → ℝ} (v : sgRData A k a b f) : sgRegRes H k a b f := by
  obtain ⟨le,sp,_,en⟩ := sgLineSpectrum h (s11334_regData h.1 d hb pos v)
  let δ := Fintype.card E + b - Fintype.card V
  let y := fun i => f i - k + 2
  have l : sgSpec (sgLine H) = (sgFirst b).val.map y + Multiset.replicate δ 2 := by
    rw [sp,Multiset.map_map]
    apply congrArg (· + Multiset.replicate δ (2:ℝ))
    apply Multiset.map_congr rfl
    intro i _
    simp only [Function.comp_apply,y]
    ring
  refine ⟨le,l,?_,?_,?_,s11334_regularEnergy h d,?_⟩
  · rw [s11334_lineLap h d,l,Multiset.map_add,Multiset.map_map,Multiset.map_replicate,
        show 2*k-2-2 = 2*k-4 by ring]
    apply congrArg (· + Multiset.replicate δ (2*k-4))
    apply Multiset.map_congr rfl
    intro i _
    simp only [Function.comp_apply,y]
    ring
  · intro i hi
    dsimp only
    rw [(v.2 i).1 hi]
    constructor <;> ring
  · intro i hi
    simp only [sgMiddle,sgFirst,mem_filter,mem_univ,true_and] at hi
    obtain ⟨lo,up⟩ := (v.2 i).2.1 hi.2 hi.1
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · rw [← s11334_regularEnergy h d,en,Multiset.map_map]
    apply congrArg (· + 2*(δ:ℝ))
    change _ = ((sgFirst b).val.map (fun i => |f i - (k-2)|)).sum
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i _
    simp only [Function.comp_apply]
    rw [show k-f i-2 = -(f i-(k-2)) by ring,abs_neg]

-- 退化情形：零正则图没有边，每个顶点自成平衡分量。此时线图谱为空，两种能量都为零。
theorem prove_claim_19 : Audit.A3313.claim_19 := by
  -- [REPAIR] At L496 the extremal blocks are indexed with multiplicity, and can be empty.
  -- The zero-regular graph has no edges and every vertex is a balanced component.
  -- Its line graph has empty spectrum and both energies zero. No positivity of k is assumed.
  intro V E _ _ _ _ A H k h d f v
  refine s11334_regularResult h d (s11334_cardBalanced A) ?_ v
  intro hcard
  by_cases e : k=0
  · subst k
    have le := s11334_zeroBalanced (A:=A) (by simpa using d)
    exact (not_lt_of_ge le hcard).elim
  · positivity


-- 隐含条件与退化情形：正则度严格为正。重数为零的端点不贡献特征值，非森林时由边数计数得到特征值二。
theorem prove_claim_35 : Audit.A3313.claim_35 := by
  -- [REPAIR] L849 and L851 give extrema with their multiplicities. An extremal
  -- block of multiplicity zero contributes no eigenvalue. In particular a
  -- non-bipartite connected graph need not attain the lower endpoint.
  -- The forest exception is proved by counting edges in a spanning forest.
  intro V E _ _ _ _ A H k hk _ h d f v
  have res := s11334_regularResult h d (s11334_cardComponents A) (fun _ => by positivity) v
  refine ⟨res,?_⟩
  intro nc
  have he : (s11334_forestGraph h.1).edgeSet.ncard = Fintype.card E := by
    exact_mod_cast (s11334_forestSizeEdges h.1).symm.trans (s11334_forestIncSize h)
  have ne : Fintype.card E + sgC A ≠ Fintype.card V := by
    rw [← he]
    exact mt (s11334_forestEquality h.1).mp nc
  have le : Fintype.card V ≤ Fintype.card E + sgC A := res.1
  have pos : 0 < Fintype.card E + sgC A - Fintype.card V := by omega
  rw [res.2.1]
  exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨pos.ne',rfl⟩))

-- S11335
open Audit.A3313 Finset Matrix
open scoped Matrix Classical

lemma s11335_cartToRD {V : Type} {A : SgM V} (g : sgGraph A) : rdGraph A :=
  ⟨g.1, g.2.1, fun x y e => (g.2.2 x y).resolve_left e⟩

lemma s11335_cartCount {V : Type} [Fintype V] (f : V → ℝ) (a : ℝ) :
    (sgValues f).count a = Fintype.card {i // f i = a} := by
  rw [sgValues, Multiset.count_map, Fintype.card_subtype]
  simp only [eq_comm (a := a)]
  rfl

-- Reindex eigenspaces by their full finite fibers. Repeated eigenvalues
-- are allowed and the input enumerations can be in any order.
lemma s11335_cartReindex {V : Type} [Fintype V] {f g : V → ℝ} (hf : sgValues f = sgValues g) :
    ∃ e : V ≃ V, f = g ∘ e := by
  have hc (c : ℝ) : Fintype.card {i // f i = c} = Fintype.card {i // g i = c} := by
    rw [← s11335_cartCount, ← s11335_cartCount, hf]
  let p := fun c => Fintype.equivOfCardEq (hc c)
  exact ⟨Equiv.ofFiberEquiv p, funext (fun i => (Equiv.ofFiberEquiv_map p i).symm)⟩

lemma s11335_cartPSDList {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    {f : V → ℝ} (h : A.PosSemidef) (hf : sgSpec A = sgValues f) :
    rdSpec A f ∧ ∀ i, 0 ≤ f i := by
  let g : V → ℝ := RCLike.ofReal ∘ h.isHermitian.eigenvalues
  have hg : sgValues f = sgValues g := hf.symm.trans h.isHermitian.roots_charpoly_eq_eigenvalues
  obtain ⟨e, he⟩ := s11335_cartReindex hg
  constructor
  · let U := h.isHermitian.eigenvectorUnitary
    have hd : A = (U : SgM V) * diagonal g * star (U : SgM V) := by
      simpa only [Unitary.conjStarAlgAut_apply] using h.isHermitian.spectral_theorem
    have hs : rdSimilar (diagonal g) A :=
      ⟨U, star (U : SgM V), U.property.2, U.property.1, hd.symm⟩
    let r := Equiv.refl V
    let M := (1 : SgM V)
    refine hs.sym.trans ⟨M.submatrix e r, M.submatrix r e, ?_, ?_, ?_⟩
    · rw [submatrix_mul_equiv, show M * M = 1 by simp [M], submatrix_one_equiv]
    · rw [submatrix_mul_equiv, show M * M = 1 by simp [M], submatrix_one_equiv]
    · change M.submatrix e r * (diagonal g).submatrix r r * M.submatrix r e = diagonal f
      rw [submatrix_mul_equiv, submatrix_mul_equiv, show M = 1 from rfl, one_mul, mul_one,
        submatrix_diagonal_equiv, he]
  · intro i
    rw [he]
    simpa [g] using h.eigenvalues_nonneg (e i)

lemma s11335_cartSpecList {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    {f : V → ℝ} (h : rdSpec A f) : sgSpec A = sgValues f := by
  obtain ⟨U, W, _, hw, he⟩ := h
  have hpoly : A.charpoly = (diagonal f).charpoly := by
    rw [← he, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hw, one_mul]
  rw [sgSpec, hpoly, Matrix.charpoly_diagonal]
  have hr := Polynomial.roots_multiset_prod_X_sub_C (sgValues f)
  rw [sgValues, Multiset.map_map] at hr
  exact hr

lemma s11335_cartLaplacianNullity {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    {f : V → ℝ} (g : rdGraph A) (h : rdSpec (rdL A) f) :
    Fintype.card {i // f i = 0} = rdB A := by
  obtain ⟨E, ie, l, r, H, hi⟩ := rdFiniteInc g
  let _ := ie
  have hr := hi.rank g
  have hl := (prove_claim_45 V A g).1 E l r H hi
  have hdiag := le_antisymm (rdSimilar.rle h) (rdSimilar.rle (rdSimilar.sym h))
  rw [Matrix.rank_diagonal] at hdiag
  have hc := Fintype.card_subtype_compl (fun i => f i = 0)
  have hle := Fintype.card_subtype_le (fun i => f i = 0)
  change Fintype.card {i // ¬ f i = 0} = (rdL A).rank at hdiag
  rw [hc] at hdiag
  omega

lemma s11335_cartFromRD {V : Type} {A : SgM V} (g : rdGraph A) : sgGraph A := by
  refine ⟨g.diag, g.sym, ?_⟩
  intro x y
  by_cases e : A x y = 0
  · exact Or.inl e
  · exact Or.inr (g.sign _ _ e)

-- The matrix written with one moving coordinate is the same as the
-- Cartesian basis construction using unit masks.
lemma s11335_cartMatrix {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {P : ∀ i, SgM (X i)}
    (h : ∀ i, rdGraph (P i)) : sgCP P = rdNE P (rdCart I) := by
  rw [rdNE_sum h, rdCart_mat]
  ext u v
  rw [sgCP, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [rdTM, rdTensor, Matrix.of_apply, ← Finset.mul_prod_erase _ _ (mem_univ i)]
  by_cases e : ∀ j, j ≠ i → u j = v j
  · rw [ite_eq_left e, Finset.prod_eq_one ?_, mul_one]
    · simp [rdUnit]
    · intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      simp [rdUnit, hji, Matrix.one_apply, e j hji]
  · rw [ite_eq_right e]
    push Not at e
    obtain ⟨j, hji, hj⟩ := e
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, mem_univ j⟩) ?_, mul_zero]
    simp [rdUnit, hji, Matrix.one_apply_ne hj]

lemma s11335_cartProductFacts {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    {P : ∀ i, SgM (X i)} {f : ∀ i, X i → ℝ}
    (h : ∀ i, sgGraph (P i)) (hf : ∀ i, sgSpec (sgL (P i)) = sgValues (f i)) :
    sgGraph (sgCP P) ∧ sgAvg (sgCP P) = ∑ i, sgAvg (P i) ∧
    rdB (sgCP P) = ∏ i, rdB (P i) ∧
    rdSpec (rdL (sgCP P)) (fun v => ∑ i, f i (v i)) ∧
    ∀ v : ∀ i, X i, 0 ≤ ∑ i, f i (v i) := by
  have g := fun i => s11335_cartToRD (h i)
  have hl := fun i => s11335_cartPSDList (prove_claim_44 (X i) (P i) (h i)) (hf i)
  rw [s11335_cartMatrix g]
  refine ⟨s11335_cartFromRD (rdNE_graph g (rdCart_basis I)), rdCart_avg g,
    prove_claim_14 I X P g, ?_, ?_⟩
  · rw [rdCart_L g]
    exact rdCart_spec (fun i => (hl i).1)
  · exact fun v => Finset.sum_nonneg (fun i _ => (hl i).2 (v i))

lemma s11335_cartSizeAvg {V : Type} [Fintype V] [Nonempty V] (A : SgM V) :
    sgSize A = Fintype.card V * sgAvg A / 2 := by
  have hp : (Fintype.card V : ℝ) ≠ 0 := by positivity
  rw [sgSize, sgAvg, mul_div_cancel₀ _ hp]

lemma s11335_cartIncSize {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (h : sgInc A H) : sgSize A = Fintype.card E := by
  have he := Matrix.trace_mul_comm H Hᵀ
  rw [prove_claim_43 V E A H h, sgL, sgD, Matrix.trace_sub, Matrix.trace_diagonal] at he
  have hd : A.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, h.1.1]
  have he' : (Hᵀ * H).trace = ∑ _ : E, (2 : ℝ) := by
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [fun i => (sgAbs (h.2.1 i e)).1, h.2.2.1]
  rw [hd, sub_zero, he', Finset.sum_const, nsmul_eq_mul, card_univ] at he
  rw [sgSize, he]
  ring

-- Cancel the common part of the two lists of extra eigenvalues. This
-- records a deduction on the correct side when the edge count is smaller.
lemma s11335_cartLineSpectrum {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {A : SgM V} {H : Matrix V E ℝ} {y : V → ℝ} (h : sgInc A H)
    (hy : rdSpec (rdL A) y) :
    sgSpec (sgLine H) + Multiset.replicate (Fintype.card V - Fintype.card E) 2 =
      sgValues (fun v => 2 - y v) + Multiset.replicate (Fintype.card E - Fintype.card V) 2 ∧
    sgEnergy (sgLine H) = (∑ v, |y v - 2|) + 2 * ((Fintype.card E : ℝ) - Fintype.card V) := by
  have hs : sgSpec (sgL A) = sgValues y := s11335_cartSpecList hy
  have he : Multiset.replicate (Fintype.card E) 2 + sgValues (fun v => 2 - y v) =
      Multiset.replicate (Fintype.card V) 2 + sgSpec (sgLine H) := by
    have eq := congrArg (Multiset.map (fun x : ℝ => 2 - x)) (sgGram A H h)
    rw [Multiset.map_add, Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate,
      sub_zero, hs, ← sgRef _ (sgHt H) 2, ← sgLineId A H h] at eq
    simpa only [sgValues, Multiset.map_map, Function.comp_def] using eq
  constructor
  · apply add_right_cancel (b := Multiset.replicate (min (Fintype.card V) (Fintype.card E)) 2)
    rw [add_assoc, add_assoc, ← Multiset.replicate_add, ← Multiset.replicate_add,
      show Fintype.card V - Fintype.card E + min (Fintype.card V) (Fintype.card E) =
        Fintype.card V by omega,
      show Fintype.card E - Fintype.card V + min (Fintype.card V) (Fintype.card E) =
        Fintype.card E by omega, add_comm, ← he, add_comm]
  · have hm : (Fintype.card E : ℝ) * 2 + (∑ v, |y v - 2|) =
        (Fintype.card V : ℝ) * 2 + sgEnergy (sgLine H) := by
      have eq := congrArg (fun s : Multiset ℝ => (s.map fun x => |x|).sum) he
      simpa [sgEnergy, sgValues, Function.comp_def, abs_sub_comm (2 : ℝ),
        Multiset.sum_replicate, nsmul_eq_mul] using eq
    linarith

/- Record the ordered vertices of an inductive walk. The edge product
   along this sequence is exactly the sign carried by the walk. -/
lemma s11335_cartWalkTrace {V : Type} {A : SgM V} {x y : V} {n k : ℕ} {t : ℝ}
    (w : rdWalk A x y n k t) :
    ∃ v : ℕ → V, v 0 = x ∧ v n = y ∧
      (∀ i < n, A (v i) (v (i+1)) ≠ 0) ∧ sgProd A n v = t := by
  induction w with
  | stop x => exact ⟨fun _ => x, rfl, rfl, by simp, by simp [sgProd]⟩
  | @step x y z m k t e w ih =>
    obtain ⟨v,hx,hy,he,hp⟩ := ih
    let u : ℕ → V := fun
      | 0 => x
      | i+1 => v i
    refine ⟨u, rfl, hy, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact (show A x (v 0) ≠ 0 by rwa [hx])
      | succ i => exact he i (by omega)
    · rw [sgProd, Finset.prod_range_succ']
      change sgProd A m v * A x (v 0) = A x y * t
      rw [hp, hx, mul_comm]

/- Any contiguous interval of the sequence is a walk. Retaining the
   product up to each endpoint avoids divisions when splicing intervals. -/
lemma s11335_cartWalkSegment {V : Type} {A : SgM V} {v : ℕ → V} {n : ℕ}
    (he : ∀ i < n, A (v i) (v (i+1)) ≠ 0)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    ∃ k t, rdWalk A (v i) (v j) (j-i) k t ∧ sgProd A j v = sgProd A i v * t := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨0, 1, by simpa using (rdWalk.stop (A := A) (v i)), by simp⟩
  | succ j hij ih =>
    obtain ⟨k,t,w,ht⟩ := ih (by omega)
    have w' := w.append (rdOne (he j hj))
    rw [show 1+(j-i) = j+1-i by omega] at w'
    refine ⟨_, _, w', ?_⟩
    rw [show sgProd A (j+1) v = sgProd A j v * A (v j) (v (j+1)) by
      rw [sgProd, sgProd, Finset.prod_range_succ], ht, mul_assoc]

/- Simple-cycle balance implies closed-walk balance. A repeated vertex
   splits the walk into shorter closed walks, a two-step reversal has
   positive sign, and a one-step closed walk contradicts the zero diagonal. -/
lemma s11335_cartWalkBalanced {V : Type} {A : SgM V} (g : rdGraph A) (b : sgBalanced A) :
    rdBal A := by
  intro x n k t w
  induction n using Nat.strong_induction_on generalizing x k t with
  | ind n ih =>
    obtain ⟨v,hx,hy,he,hp⟩ := s11335_cartWalkTrace w
    have endpt : v n = v 0 := hy.trans hx.symm
    rw [← hp]
    by_cases simple : Set.InjOn v (Set.Iio n)
    · by_cases hn : 3 ≤ n
      · exact b n v ⟨hn,endpt,simple,he⟩
      interval_cases n
      · simp [sgProd]
      · have e := he 0 (by decide)
        rw [endpt, g.diag] at e
        contradiction
      · have e := he 0 (by decide)
        simpa [sgProd, Finset.prod_range_succ, endpt, g.sym (v 1) (v 0)] using
          (g.sign _ _ e).sq
    have rep : ∃ i j, i < j ∧ j < n ∧ v i = v j := by
      simp only [Set.InjOn, Set.mem_Iio] at simple
      push Not at simple
      obtain ⟨i,hi,j,hj,eq,ne⟩ := simple
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact ⟨i,j,lt,hj,eq⟩
      · exact ⟨j,i,gt,hi,eq.symm⟩
    obtain ⟨i,j,lt,hj,eq⟩ := rep
    obtain ⟨_,u,p,hu⟩ := s11335_cartWalkSegment he (Nat.zero_le i) (by omega)
    obtain ⟨_,a,m,ha⟩ := s11335_cartWalkSegment he lt.le hj.le
    obtain ⟨_,c,s,hc⟩ := s11335_cartWalkSegment he hj.le le_rfl
    rw [← eq] at m
    rw [← eq, endpt] at s
    have hm : a = 1 := ih _ (by omega) _ _ _ m
    have hs : u*c = 1 := ih _ (by omega) _ _ _ (p.append s)
    rw [hc,ha,hu,hm,show sgProd A 0 v = 1 by simp [sgProd],one_mul,mul_one,hs]

lemma s11335_cartWalkSimple {V : Type} {A : SgM V} (b : rdBal A) : sgBalanced A := by
  intro n v hv
  obtain ⟨k,t,w,ht⟩ := s11335_cartWalkSegment hv.2.2.2 (Nat.zero_le n) le_rfl
  rw [hv.2.1] at w
  rw [ht, b _ _ _ _ w]
  simp [sgProd]

/- The two reachability predicates define the same subset of vertices. -/
lemma s11335_cartWalkComponent {V : Type} (A : SgM V) (x : V) :
    {y | Relation.ReflTransGen (fun i j => A i j ≠ 0) x y} = rdComp A x := by
  ext y
  constructor
  · intro h
    change Relation.ReflTransGen (fun i j => A i j ≠ 0) x y at h
    induction h with
    | refl => exact rdRefl A x
    | tail _ e ih =>
      obtain ⟨_,_,_,p⟩ := ih
      exact ⟨_,_,_,p.append (rdOne e)⟩
  · rintro ⟨n,k,t,w⟩
    change Relation.ReflTransGen (fun i j => A i j ≠ 0) x y
    induction w with
    | stop => exact .refl
    | step e _ ih => exact .head e ih

lemma s11335_cartWalkRestrict {V : Type} {A : SgM V} {x y z : V} {n k : ℕ} {t : ℝ}
    (w : rdWalk A x y n k t) (hx : x ∈ rdComp A z) :
    ∃ hy : y ∈ rdComp A z,
      rdWalk (A.submatrix (Subtype.val : rdComp A z → V) Subtype.val)
        ⟨x,hx⟩ ⟨y,hy⟩ n k t := by
  induction w with
  | stop => exact ⟨hx,rdWalk.stop _⟩
  | @step x y u m k t e w ih =>
    have hy : y ∈ rdComp A z := by
      obtain ⟨_,_,_,p⟩ := hx
      exact ⟨_,_,_,p.append (rdOne e)⟩
    obtain ⟨hu,r⟩ := ih hy
    refine ⟨hu, ?_⟩
    exact rdWalk.step (x := ⟨x,hx⟩) e r

lemma s11335_cartWalkAdvance {V : Type} [Fintype V] {A : SgM V} {x y : V} (g : rdGraph A)
    (p : rdLocal A x) (h : y ∈ rdComp A x) : rdLocal A y := by
  classical
  obtain ⟨n,k,t,w⟩ := h
  induction w with
  | stop => exact p
  | step e _ ih => exact ih (p.advance g e)

lemma s11335_cartWalkLocal {V : Type} [Fintype V] {A : SgM V} (g : rdGraph A) (x : V) :
    sgBalanced (A.submatrix (Subtype.val : rdComp A x → V) Subtype.val) ↔ rdLocal A x := by
  classical
  constructor
  · intro b n k t w
    have subg : rdGraph (A.submatrix (Subtype.val : rdComp A x → V) Subtype.val) :=
      ⟨fun i => g.diag i.val, fun i j => g.sym i.val j.val, fun i j => g.sign i.val j.val⟩
    obtain ⟨_,r⟩ := s11335_cartWalkRestrict w (rdRefl A x)
    exact s11335_cartWalkBalanced subg b _ _ _ _ r
  · intro b
    apply s11335_cartWalkSimple
    intro y n k t w
    exact s11335_cartWalkAdvance g b y.property _ _ _ (w.embed Subtype.val A (fun _ _ _ => rfl))

lemma s11335_cartBalancedCount {V : Type} [Fintype V] {A : SgM V} (g : sgGraph A) :
    sgB A = rdB A := by
  have eq : {s : Set V | sgComp A s ∧ sgBalanced (A.submatrix (Subtype.val : s → V) Subtype.val)}
      = rdSets A (rdLocal A) := by
    ext s
    constructor
    · rintro ⟨⟨x,hx⟩,b⟩
      rw [s11335_cartWalkComponent] at hx
      subst s
      exact ⟨x,(s11335_cartWalkLocal (s11335_cartToRD g) x).mp b,rfl⟩
    · rintro ⟨x,p,rfl⟩
      exact ⟨⟨x,(s11335_cartWalkComponent A x).symm⟩,(s11335_cartWalkLocal (s11335_cartToRD g) x).mpr p⟩
  exact congrArg (fun S : Set (Set V) => Nat.card S) eq

-- [REPAIR] Theorem 3.11 uses nonempty factors in a nonempty family, as
-- required by the printed average degrees and by the indexed product.
-- The tuple list has n entries, including b copies of 2. The convention
-- on page 17 deducts n - m of those copies when m < n. The multiset
-- identity expresses this by adding them to the line spectrum instead.
-- The energy correction always uses the signed real difference m - n.
-- 隐含条件与退化情形：指标族与各顶点集非空。边数少于顶点数时，在等式左边补足特征值二的重数，能量修正用实数差。
theorem prove_claim_20 : Audit.A3313.claim_20 := by
  intro I _ _ _ X _ _ _ P f h hf G n y
  obtain ⟨hG, havg, hb, hy, hpos⟩ := s11335_cartProductFacts h hf
  have hbal : sgB G = ∏ i, sgB (P i) := by
    rw [s11335_cartBalancedCount hG, hb]
    exact Finset.prod_congr rfl (fun i _ => (s11335_cartBalancedCount (h i)).symm)
  refine ⟨Fintype.card_pi, havg, s11335_cartSizeAvg G, hbal, ?_, ?_, ?_⟩
  · have hz : (fun i => 2 - y i = 2) = (fun i => y i = 0) := by
      funext i
      exact propext (by constructor <;> intro he <;> linarith)
    rw [s11335_cartCount, ← Nat.card_eq_fintype_card, hz, Nat.card_eq_fintype_card, s11335_cartBalancedCount hG]
    exact s11335_cartLaplacianNullity (s11335_cartToRD hG) hy
  · intro v hv
    have hle : 0 ≤ y v := hpos v
    exact lt_of_le_of_ne (sub_le_self _ hle) hv
  · intro E _ _ H hH m
    refine ⟨?_, s11335_cartLineSpectrum hH hy⟩
    have he : (m : ℝ) = n * sgAvg G / 2 := (s11335_cartIncSize hH).symm.trans (s11335_cartSizeAvg G)
    rw [he]
    ring

-- S11337
open Audit.A3313 Finset SimpleGraph
open scoped Classical Matrix

-- The support graph forgets the signs and retains exactly the nonzero entries.
def s11337_forestGraph {V : Type} {A : SgM V} (h : sgGraph A) : SimpleGraph V where
  Adj i j := A i j ≠ 0
  symm := ⟨fun i j hij => by rw [h.2.1]; exact hij⟩
  loopless := ⟨fun i hii => hii (h.1 i)⟩

lemma s11337_forestAcyclic {V : Type} {A : SgM V} {G : SimpleGraph V}
    (h : ∀ i j, G.Adj i j ↔ A i j ≠ 0) : sgAcyclic A ↔ G.IsAcyclic := by
  constructor
  · intro ha x p hp
    apply ha p.length p.getVert
    refine ⟨hp.three_le_length, by rw [p.getVert_length, p.getVert_zero], ?_,
      fun i hi => (h _ _).mp (p.adj_getVert_succ hi)⟩
    exact hp.getVert_injOn'.mono (fun i hi => Nat.le_sub_one_of_lt hi)
  · intro ha n v hc
    obtain ⟨hn, hend, hinj, hedges⟩ := hc
    have key {i j : Fin n} (he : (j - i).val = 1) : G.Adj (v i) (v j) := by
      apply (h _ _).mpr
      have e := hedges i i.isLt
      by_cases hij : j < i
      · rw [Fin.coe_sub_iff_lt.mpr hij] at he
        rw [show i.val + 1 = n by omega, hend] at e
        rw [show j.val = 0 by omega]
        exact e
      · rw [Fin.sub_val_of_le (le_of_not_gt hij)] at he
        rw [show j.val = i.val + 1 by omega]
        exact e
    apply (SimpleGraph.isAcyclic_iff_free_cycleGraph.mp ha) n hn
    refine ⟨⟨fun i => v i, fun hij => ?_⟩, fun i j hij => ?_⟩
    · exact (SimpleGraph.cycleGraph_adj'.mp hij).elim (fun e => (key e).symm) key
    · exact Fin.ext (hinj i.isLt j.isLt hij)

lemma s11337_forestSupp {V : Type} {A : SgM V} {G : SimpleGraph V}
    (hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0)) (v : V) :
    (G.connectedComponentMk v).supp =
      {j | Relation.ReflTransGen (fun i j => A i j ≠ 0) v j} := by
  ext j
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm, hr]
  rfl

lemma s11337_forestComponent {V : Type} {A : SgM V} {G : SimpleGraph V}
    (hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0))
    (c : G.ConnectedComponent) : sgComp A c.supp := by
  induction c using ConnectedComponent.ind with
  | _ i => exact ⟨i, s11337_forestSupp hr i⟩

lemma s11337_forestComponentCount {V : Type} {A : SgM V} {G : SimpleGraph V}
    (hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0)) :
    Nat.card G.ConnectedComponent = sgC A := by
  let f : G.ConnectedComponent → {s : Set V // sgComp A s} :=
    fun c => ⟨c.supp, s11337_forestComponent hr c⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · exact fun _ _ e => ConnectedComponent.supp_injective (congrArg Subtype.val e)
  · rintro ⟨s, i, he⟩
    exact ⟨G.connectedComponentMk i, Subtype.ext ((s11337_forestSupp hr i).trans he.symm)⟩

lemma s11337_forestDegree {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A) (x : V) :
    sgDeg A x = ((s11337_forestGraph h).degree x : ℝ) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, ← sum_boole]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rcases h.2.2 x y with e | e | e <;> norm_num [s11337_forestGraph, e]

lemma s11337_forestSizeEdges {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A) :
    sgSize A = ((s11337_forestGraph h).edgeSet.ncard : ℝ) := by
  unfold sgSize
  simp_rw [s11337_forestDegree h]
  rw [← Nat.cast_sum, sum_degrees_eq_twice_card_edges, edgeFinset_card,
    ← Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_ofNat]
  change 2 * ((s11337_forestGraph h).edgeSet.ncard : ℝ) / 2 = _
  ring

lemma s11337_forestIncSize {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (h : sgInc A H) : sgSize A = Fintype.card E := by
  have he := Matrix.trace_mul_comm H Hᵀ
  rw [prove_claim_43 V E A H h, sgL, sgD, Matrix.trace_sub, Matrix.trace_diagonal] at he
  have hd : A.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, h.1.1]
  have he' : (Hᵀ * H).trace = ∑ _ : E, (2 : ℝ) := by
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [fun i => (sgAbs (h.2.1 i e)).1, h.2.2.1]
  rw [hd, sub_zero, he', Finset.sum_const, nsmul_eq_mul, card_univ] at he
  rw [sgSize, he]
  ring

-- Equality holds precisely when a spanning forest already uses every edge.
lemma s11337_forestEquality {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A) :
    (s11337_forestGraph h).edgeSet.ncard + sgC A = Fintype.card V ↔ sgAcyclic A := by
  let G := s11337_forestGraph h
  have hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0) :=
    SimpleGraph.reachable_eq_reflTransGen
  rw [s11337_forestAcyclic (G := G) (A := A) (fun _ _ => Iff.rfl), ← Nat.card_eq_fintype_card]
  constructor
  · intro he
    obtain ⟨F, hle, hf, hre⟩ := SimpleGraph.exists_isAcyclic_reachable_eq_le (G := G)
    have hcard := hf.ncard_edgeSet_add_card_connectedComponent
    rw [s11337_forestComponentCount (hre.trans hr)] at hcard
    have eq : F = G := by
      apply SimpleGraph.edgeSet_injective
      exact Set.eq_of_subset_of_ncard_le (edgeSet_mono hle)
        (Nat.le_of_eq (Nat.add_right_cancel (he.trans hcard.symm)))
    exact eq ▸ hf
  · intro ha
    rw [← s11337_forestComponentCount hr]
    exact ha.ncard_edgeSet_add_card_connectedComponent

-- [REPAIR] The forest criterion in the proof of Corollary 4.14 is a
-- graph identity. It holds in both directions without the surrounding
-- regularity or positive-degree assumptions, including isolated vertices
-- and the empty graph. We write m + c(G) = n to avoid truncated subtraction.
-- 退化情形：森林计数包括空图和孤立点。采用边数加分量数等于顶点数的形式，避免自然数减法截断。
theorem a35Claim75 : Audit.A3313.claim_75 := by
  intro V E _ _ A H _ h
  have he : (s11337_forestGraph h.1).edgeSet.ncard = Fintype.card E := by
    exact_mod_cast (s11337_forestSizeEdges h.1).symm.trans (s11337_forestIncSize h)
  rw [← he]
  exact s11337_forestEquality h.1

-- An edge deficit in the whole graph forces an edge deficit in at least
-- one connected component. The connected lower bound is sharp there.
lemma s11337_forestTreeComponent {V : Type} [Fintype V] {A : SgM V}
    (h : sgGraph A) (hsmall : sgSize A < Fintype.card V) : sgTreeComp A := by
  let G := s11337_forestGraph h
  let _ := Fintype.ofFinite G.ConnectedComponent
  have hsum : (∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard) <
      ∑ c : G.ConnectedComponent, c.supp.ncard := by
    rw [sum_connectedComponent_ncard_edgeSet, sum_connectedComponent_ncard_supp,
      Nat.card_eq_fintype_card]
    rw [s11337_forestSizeEdges h] at hsmall
    exact_mod_cast hsmall
  obtain ⟨c, _, hc⟩ := Finset.exists_lt_of_sum_lt hsum
  have ht : c.toSimpleGraph.IsTree := by
    refine SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨c.connected_toSimpleGraph, le_antisymm ?_ c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one⟩
    exact hc
  have hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0) :=
    SimpleGraph.reachable_eq_reflTransGen
  refine ⟨c.supp, s11337_forestComponent hr c, ?_⟩
  exact (s11337_forestAcyclic (G := c.toSimpleGraph)
    (A := A.submatrix (Subtype.val : c.supp → V) Subtype.val) (fun _ _ => Iff.rfl)).mpr
      ht.isAcyclic

lemma s11337_forestPullback {V W : Type} {A : SgM V} {B : SgM W} {s : Set W}
    {w : W} (hs : s = {j | Relation.ReflTransGen (fun i j => B i j ≠ 0) w j})
    (ht : sgAcyclic (B.submatrix (Subtype.val : s → W) Subtype.val))
    (f : V → W) (x : V) (hf : f x = w) (hi : Function.Injective f)
    (he : ∀ i j, A i j ≠ 0 → B (f i) (f j) ≠ 0) : sgTreeComp A := by
  let t := {j | Relation.ReflTransGen (fun i j => A i j ≠ 0) x j}
  have hmem (y : t) : f y ∈ s := by
    rw [hs, ← hf]
    exact Relation.ReflTransGen.lift (p := fun i j => B i j ≠ 0) f he x y y.prop
  let g : t → s := fun y => ⟨f y, hmem y⟩
  have hg : Function.Injective g := fun _ _ e =>
    Subtype.ext (hi (congrArg Subtype.val e))
  refine ⟨t, ⟨x, rfl⟩, ?_⟩
  intro n v hc
  apply ht n (g ∘ v)
  refine ⟨hc.1, congrArg g hc.2.1, ?_, fun i hi' => he _ _ (hc.2.2.2 i hi')⟩
  exact fun _ ha _ hb e => hc.2.2.1 ha hb (hg e)

lemma s11337_forestSparseVertex {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A)
    (hsmall : sgSize A < Fintype.card V) :
    ∃ u, ∀ y z, A u y ≠ 0 → A u z ≠ 0 → y = z := by
  have hsum : ∑ u, sgDeg A u < ∑ _ : V, (2 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, card_univ]
    exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hsmall
  obtain ⟨u, _, hu⟩ := Finset.exists_lt_of_sum_lt hsum
  refine ⟨u, ?_⟩
  intro y z hy hz
  by_contra hne
  have hs : ({y,z} : Finset V) ⊆ (s11337_forestGraph h).neighborFinset u := by
    intro i hi
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hy
    · exact hz
  have hcard := Finset.card_le_card hs
  rw [card_pair hne, card_neighborFinset_eq_degree] at hcard
  rw [s11337_forestDegree h] at hu
  exact (not_le_of_gt hu) (by exact_mod_cast hcard)

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
  [∀ i, DecidableEq (X i)] {P : ∀ i, SgM (X i)}

lemma s11337_forestCPEntry (P : ∀ i, SgM (X i)) (u v : ∀ i, X i) (i : I) (hi : u i ≠ v i) :
    sgCP P u v = if ∀ j, j ≠ i → u j = v j then P i (u i) (v i) else 0 := by
  unfold sgCP
  rw [Matrix.of_apply]
  exact Finset.sum_eq_single_of_mem i (mem_univ _) (fun j _ hji =>
    ite_eq_right (fun he => hi (he i hji.symm)))

lemma s11337_forestCPGraph (h : ∀ i, sgGraph (P i)) : sgGraph (sgCP P) := by
  have hd (u : ∀ i, X i) : sgCP P u u = 0 := by
    simp [sgCP, fun i => (h i).1]
  refine ⟨hd, ?_, ?_⟩
  · intro u v
    simp only [sgCP, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    have he : (∀ j, j ≠ i → u j = v j) ↔ (∀ j, j ≠ i → v j = u j) :=
      ⟨fun e j hj => (e j hj).symm, fun e j hj => (e j hj).symm⟩
    simp only [he, (h i).2.1 (u i) (v i)]
  · intro u v
    by_cases e : u = v
    · exact Or.inl (e ▸ hd v)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp e
    rw [s11337_forestCPEntry P u v i hi]
    split
    · exact (h i).2.2 _ _
    · exact Or.inl rfl

lemma s11337_forestUpdate (h : ∀ i, sgGraph (P i)) (u : ∀ i, X i) (i : I) (x y : X i) :
    sgCP P (Function.update u i x) (Function.update u i y) = P i x y := by
  by_cases e : x = y
  · subst y
    rw [(s11337_forestCPGraph h).1, (h i).1]
  rw [s11337_forestCPEntry P _ _ i (by simpa), ite_eq_left ?_, Function.update_self, Function.update_self]
  intro j hj
  simp [Function.update_of_ne hj]

-- Restricting a tree component along any one coordinate gives a tree
-- component in that factor. A vertex of degree at most one locates the
-- only possible factor without an isolated vertex.
-- [REPAIR] The paragraph before Theorem 3.11 concerns a nonempty family
-- of signed graphs. An empty vertex set in any factor makes m < n impossible.
-- An isolated vertex counts as a tree. Thus when every factor has one,
-- any factor can serve as the designated exception. Only necessity is claimed.
-- 隐含条件与退化情形：这里只证必要性。指标族非空，孤立点也算树分量。若每个因子都有孤立点，可任选一个例外指标。
theorem prove_claim_64 : Audit.A3313.claim_64 := by
  intro I _ hne _ X _ _ _ P h G hsmall
  have hG : sgGraph G := s11337_forestCPGraph h
  have ht := s11337_forestTreeComponent hG hsmall
  refine ⟨ht, ?_⟩
  obtain ⟨s, ⟨w, hs⟩, ha⟩ := ht
  have hf (i : I) : sgTreeComp (P i) := by
    refine s11337_forestPullback hs ha (Function.update w i) (w i)
      (Function.update_eq_self i w) (Function.update_injective w i) ?_
    intro x y he
    change sgCP P _ _ ≠ 0
    rwa [s11337_forestUpdate h]
  obtain ⟨u, hu⟩ := s11337_forestSparseVertex hG hsmall
  have he (i : I) (x : X i) (hx : P i (u i) x ≠ 0) : G u (Function.update u i x) ≠ 0 := by
    have eq := s11337_forestUpdate h u i (u i) x
    rw [Function.update_eq_self] at eq
    exact fun e => hx (eq.symm.trans e)
  by_cases hall : ∀ i, ∀ x, P i (u i) x = 0
  · obtain ⟨i⟩ := hne
    exact ⟨i, hf i, fun j _ => ⟨u j, hall j⟩⟩
  push Not at hall
  obtain ⟨i, x, hx⟩ := hall
  refine ⟨i, hf i, ?_⟩
  intro j hji
  refine ⟨u j, ?_⟩
  intro y
  by_contra hy
  have eq := congrFun (hu _ _ (he i x hx) (he j y hy)) j
  rw [Function.update_of_ne hji, Function.update_self] at eq
  exact hy (by rw [← eq, (h j).1])

-- S9377
open Audit.A3313
open Matrix Finset

theorem s9377_entry_abs_le {x : ℝ} (h : sgEntry x) : |x| ≤ 1 := by
  rcases h with rfl | rfl | rfl <;> norm_num

theorem s9377_entry_abs_eq {x : ℝ} (h : sgEntry x) : |x| = 0 ∨ |x| = 1 := by
  rcases h with rfl | rfl | rfl <;> norm_num

theorem s9377_abs_one {x : ℝ} (h : sgEntry x) (hx : x ≠ 0) : |x| = 1 := by
  rcases s9377_entry_abs_eq h with h | h
  · exact absurd (abs_eq_zero.mp h) hx
  · exact h

theorem s9377_common_abs {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (hinc : sgInc A H) {e g : E} (heg : e ≠ g) :
    |∑ i, H i e * H i g| = ∑ i, |H i e| * |H i g| := by
  classical
  by_cases hex : ∃ i, H i e ≠ 0 ∧ H i g ≠ 0
  · obtain ⟨i0, he0, hg0⟩ := hex
    have huniq : ∀ i, i ≠ i0 → H i e = 0 ∨ H i g = 0 := by
      intro i hi
      by_contra hcon
      push_neg at hcon
      have hsum := (hinc.2.2.2 i i0 hi).1
      have hle : |A i i0| ≤ 1 := s9377_entry_abs_le (hinc.1.2.2 i i0)
      have ht : ∀ x : E, x = e ∨ x = g → |H i x| * |H i0 x| = 1 := by
        intro x hx
        rcases hx with rfl | rfl
        · rw [s9377_abs_one (hinc.2.1 i x) hcon.1, s9377_abs_one (hinc.2.1 i0 x) he0, mul_one]
        · rw [s9377_abs_one (hinc.2.1 i x) hcon.2, s9377_abs_one (hinc.2.1 i0 x) hg0, mul_one]
      have hge : (2 : ℝ) ≤ ∑ x, |H i x| * |H i0 x| := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun x => |H i x| * |H i0 x|) (Finset.mem_univ e)
        have h2 : |H i g| * |H i0 g| ≤
            ∑ x ∈ Finset.univ.erase e, |H i x| * |H i0 x| :=
          Finset.single_le_sum (f := fun x => |H i x| * |H i0 x|)
            (fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_erase.mpr ⟨Ne.symm heg, Finset.mem_univ g⟩)
        rw [ht e (Or.inl rfl)] at h1
        rw [ht g (Or.inr rfl)] at h2
        linarith
      rw [hsum] at hge
      linarith
    have hL : (∑ i, H i e * H i g) = H i0 e * H i0 g :=
      Finset.sum_eq_single i0
        (fun i _ hi => by rcases huniq i hi with h | h <;> simp [h])
        (fun h => absurd (Finset.mem_univ i0) h)
    have hR : (∑ i, |H i e| * |H i g|) = |H i0 e| * |H i0 g| :=
      Finset.sum_eq_single i0
        (fun i _ hi => by rcases huniq i hi with h | h <;> simp [h])
        (fun h => absurd (Finset.mem_univ i0) h)
    rw [hL, hR, abs_mul]
  · push_neg at hex
    have hz : ∀ i : V, H i e * H i g = 0 ∧ |H i e| * |H i g| = 0 := by
      intro i
      by_cases h : H i e = 0
      · simp [h]
      · have hg : H i g = 0 := hex i h
        simp [hg]
    rw [Finset.sum_eq_zero (fun i _ => (hz i).1),
      Finset.sum_eq_zero (fun i _ => (hz i).2)]
    simp


theorem s9377_support_unique {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (hinc : sgInc A H) {e : E} {i j k : V}
    (hij : i ≠ j) (hi : H i e ≠ 0) (hj : H j e ≠ 0) (hk : H k e ≠ 0) :
    k = i ∨ k = j := by
  classical
  by_contra hcon
  push_neg at hcon
  have hsum : (∑ x ∈ ({i, j, k} : Finset V), |H x e|) ≤ ∑ x, |H x e| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => abs_nonneg _)
  rw [hinc.2.2.1 e] at hsum
  have hcard : ({i, j, k} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [Ne.symm hcon.2]
    · simp [hij, Ne.symm hcon.1]
  have hterms : (∑ x ∈ ({i, j, k} : Finset V), |H x e|) = 3 := by
    rw [Finset.sum_insert (by simp [hij, Ne.symm hcon.1]),
      Finset.sum_insert (by simp [Ne.symm hcon.2]), Finset.sum_singleton,
      s9377_abs_one (hinc.2.1 i e) hi, s9377_abs_one (hinc.2.1 j e) hj,
      s9377_abs_one (hinc.2.1 k e) hk]
    norm_num
  rw [hterms] at hsum
  norm_num at hsum

theorem s9377_line_entry {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {A : SgM V} {H : Matrix V E ℝ} (hinc : sgInc A H) {e f : E} {w : V}
    (hef : e ≠ f) (he : H w e ≠ 0) (hf : H w f ≠ 0) :
    sgLine H e f = -(H w e * H w f) := by
  classical
  have huniq : ∀ i, i ≠ w → H i e = 0 ∨ H i f = 0 := by
    intro i hi
    by_contra hcon
    push_neg at hcon
    have hsum := (hinc.2.2.2 i w hi).1
    have hle : |A i w| ≤ 1 := s9377_entry_abs_le (hinc.1.2.2 i w)
    have ht : ∀ x : E, x = e ∨ x = f → |H i x| * |H w x| = 1 := by
      intro x hx
      rcases hx with rfl | rfl
      · rw [s9377_abs_one (hinc.2.1 i x) hcon.1, s9377_abs_one (hinc.2.1 w x) he, mul_one]
      · rw [s9377_abs_one (hinc.2.1 i x) hcon.2, s9377_abs_one (hinc.2.1 w x) hf, mul_one]
    have hge : (2 : ℝ) ≤ ∑ x, |H i x| * |H w x| := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun x => |H i x| * |H w x|) (Finset.mem_univ e)
      have h2 : |H i f| * |H w f| ≤
          ∑ x ∈ Finset.univ.erase e, |H i x| * |H w x| :=
        Finset.single_le_sum (f := fun x => |H i x| * |H w x|)
          (fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_erase.mpr ⟨Ne.symm hef, Finset.mem_univ f⟩)
      rw [ht e (Or.inl rfl)] at h1
      rw [ht f (Or.inr rfl)] at h2
      linarith
    rw [hsum] at hge
    linarith
  have hsum : (∑ i, H i e * H i f) = H w e * H w f :=
    Finset.sum_eq_single w
      (fun i _ hi => by rcases huniq i hi with h | h <;> simp [h])
      (fun h => absurd (Finset.mem_univ w) h)
  unfold sgLine
  simp only [Matrix.of_apply, if_neg hef]
  rw [hsum]

theorem prove_claim_60 : Audit.A3313.claim_60 := by
  intro V E _ _ _ A H hinc
  classical
  refine ⟨sgLineId A H hinc, ?_, ?_, ?_⟩
  · ext e f
    by_cases hef : e = f
    · subst hef
      simp [sgU, sgLine, sgUL]
    · simp only [sgU, Matrix.of_apply, sgLine, if_neg hef, sgUL]
      rw [abs_neg, s9377_common_abs hinc hef]
  · intro n v hc e hen he
    obtain ⟨hn3, hvn, hvinj, hvedge⟩ := hc
    have hvv : ∀ j < n, v j ≠ v (j + 1) := by
      intro j hj hEq
      by_cases hj1 : j + 1 < n
      · have := hvinj (Set.mem_Iio.mpr hj) (Set.mem_Iio.mpr hj1) hEq
        omega
      · have hjn : j + 1 = n := by omega
        rw [hjn, hvn] at hEq
        have := hvinj (Set.mem_Iio.mpr hj) (Set.mem_Iio.mpr (by omega : 0 < n)) hEq
        omega
    have he_ne : ∀ j < n, e j ≠ e (j + 1) := by
      intro j hj hEq
      by_cases hj1 : j + 1 < n
      · have hsupp := s9377_support_unique hinc (hvv j hj) (he j hj).1 (he j hj).2
          (show H (v (j + 1 + 1)) (e j) ≠ 0 from hEq ▸ (he (j + 1) hj1).2)
        rcases hsupp with h | h
        · by_cases hj2 : j + 1 + 1 < n
          · have := hvinj (Set.mem_Iio.mpr hj2) (Set.mem_Iio.mpr hj) h
            omega
          · have hjn : j + 1 + 1 = n := by omega
            rw [hjn, hvn] at h
            have := hvinj (Set.mem_Iio.mpr (by omega : 0 < n))
              (Set.mem_Iio.mpr hj) h
            omega
        · by_cases hj2 : j + 1 + 1 < n
          · have := hvinj (Set.mem_Iio.mpr hj2) (Set.mem_Iio.mpr hj1) h
            omega
          · have hjn : j + 1 + 1 = n := by omega
            rw [hjn, hvn] at h
            have := hvinj (Set.mem_Iio.mpr (by omega : 0 < n))
              (Set.mem_Iio.mpr hj1) h
            omega
      · have hjn : j + 1 = n := by omega
        have hsupp := s9377_support_unique hinc (hvv j hj) (he j hj).1 (he j hj).2
          (show H (v 1) (e j) ≠ 0 from by
            have h1 : e (j + 1) = e 0 := by rw [hjn]; exact hen
            rw [hEq, h1]
            exact (he 0 (by omega)).2)
        rcases hsupp with h | h
        · have := hvinj (Set.mem_Iio.mpr (by omega : 1 < n))
            (Set.mem_Iio.mpr hj) h
          omega
        · rw [hjn, hvn] at h
          have := hvinj (Set.mem_Iio.mpr (by omega : 1 < n))
            (Set.mem_Iio.mpr (by omega : 0 < n)) h
          omega
    have he_key : ∀ i j : ℕ, i < j → j < n → e i ≠ e j := by
      intro i j hij hj hEq
      have hi : i < n := lt_trans hij hj
      by_cases hj1 : j + 1 < n
      · have hsupp := s9377_support_unique hinc (hvv j hj) (he j hj).1 (he j hj).2
          (show H (v i) (e j) ≠ 0 from hEq ▸ (he i hi).1)
        rcases hsupp with h | h
        · have := hvinj (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) h
          omega
        · have := hvinj (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj1) h
          omega
      · have hjn : j + 1 = n := by omega
        have hsupp := s9377_support_unique hinc (hvv j hj) (he j hj).1 (he j hj).2
          (show H (v i) (e j) ≠ 0 from hEq ▸ (he i hi).1)
        rcases hsupp with h | h
        · have := hvinj (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) h
          omega
        · rw [hjn, hvn] at h
          have hi0 : i = 0 :=
            hvinj (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr (by omega : 0 < n)) h
          subst hi0
          have hsupp2 := s9377_support_unique hinc (hvv j hj) (he j hj).1 (he j hj).2
            (show H (v 1) (e j) ≠ 0 from hEq ▸ (he 0 (by omega)).2)
          rcases hsupp2 with h2 | h2
          · have := hvinj (Set.mem_Iio.mpr (by omega : 1 < n))
              (Set.mem_Iio.mpr hj) h2
            omega
          · rw [hjn, hvn] at h2
            have := hvinj (Set.mem_Iio.mpr (by omega : 1 < n))
              (Set.mem_Iio.mpr (by omega : 0 < n)) h2
            omega
    have he_inj : Set.InjOn e (Set.Iio n) := by
      intro i hi j hj hEq
      simp only [Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact he_key i j h hj hEq
      · exact he_key j i h hi hEq.symm
    have hline : ∀ j < n, sgLine H (e j) (e (j + 1)) =
        -(H (v (j + 1)) (e j) * H (v (j + 1)) (e (j + 1))) := by
      intro j hj
      by_cases hj1 : j + 1 < n
      · exact s9377_line_entry hinc (he_ne j hj) (he j hj).2 (he (j + 1) hj1).1
      · have hjn : j + 1 = n := by omega
        have h1 : e (j + 1) = e 0 := by rw [hjn]; exact hen
        have h2 : v (j + 1) = v 0 := by rw [hjn]; exact hvn
        rw [h1, h2]
        exact s9377_line_entry hinc (by rw [← h1]; exact he_ne j hj)
          (by rw [← h2]; exact (he j hj).2) (he 0 (by omega)).1
    refine ⟨⟨hn3, hen, he_inj, fun j hj => ?_⟩, ?_⟩
    · rw [hline j hj]
      exact neg_ne_zero.mpr (mul_ne_zero (he j hj).2 (by
        by_cases hj1 : j + 1 < n
        · exact (he (j + 1) hj1).1
        · have hjn : j + 1 = n := by omega
          have h1 : e (j + 1) = e 0 := by rw [hjn]; exact hen
          have h2 : v (j + 1) = v 0 := by rw [hjn]; exact hvn
          rw [h1, h2]
          exact (he 0 (by omega)).1))
    · unfold sgProd
      rw [Finset.prod_congr rfl (fun j hj => hline j (Finset.mem_range.mp hj))]
      rw [Finset.prod_neg]
      have hreindex : (∏ j ∈ Finset.range n,
            H (v (j + 1)) (e j) * H (v (j + 1)) (e (j + 1))) =
          ∏ j ∈ Finset.range n, H (v j) (e j) * H (v (j + 1)) (e j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have hshift : (∏ j ∈ Finset.range n, H (v (j + 1)) (e (j + 1))) =
            ∏ j ∈ Finset.range n, H (v j) (e j) := by
          have h1 := Finset.prod_range_succ' (fun j => H (v j) (e j)) n
          have h2 := Finset.prod_range_succ (fun j => H (v j) (e j)) n
          rw [hen, hvn] at h2
          exact mul_right_cancel₀ (he 0 (by omega)).1 (h1.symm.trans h2)
        rw [hshift, mul_comm]
      rw [hreindex]
      have hpair : ∀ j ∈ Finset.range n,
          H (v j) (e j) * H (v (j + 1)) (e j) = -A (v j) (v (j + 1)) := by
        intro j hj
        exact (hinc.2.2.2 (v j) (v (j + 1)) (hvv j (Finset.mem_range.mp hj))).2
          (e j) (he j (Finset.mem_range.mp hj)).1 (he j (Finset.mem_range.mp hj)).2
      rw [Finset.prod_congr rfl hpair, Finset.prod_neg]
      have hcard : (Finset.range n).card = n := Finset.card_range n
      rw [hcard]
      have hsign : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
        rw [← pow_add]
        exact Even.neg_one_pow ⟨n, by ring⟩
      calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * ∏ j ∈ Finset.range n, A (v j) (v (j + 1)))
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            ∏ j ∈ Finset.range n, A (v j) (v (j + 1)) := by ring
        _ = ∏ j ∈ Finset.range n, A (v j) (v (j + 1)) := by rw [hsign, one_mul]
  · intro i e f g hef hfg hge he hf hg
    rw [s9377_line_entry hinc hef he hf, s9377_line_entry hinc hfg hf hg,
      s9377_line_entry hinc hge hg he]
    have h1 : H i e * H i e = 1 := by
      rcases hinc.2.1 i e with h | h | h
      · exact absurd h he
      · simp [h]
      · simp [h]
    have h2 : H i f * H i f = 1 := by
      rcases hinc.2.1 i f with h | h | h
      · exact absurd h hf
      · simp [h]
      · simp [h]
    have h3 : H i g * H i g = 1 := by
      rcases hinc.2.1 i g with h | h | h
      · exact absurd h hg
      · simp [h]
      · simp [h]
    have : (-(H i e * H i f)) * (-(H i f * H i g)) * (-(H i g * H i e)) =
        -((H i e * H i e) * (H i f * H i f) * (H i g * H i g)) := by ring
    rw [this, h1, h2, h3]
    norm_num

end Sub.S11557
