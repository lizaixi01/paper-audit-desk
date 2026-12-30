import Mathlib
import Audit.A3591

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11332

open Matrix Finset Polynomial Audit.A3591
open scoped Matrix Kronecker Classical

-- Work with characteristic polynomials throughout, retaining all multiplicities.
lemma tensorDetEval {J : Type} [Fintype J] [DecidableEq J]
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

lemma tensorRootsPow {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} {z : J → ℂ} (h : rdRoots A z) (n : ℕ) :
    rdRoots (A ^ n) (fun j => z j ^ n) := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly, eval_prod]
  have he := tensorDetEval h (C t - X ^ n)
  simp only [map_sub, aeval_C, map_pow, aeval_X, eval_sub, eval_C, eval_pow, eval_X] at he ⊢
  exact he

lemma tensorTracePow {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} {z : J → ℂ} (h : rdRoots A z) (n : ℕ) :
    (A ^ n).trace = ∑ j, z j ^ n := by
  have hp := tensorRootsPow h n
  unfold rdRoots at hp
  rw [Matrix.trace_eq_sum_roots_charpoly, hp]
  have hr := Polynomial.roots_multiset_prod_X_sub_C
    ((Finset.univ : Finset J).val.map fun j => z j ^ n)
  rw [Multiset.map_map] at hr
  exact congrArg Multiset.sum hr

lemma tensorEnum (J : Type) [Fintype J] [DecidableEq J] (A : Matrix J J ℂ) :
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
lemma tensorFactorUnique {J : Type} [Fintype J] {w z : J → ℂ}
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

lemma tensorRootsOfTracePow {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} {z : J → ℂ}
    (h : ∀ n : ℕ, (A ^ n).trace = ∑ j, z j ^ n) : rdRoots A z := by
  obtain ⟨w, hw⟩ := tensorEnum J A
  exact Eq.trans hw (tensorFactorUnique (fun n => (tensorTracePow hw n).symm.trans (h n)))

-- Mixed moments of a sum follow from the multiplication law and the
-- traces of individual terms. No eigenbasis is required.
lemma tensorSumRoots {J K F : Type} [Fintype J] [DecidableEq J] [Add K] [Fintype F]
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

  apply tensorRootsOfTracePow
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
theorem prove_claim_7 : Audit.A3591.claim_7 := by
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
    rw [Matrix.trace_kronecker, tensorTracePow hz, tensorTracePow hw, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  constructor
  · simpa [T, v] using tensorSumRoots T v hT hv ht (fun _ : Unit => (1, 1))
  · simpa [T, v, Fintype.sum_bool] using tensorSumRoots T v hT hv ht
      (fun b : Bool => if b then (1, 0) else (0, 1))

-- [REPAIR] In Lemma 2.8, the factors 1 to ν form a nonempty finite family.
-- As in Lemma 2.7, a factor of order zero gives an empty spectrum for the
-- full product. The frozen statement includes q = 0. Then the matrix sum
-- is zero and each index tuple contributes the empty scalar sum, also zero.
-- All spectra are over ℂ with multiplicity. Commuting matrices need not
-- be simultaneously diagonalizable, so we use their mixed traces instead.
theorem prove_claim_8 : Audit.A3591.claim_8 := by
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
    simp_rw [fun i => tensorTracePow (hz i) (k i)]
    exact Fintype.prod_sum (fun i (x : X i) => z i x ^ k i)
  constructor
  · intro k
    simpa only [Fintype.sum_unique] using tensorSumRoots (rdMon M) v hT hv ht (fun _ : Unit => k)
  · intro q p
    exact tensorSumRoots (rdMon M) v hT hv ht p

end Sub.S11332
