import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6051

open Polynomial
open scoped BigOperators

def frsTrivariateWeightedDegree {K : Type} [Field K]
    (Q : MvPolynomial (Fin 3) K) (k D : ℕ) : Prop :=
  ∀ m ∈ Q.support, m 0 + k * m 1 + k * m 2 ≤ D

noncomputable def frsTrivariateShift {K : Type} [Field K]
    (v : Fin 3 → K) (Q : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
  MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) Q

def frsTrivariateMultiplicity {K : Type} [Field K]
    (v : Fin 3 → K) (Q : MvPolynomial (Fin 3) K) (r : ℕ) : Prop :=
  ∀ m ∈ (frsTrivariateShift v Q).support, r ≤ m 0 + m 1 + m 2

noncomputable def frsTrivariateMatches {K : Type} [Field K]
    (points : Finset (Fin 3 → K)) (f g : K[X]) : Finset (Fin 3 → K) := by
  classical
  exact points.filter (fun v => f.eval (v 0) = v 1 ∧ g.eval (v 0) = v 2)

noncomputable def frsTrivariateSubstitute {K : Type} [Field K]
    (Q : MvPolynomial (Fin 3) K) (f g : K[X]) : K[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![X, f, g] Q

def claim_11 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (points : Finset (Fin 3 → K))
    (Q : MvPolynomial (Fin 3) K) (f g : K[X]) (k D r t : ℕ),
    Q ≠ 0 → 1 ≤ r → frsTrivariateWeightedDegree Q k D →
    (∀ v ∈ points, frsTrivariateMultiplicity v Q r) →
    f.natDegree ≤ k → g.natDegree ≤ k →
    t ≤ (frsTrivariateMatches points f g).card → D < r * t →
    frsTrivariateSubstitute Q f g = 0

theorem frs_fin3_eval_monomial {K : Type} [Field K] (v : Fin 3 → K[X])
    (m : Fin 3 →₀ ℕ) (a : K) :
    MvPolynomial.eval₂Hom Polynomial.C v (MvPolynomial.monomial m a) =
      C a * (v 0 ^ m 0 * v 1 ^ m 1 * v 2 ^ m 2) := by
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype m (fun i k => v i ^ k) (by simp)]
  simp only [Fin.prod_univ_three, mul_assoc]

theorem frs_trivariate_substitute_degree {K : Type} [Field K]
    {Q : MvPolynomial (Fin 3) K} {f g : K[X]} {k D : ℕ}
    (hQ : frsTrivariateWeightedDegree Q k D) (hf : f.natDegree ≤ k) (hg : g.natDegree ≤ k) :
    (frsTrivariateSubstitute Q f g).natDegree ≤ D := by
  classical
  unfold frsTrivariateSubstitute
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [frs_fin3_eval_monomial]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  calc
    _ ≤ ((X : K[X]) ^ m 0 * f ^ m 1).natDegree + (g ^ m 2).natDegree := natDegree_mul_le
    _ ≤ m 0 + k * m 1 + k * m 2 := by
      refine Nat.add_le_add (natDegree_mul_le.trans ?_) ?_
      · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_pow]
        exact Nat.add_le_add_left (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (m 1) hf) _
      · rw [Polynomial.natDegree_pow]
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left (m 2) hg
    _ ≤ D := hQ m hm

theorem frs_trivariate_substitute_root {K : Type} [Field K]
    {v : Fin 3 → K} {Q : MvPolynomial (Fin 3) K} {f g : K[X]} {r : ℕ}
    (hQ : frsTrivariateMultiplicity v Q r) (hf : f.eval (v 0) = v 1) (hg : g.eval (v 0) = v 2) :
    (X - C (v 0)) ^ r ∣ frsTrivariateSubstitute Q f g := by
  classical
  let U : Fin 3 → K[X] := ![X - C (v 0), f - C (v 1), g - C (v 2)]
  let S := frsTrivariateShift v Q
  have hEval : MvPolynomial.eval₂Hom Polynomial.C U S = frsTrivariateSubstitute Q f g := by
    unfold S frsTrivariateShift frsTrivariateSubstitute
    rw [MvPolynomial.eval₂Hom_bind₁]
    have he : (fun i => MvPolynomial.eval₂Hom Polynomial.C U
        (MvPolynomial.X i + MvPolynomial.C (v i))) = ![X, f, g] := by
      funext i
      fin_cases i <;> simp [U]
    rw [he]
  have hdiv (i : Fin 3) : X - C (v 0) ∣ U i := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    fin_cases i <;> simp [U, hf, hg]
  rw [← hEval]
  conv_rhs => rw [S.as_sum]
  rw [map_sum]
  apply Finset.dvd_sum
  intro m hm
  rw [frs_fin3_eval_monomial]
  apply dvd_mul_of_dvd_right
  have hm' : r ≤ m 0 + m 1 + m 2 := hQ m hm
  refine (pow_dvd_pow _ hm').trans ?_
  rw [pow_add, pow_add]
  exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (hdiv 0) _) (pow_dvd_pow_of_dvd (hdiv 1) _))
    (pow_dvd_pow_of_dvd (hdiv 2) _)

theorem prove_claim_11 : claim_11 := by
  classical
  intro K instField instFinite points Q f g k D r t _ hr hQ hmul hf hg hcard hstrict
  let S := frsTrivariateMatches points f g
  let R := frsTrivariateSubstitute Q f g
  have hp (x : Fin 3 → K) (hx : x ∈ S) : x ∈ points ∧ f.eval (x 0) = x 1 ∧ g.eval (x 0) = x 2 :=
    Finset.mem_filter.mp hx
  have hinj : Set.InjOn (fun x : Fin 3 → K => x 0) (S : Set (Fin 3 → K)) := by
    intro x hx y hy hxy
    have hx' := hp x hx
    have hy' := hp y hy
    funext i
    fin_cases i
    · exact hxy
    · exact hx'.2.1.symm.trans ((congrArg f.eval hxy).trans hy'.2.1)
    · exact hx'.2.2.symm.trans ((congrArg g.eval hxy).trans hy'.2.2)
  let U (v : Fin 3 → K) := (X - C (v 0)) ^ r
  have hcop : Set.Pairwise (S : Set (Fin 3 → K)) (fun v w => IsCoprime (U v) (U w)) := by
    intro v hv w hw hneq
    have hab : v 0 ≠ w 0 := fun h => hneq (hinj hv hw h)
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hab).isUnit).pow
  have hdvd : ∏ x ∈ S, U x ∣ R :=
    Finset.prod_dvd_of_coprime hcop fun x hx =>
      frs_trivariate_substitute_root (hmul x (hp x hx).1) (hp x hx).2.1 (hp x hx).2.2
  have hdeg : (∏ x ∈ S, U x).natDegree = r * S.card := by
    rw [Polynomial.natDegree_prod_of_monic S U (fun x _ => (monic_X_sub_C (x 0)).pow r)]
    simp [U, Polynomial.natDegree_pow, Nat.mul_comm]
  by_contra hR
  have dle := Polynomial.natDegree_le_of_dvd hdvd hR
  rw [hdeg] at dle
  have hd := frs_trivariate_substitute_degree hQ hf hg
  exact (not_le_of_gt hstrict) ((Nat.mul_le_mul_left r hcard).trans (dle.trans hd))

def frsBlockCount (K : Type) [Fintype K] (m : ℕ) : ℕ :=
  (Fintype.card K - 1) / m

def frsBlockAgree {K : Type} [Field K] [DecidableEq K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) (f : K[X]) : Finset (Fin N) :=
  Finset.univ.filter fun j => ∀ l : Fin m, f.eval (γ ^ (j.val * m + l.val)) = z j l

def frsPairStart {N m : ℕ} (i : Fin N × Fin (m-1)) : ℕ :=
  i.1.val * m + i.2.val

def frsInterpolationPair {K : Type} [Field K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) (i : Fin N × Fin (m-1)) : Fin 3 → K :=
  ![γ ^ frsPairStart i, z i.1 ⟨i.2.val, by have := i.2.isLt; omega⟩,
    z i.1 ⟨i.2.val+1, by have := i.2.isLt; omega⟩]

def frsCorrectPairs {K : Type} [Field K] [DecidableEq K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) (f : K[X]) : Finset (Fin N × Fin (m-1)) :=
  Finset.univ.filter fun i =>
    f.eval (γ ^ frsPairStart i) = z i.1 ⟨i.2.val, by have := i.2.isLt; omega⟩ ∧
    f.eval (γ ^ (frsPairStart i + 1)) = z i.1 ⟨i.2.val+1, by have := i.2.isLt; omega⟩

def claim_13 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (m t : ℕ) (γ : K),
    ∀ (z : Fin (frsBlockCount K m) → Fin m → K) (f : K[X]),
      0 < m → orderOf γ = Fintype.card K - 1 →
      t ≤ (frsBlockAgree γ z f).card → t * (m-1) ≤ (frsCorrectPairs γ z f).card

theorem prove_claim_13 : claim_13 := by
  intro K _ _ _ m t γ z f _ _ ht
  let good := frsBlockAgree γ z f
  have hs : good ×ˢ (Finset.univ : Finset (Fin (m-1))) ⊆ frsCorrectPairs γ z f := by
    intro i hi
    have hj : i.1 ∈ good := (Finset.mem_product.mp hi).1
    have h : ∀ l : Fin m, f.eval (γ ^ (i.1.val * m + l.val)) = z i.1 l :=
      (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simpa [frsPairStart] using h ⟨i.2.val, by have := i.2.isLt; omega⟩
    · simpa [frsPairStart, Nat.add_assoc] using h ⟨i.2.val+1, by have := i.2.isLt; omega⟩
  have h := Finset.card_le_card hs
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
  exact (Nat.mul_le_mul_right _ ht).trans h

lemma frsGridStart_injective {N m d : ℕ} (hd : d ≤ m) :
    Function.Injective (fun i : Fin N × Fin d => i.1.val * m + i.2.val) := by
  intro i j he
  change i.1.val * m + i.2.val = j.1.val * m + j.2.val at he
  have hi := i.2.isLt
  have hj := j.2.isLt
  have h1 : i.1.val = j.1.val := by
    rcases lt_trichotomy i.1.val j.1.val with h | h | h
    · have hmul := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hmul
      omega
    · exact h
    · have hmul := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hmul
      omega
  have h2 : i.2.val = j.2.val := by
    rw [h1] at he
    exact Nat.add_left_cancel he
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

lemma frsPairStart_injective {N m : ℕ} : Function.Injective (@frsPairStart N m) :=
  frsGridStart_injective (Nat.sub_le m 1)

lemma frsInterpolationPair_injective {K : Type} [Field K] [Fintype K] {m : ℕ}
    (γ : K) (z : Fin (frsBlockCount K m) → Fin m → K)
    (hγ : orderOf γ = Fintype.card K - 1) :
    Function.Injective (frsInterpolationPair γ z) := by
  intro i j hij
  have hbound (l : Fin (frsBlockCount K m) × Fin (m - 1)) : frsPairStart l < orderOf γ := by
    have hm : l.2.val < m := by have := l.2.isLt; omega
    have hstep := Nat.mul_le_mul_right m (Nat.succ_le_of_lt l.1.isLt)
    have hn : frsBlockCount K m * m ≤ Fintype.card K - 1 :=
      Nat.div_mul_le_self _ _
    rw [hγ]
    calc
      frsPairStart l < (l.1.val+1)*m := by
        unfold frsPairStart
        rw [Nat.add_mul,Nat.one_mul]
        omega
      _ ≤ _ := hstep.trans hn
  apply frsPairStart_injective
  apply pow_injOn_Iio_orderOf (hbound i) (hbound j)
  exact congrFun hij 0

noncomputable def frsScaleArgument {K : Type} [Field K] (f : K[X]) (γ : K) : K[X] :=
  f.comp (C γ * X)

lemma frsTrivariateMatches_mem {K : Type} [Field K] (points : Finset (Fin 3 → K))
    (f g : K[X]) (p : Fin 3 → K) :
    p ∈ frsTrivariateMatches points f g ↔ p ∈ points ∧ f.eval (p 0) = p 1 ∧ g.eval (p 0) = p 2 := by
  classical
  unfold frsTrivariateMatches
  exact Finset.mem_filter

def claim_14 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (m k D r t : ℕ) (γ : K)
      (z : Fin (frsBlockCount K m) → Fin m → K) (Q : MvPolynomial (Fin 3) K) (f : K[X]),
    1 < m → orderOf γ = Fintype.card K - 1 → 1 ≤ r →
    Q ≠ 0 → frsTrivariateWeightedDegree Q k D →
    (∀ i, frsTrivariateMultiplicity (frsInterpolationPair γ z i) Q r) →
    f.natDegree ≤ k → t ≤ (frsBlockAgree γ z f).card → D < (m-1)*r*t →
    frsTrivariateSubstitute Q f (frsScaleArgument f γ) = 0

theorem prove_claim_14 : claim_14 := by
  classical
  intro K _ _ _ m k D r t γ z Q f hm hγ hr hNZ hd hmul hf hagree ht
  let g := frsScaleArgument f γ
  let points := Finset.univ.image (frsInterpolationPair γ z)
  have hg : g.natDegree ≤ k := by
    apply natDegree_comp_le.trans
    have hdeg : (C γ * X : K[X]).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le γ 1
    exact (Nat.mul_le_mul hf hdeg).trans (by simp)
  have hmp : ∀ p ∈ points, frsTrivariateMultiplicity p Q r := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hmul i
  let good := frsCorrectPairs γ z f
  have hsub : good.image (frsInterpolationPair γ z) ⊆ frsTrivariateMatches points f g := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have h := (Finset.mem_filter.mp hi).2
    apply (frsTrivariateMatches_mem points f g _).mpr
    refine ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩, h.1, ?_⟩
    change g.eval (γ ^ frsPairStart i) = _
    rw [show g = f.comp (C γ * X) from rfl, eval_comp, eval_mul, eval_C, eval_X, ← pow_succ']
    exact h.2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (frsInterpolationPair_injective γ z hγ)] at hc
  have hpairs : t * (m-1) ≤ good.card :=
    prove_claim_13 K m t γ z f (by omega) hγ hagree
  refine prove_claim_11 K points Q f g k D r (t*(m-1)) hNZ hr hd hmp hf hg (hpairs.trans hc) ?_
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ht

def frsWord {K : Type} [Field K] (γ : K) (f : K[X]) (N m : ℕ) :
    Fin N → Fin m → K :=
  fun j l => f.eval (γ ^ (j.val * m + l.val))

def frsHammingDistance {K : Type} [DecidableEq K] {N m : ℕ}
    (x y : Fin N → Fin m → K) : ℕ :=
  (Finset.univ.filter fun j => x j ≠ y j).card

lemma frsGridPower_injective {K : Type} [Field K] [Fintype K] {N m : ℕ}
    (γ : K) (hγ : orderOf γ = Fintype.card K - 1) (hn : N*m ≤ Fintype.card K-1) :
    Function.Injective (fun i : Fin N × Fin m => γ ^ (i.1.val*m + i.2.val)) := by
  intro i j hij
  have hb (a : Fin N × Fin m) : a.1.val*m + a.2.val < orderOf γ := by
    rw [hγ]
    calc
      _ < (a.1.val+1)*m := by
        rw [Nat.add_mul, Nat.one_mul]
        have := a.2.isLt
        omega
      _ ≤ _ := (Nat.mul_le_mul_right m (Nat.succ_le_of_lt a.1.isLt)).trans hn
  exact frsGridStart_injective (le_refl m) (pow_injOn_Iio_orderOf (hb i) (hb j) hij)

lemma frsCoincidingBlocks_le {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {N m k : ℕ} (γ : K) (hγ : orderOf γ = Fintype.card K - 1)
    (hn : N*m ≤ Fintype.card K-1) {f g : K[X]}
    (hne : f ≠ g) (hf : f.natDegree ≤ k) (hg : g.natDegree ≤ k) :
    (frsBlockAgree γ (frsWord γ g N m) f).card * m ≤ k := by
  classical
  let S := frsBlockAgree γ (frsWord γ g N m) f ×ˢ (Finset.univ : Finset (Fin m))
  let α (i : Fin N × Fin m) := γ ^ (i.1.val*m+i.2.val)
  have hdiff : f-g ≠ 0 := sub_ne_zero.mpr hne
  have hroots : S.image α ⊆ (f-g).roots.toFinset := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have hblock := (Finset.mem_product.mp hi).1
    have hagree : ∀ l : Fin m, f.eval (γ ^ (i.1.val*m+l.val)) = g.eval (γ ^ (i.1.val*m+l.val)) :=
      (Finset.mem_filter.mp hblock).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff, Polynomial.IsRoot,
      Polynomial.eval_sub]
    exact sub_eq_zero.mpr (hagree i.2)
  have h := (Finset.card_le_card hroots).trans (Multiset.toFinset_card_le (f-g).roots)
  rw [Finset.card_image_of_injective _ (frsGridPower_injective γ hγ hn)] at h
  unfold S at h
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
  exact h.trans ((Polynomial.card_roots' _).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le hf hg)))

def claim_5 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (γ : K) (m k : ℕ),
    let N := frsBlockCount K m
    0 < m → orderOf γ = Fintype.card K - 1 → k < N*m →
    (∀ f g : K[X], f ≠ g → f.natDegree ≤ k → g.natDegree ≤ k →
      N - k/m ≤ frsHammingDistance (frsWord γ f N m) (frsWord γ g N m)) ∧
    (∃ f g : K[X], f ≠ g ∧ f.natDegree ≤ k ∧ g.natDegree ≤ k ∧
      frsHammingDistance (frsWord γ f N m) (frsWord γ g N m) = N - k/m)

lemma frsHammingDistance_eq {K : Type} [Field K] [DecidableEq K] {N m : ℕ}
    (γ : K) (f g : K[X]) :
    frsHammingDistance (frsWord γ f N m) (frsWord γ g N m) =
      N - (frsBlockAgree γ (frsWord γ g N m) f).card := by
  classical
  let matchBlocks := frsBlockAgree γ (frsWord γ g N m) f
  have hsub : matchBlocks ⊆ Finset.univ := Finset.subset_univ _
  change (Finset.univ.filter fun j => frsWord γ f N m j ≠ frsWord γ g N m j).card =
    N - matchBlocks.card
  calc
    _ = (Finset.univ \ matchBlocks).card := by
      congr 1
      ext j
      rw [Finset.mem_filter, Finset.mem_sdiff]
      have hm : j ∈ matchBlocks ↔ ∀ l : Fin m,
          (frsWord γ f N m) j l = (frsWord γ g N m) j l := by
        constructor
        · intro h
          exact (Finset.mem_filter.mp h).2
        · intro h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [hm]
      exact and_congr_right fun _ => not_congr ⟨congrFun, funext⟩
    _ = _ := by rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]

theorem prove_claim_5 : claim_5 := by
  classical
  intro K _ _ _ γ m k
  dsimp only
  intro hm hγ hk
  let N := frsBlockCount K m
  have hn : N*m ≤ Fintype.card K-1 := Nat.div_mul_le_self _ _
  have hlower (f g : K[X]) (hne : f ≠ g) (hf : f.natDegree ≤ k) (hg : g.natDegree ≤ k) :
      N - k/m ≤ frsHammingDistance (frsWord γ f N m) (frsWord γ g N m) := by
    have hc := frsCoincidingBlocks_le γ hγ hn hne hf hg
    rw [frsHammingDistance_eq]
    exact Nat.sub_le_sub_left ((Nat.le_div_iff_mul_le hm).mpr hc) _
  refine ⟨hlower, ?_⟩
  let a := k/m
  have han : a ≤ N := ((Nat.div_lt_iff_lt_mul hm).mpr hk).le
  let g : K[X] := ∏ i ∈ Finset.range (a*m), (X - C (γ^i))
  have hmonic : g.Monic := monic_prod_X_sub_C _ _
  have hgk : g.natDegree ≤ k := by
    unfold g
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    change (∑ i ∈ Finset.range (a*m), ((X : K[X]) - C (γ^i)).natDegree) ≤ k
    simp_rw [Polynomial.natDegree_X_sub_C]
    simpa [a] using Nat.div_mul_le_self k m
  have hc : a ≤ (frsBlockAgree γ (frsWord γ g N m) (0 : K[X])).card := by
    let leading := (Finset.univ : Finset (Fin a)).image (Fin.castLE han)
    have hsub : leading ⊆ frsBlockAgree γ (frsWord γ g N m) (0 : K[X]) := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro l
      symm
      change g.eval (γ ^ (i.val*m+l.val)) = (0 : K[X]).eval _
      rw [Polynomial.eval_zero]
      dsimp only [g]
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero
      · apply Finset.mem_range.mpr
        have hlt := l.isLt
        have hmul := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at hmul
        change i.val * m + l.val < a*m
        omega
      · simp
    have h := Finset.card_le_card hsub
    have hinj : Function.Injective (Fin.castLE han) :=
      fun i j hij => Fin.ext (congrArg (fun x : Fin N => x.val) hij)
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h
  have hne : (0 : K[X]) ≠ g := hmonic.ne_zero.symm
  refine ⟨0,g,hne,by simp,hgk,le_antisymm ?_ (hlower _ _ hne (by simp) hgk)⟩
  rw [frsHammingDistance_eq]
  exact Nat.sub_le_sub_left hc N

def frsTriExponents (k D : ℕ) :=
  {p : ℕ × ℕ × ℕ // p.1 + k * p.2.1 + k * p.2.2 ≤ D}

def frsGroupTriExponents (k D : ℕ) (hk : 0 < k) :
    frsTriExponents k D ≃
      Σ b : Fin (D/k+1), Fin (b.val+1) × Fin (D-k*b.val+1) where
  toFun p := by
    let b := p.val.2.1 + p.val.2.2
    have hs : p.val.1 + k*b ≤ D := by
      simpa [b, Nat.mul_add, Nat.add_assoc] using p.property
    have hb : b ≤ D/k := (Nat.le_div_iff_mul_le hk).2 (by
      have h : k*b ≤ D := by omega
      simpa [Nat.mul_comm] using h)
    have hx : p.val.1 < D-k*b+1 := by omega
    exact ⟨⟨b,by omega⟩, ⟨p.val.2.1,by dsimp [b]; omega⟩, ⟨p.val.1,hx⟩⟩
  invFun p := by
    have hb : p.1.val ≤ D/k := by have := p.1.isLt; omega
    have hkD : k*p.1.val ≤ D := by
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hk).mp hb
    have hj : p.2.1.val ≤ p.1.val := by have := p.2.1.isLt; omega
    refine ⟨(p.2.2.val,p.2.1.val,p.1.val-p.2.1.val), ?_⟩
    change p.2.2.val + k*p.2.1.val + k*(p.1.val-p.2.1.val) ≤ D
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hj]
    have := p.2.2.isLt
    omega
  left_inv p := by
    apply Subtype.ext
    change (p.val.1, p.val.2.1, p.val.2.1 + p.val.2.2 - p.val.2.1) = p.val
    simp
  right_inv p := by
    obtain ⟨b,u,v⟩ := p
    have hu : u.val ≤ b.val := by have := u.isLt; omega
    have hb : u.val + (b.val-u.val) = b.val := Nat.add_sub_cancel' hu
    apply Sigma.ext
    · apply Fin.ext
      exact hb
    · have hfin {x y : Fin (D/k+1)} (h : x = y)
          (l : Fin (x.val+1) × Fin (D-k*x.val+1))
          (r : Fin (y.val+1) × Fin (D-k*y.val+1))
          (h₁ : l.1.val = r.1.val) (h₂ : l.2.val = r.2.val) : HEq l r := by
        subst y
        exact heq_of_eq (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
      exact hfin (Fin.ext hb) _ _ rfl rfl

lemma frsTriChooseTwo (a : ℕ) :
    ∑ i ∈ Finset.range (a+1), (i+1) = (a+2).choose 2 := by
  simpa using Nat.sum_range_add_choose a 1

lemma frsTriCountSum (a k u : ℕ) :
    ∑ i ∈ Finset.range (a+1), (i+1)*(k*(a-i)+u+1) =
      k*(a+2).choose 3 + (u+1)*(a+2).choose 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    have he : ∑ i ∈ Finset.range (a+1), (i+1)*(k*(a+1-i)+u+1) =
        (∑ i ∈ Finset.range (a+1), (i+1)*(k*(a-i)+u+1)) +
          k*(a+2).choose 2 := by
      rw [← frsTriChooseTwo, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have h : i ≤ a := by simpa using Finset.mem_range_succ_iff.mp hi
      rw [show a+1-i = (a-i)+1 by omega]
      ring
    rw [he, ih]
    simp only [Nat.sub_self, mul_zero, zero_add]
    rw [show a.succ+2 = (a+2)+1 by omega,
      Nat.choose_succ_succ (a+2) 2, Nat.choose_succ_succ (a+2) 1, Nat.choose_one_right]
    ring

def claim_24 : Prop :=
  ∀ k D : ℕ, 0 < k →
    let a := D/k
    Nat.card (frsTriExponents k D) = k*(a+2).choose 3 + (D-a*k+1)*(a+2).choose 2

theorem prove_claim_24 : claim_24 := by
  intro k D hk
  let a := D/k
  let u := D % k
  change Nat.card (frsTriExponents k D) = k*(a+2).choose 3 + (D-a*k+1)*(a+2).choose 2
  have hD : D = k*a+u := (Nat.div_add_mod D k).symm
  have hr : D-a*k = u := by rw [Nat.mul_comm a k]; omega
  rw [hr, Nat.card_congr (frsGroupTriExponents k D hk), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  change (∑ b : Fin (a+1), (b.val+1)*(D-k*b.val+1)) = _
  rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => (b+1)*(D-k*b+1)), ← frsTriCountSum]
  apply Finset.sum_congr rfl
  intro i hi
  have hia := Finset.mem_range_succ_iff.mp hi
  have hsub : D-k*i = k*(a-i)+u := by
    have h : k*i+k*(a-i) = k*a := by rw [← Nat.mul_add, Nat.add_sub_cancel' hia]
    omega
  rw [hsub]

noncomputable def frsListRecoveryAlphabetExponent (ℓ : ℕ) (R ε : ℝ) : ℝ :=
  Real.log (ℓ : ℝ) / (ε ^ 2 * (1-R))

-- The alphabet-size and rate conclusion of Theorem 5.1 for its folded RS family.
-- The recovery algorithm is an additional requirement on that same family.
def claim_51_alphabet : Prop :=
  ∀ (ℓ p : ℕ) (R ε : ℝ), 1 ≤ ℓ → p.Prime → 0 < R → R < 1 → 0 < ε →
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ B : ℕ, ∃ (e m k N : ℕ),
        let q := p^e
        0 < e ∧ 0 < m ∧ N₀ ≤ N ∧ B ≤ N ∧ N = (q-1)/m ∧ k < N*m ∧
        R ≤ ((k+1 : ℕ) : ℝ) / ((N*m : ℕ) : ℝ) ∧
        ((q^m : ℕ) : ℝ) ≤ ((N : ℝ) / ε^2) ^ (C * frsListRecoveryAlphabetExponent ℓ R ε)

theorem refute_claim_51_alphabet : ¬ claim_51_alphabet := by
  intro h
  obtain ⟨C,N₀,_,hfamily⟩ := h 1 2 (1/2) (1/4) (by decide) Nat.prime_two
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e,m,k,N,he,hm,hN₀,hN,hlen,hk,hR,hA⟩ := hfamily 1
  have hq : 1 < (2:ℕ)^e := one_lt_pow₀ (by decide) (Nat.ne_of_gt he)
  have halphabet : 1 < ((2:ℕ)^e)^m := one_lt_pow₀ hq (Nat.ne_of_gt hm)
  have hbound : ((2:ℕ)^e)^m ≤ 1 := by
    simp [frsListRecoveryAlphabetExponent] at hA
    exact_mod_cast hA
  exact halphabet.not_ge hbound

lemma frsUnweightedCount (D : ℕ) :
    Nat.card (frsTriExponents 1 D) = (D+3).choose 3 := by
  have h := prove_claim_24 1 D (by decide)
  simpa [Nat.choose_succ_succ (D+2) 2, Nat.add_comm] using h

lemma frsWeightedCountLower (k D : ℕ) (hk : 0 < k) :
    (D+3).choose 3 ≤ Nat.card (frsTriExponents k D)*k*k := by
  letI : Fintype (frsTriExponents k D) := Fintype.ofEquiv _ (frsGroupTriExponents k D hk).symm
  let encode (x : frsTriExponents 1 D) : frsTriExponents k D × Fin k × Fin k :=
    (⟨(x.val.1,x.val.2.1/k,x.val.2.2/k),by
        change x.val.1 + k*(x.val.2.1/k) + k*(x.val.2.2/k) ≤ D
        have h := x.property
        simp only [one_mul] at h
        have b₁ := Nat.div_mul_le_self x.val.2.1 k
        have b₂ := Nat.div_mul_le_self x.val.2.2 k
        rw [Nat.mul_comm k (x.val.2.1/k), Nat.mul_comm k (x.val.2.2/k)]
        omega⟩,
      ⟨x.val.2.1%k,Nat.mod_lt _ hk⟩, ⟨x.val.2.2%k,Nat.mod_lt _ hk⟩)
  have hinj : Function.Injective encode := by
    intro x y h
    have h1 := congrArg (fun z : frsTriExponents k D × Fin k × Fin k => z.1.val.1) h
    have h2 := congrArg (fun z : frsTriExponents k D × Fin k × Fin k => z.1.val.2.1) h
    have h3 := congrArg (fun z : frsTriExponents k D × Fin k × Fin k => z.1.val.2.2) h
    have hm2 := congrArg (fun z : frsTriExponents k D × Fin k × Fin k => z.2.1.val) h
    have hm3 := congrArg (fun z : frsTriExponents k D × Fin k × Fin k => z.2.2.val) h
    apply Subtype.ext
    refine Prod.ext h1 (Prod.ext ?_ ?_)
    · change x.val.2.1/k = y.val.2.1/k at h2
      change x.val.2.1%k = y.val.2.1%k at hm2
      rw [← Nat.div_add_mod x.val.2.1 k, h2, hm2, Nat.div_add_mod]
    · change x.val.2.2/k = y.val.2.2/k at h3
      change x.val.2.2%k = y.val.2.2%k at hm3
      rw [← Nat.div_add_mod x.val.2.2 k, h3, hm3, Nat.div_add_mod]
  simpa only [frsUnweightedCount, Nat.card_prod, Nat.card_fin, Nat.mul_assoc] using
    Nat.card_le_card_of_injective encode hinj

noncomputable def frsExponent {k D : ℕ} (p : frsTriExponents k D) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![p.val.1,p.val.2.1,p.val.2.2]

lemma frsExponent_injective (k D : ℕ) : Function.Injective (@frsExponent k D) := by
  intro a b h
  apply Subtype.ext
  exact Prod.ext (congrFun (congrArg DFunLike.coe h) 0)
    (Prod.ext (congrFun (congrArg DFunLike.coe h) 1)
      (congrFun (congrArg DFunLike.coe h) 2))

def claim_trivariate_existence : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (points : Finset (Fin 3 → K)) (k D r : ℕ),
    0 < k → 1 ≤ r → 6*k^2*points.card*(r+2).choose 3 < D^3 →
    ∃ Q : MvPolynomial (Fin 3) K, Q ≠ 0 ∧ frsTrivariateWeightedDegree Q k D ∧
      ∀ v ∈ points, frsTrivariateMultiplicity v Q r

theorem prove_claim_trivariate_existence : claim_trivariate_existence := by
  classical
  intro K _ _ points k D r hk hr hb
  let A := frsTriExponents k D
  let B := frsTriExponents 1 (r-1)
  letI : Fintype A := Fintype.ofEquiv _ (frsGroupTriExponents k D hk).symm
  letI : Fintype B := Fintype.ofEquiv _ (frsGroupTriExponents 1 (r-1) (by decide)).symm
  have hB : Fintype.card B = (r+2).choose 3 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (frsTriExponents 1 (r-1)) = _
    rw [frsUnweightedCount,show r-1+3 = r+2 by omega]
  have hvol : D^3 ≤ 6*(D+3).choose 3 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (D+3) 3
    simp [Nat.descFactorial, Nat.factorial] at h
    nlinarith only [h]
  have hdim : Fintype.card (points × B) < Fintype.card A := by
    have hA := frsWeightedCountLower k D hk
    change (D+3).choose 3 ≤ Nat.card A*k*k at hA
    rw [Nat.card_eq_fintype_card] at hA
    rw [Fintype.card_prod, Fintype.card_coe, hB]
    by_contra! he
    have hmul := Nat.mul_le_mul_left (6*k^2) he
    exact hb.not_ge (by nlinarith only [hmul,hA,hvol])
  let poly (a : A → K) := ∑ j : A, MvPolynomial.monomial (frsExponent j) (a j)
  have hcoeff (a : A → K) (j : A) : (poly a).coeff (frsExponent j) = a j := by
    unfold poly
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j]
    · simp [MvPolynomial.coeff_monomial]
    · intro l _ hlj
      rw [MvPolynomial.coeff_monomial, if_neg]
      exact fun h => hlj ((frsExponent_injective k D) h)
    · simp
  let T (a : A → K) (i : points × B) :=
    (frsTrivariateShift i.1 (poly a)).coeff (frsExponent i.2)
  have hnot : ¬ Function.Injective T := by
    intro h
    have hc := Fintype.card_le_of_injective T h
    simp only [Fintype.card_fun] at hc
    exact (pow_lt_pow_right₀ Fintype.one_lt_card hdim).not_ge hc
  obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hnot
  let Q := poly a-poly b
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro hz
    apply hne
    funext j
    rw [← hcoeff a j, ← hcoeff b j, sub_eq_zero.mp hz]
  · intro e he
    have heNZ := MvPolynomial.mem_support_iff.mp he
    by_contra! hbig
    have hz (a : A → K) : (poly a).coeff e = 0 := by
      unfold poly
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro hx
      subst e
      exact hbig.not_ge j.property
    exact heNZ (by
      change (MvPolynomial.lcoeff K e) (poly a-poly b) = 0
      rw [map_sub]
      simp [MvPolynomial.lcoeff, hz])
  · intro v hv e he
    by_contra! hbad
    let j : B := ⟨(e 0,e 1,e 2),by simp only [one_mul]; omega⟩
    have hej : frsExponent j = e := by
      ext i
      fin_cases i <;> rfl
    have hT := congrFun hab (⟨v,hv⟩,j)
    change (frsTrivariateShift v (poly a)).coeff (frsExponent j) =
      (frsTrivariateShift v (poly b)).coeff (frsExponent j) at hT
    rw [hej] at hT
    have heNZ := MvPolynomial.mem_support_iff.mp he
    apply heNZ
    change (MvPolynomial.lcoeff K e) (MvPolynomial.bind₁
      (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) (poly a-poly b)) = 0
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr hT

lemma frsCubeUpperExists (x : ℕ) : ∃ d : ℕ, x < d^3 := by
  refine ⟨x+1, ?_⟩
  nlinarith only [Nat.zero_le x, Nat.zero_le (x*x), Nat.zero_le (x*x*x)]

-- The least natural number whose cube exceeds x is one plus the floored cube root.
def frsStrictCubeRoot (x : ℕ) : ℕ := Nat.find (frsCubeUpperExists x)

lemma frsStrictCubeRoot_spec (x : ℕ) : x < (frsStrictCubeRoot x)^3 :=
  Nat.find_spec (frsCubeUpperExists x)

lemma frsStrictCubeRoot_le {x t : ℕ} (h : x < t^3) : frsStrictCubeRoot x ≤ t :=
  Nat.find_min' (frsCubeUpperExists x) h

lemma frsChooseMultiplicity (r : ℕ) : 6*(r+2).choose 3 = r*(r+1)*(r+2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (r+2) 3
  by_cases hr : r = 0
  · simp [hr]
  have hr₁ : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one,
    Nat.factorial_succ, Nat.factorial_zero] at h
  have h₁ : r+2-1 = r+1 := by omega
  have h₂ : r+2-2 = r := by omega
  rw [Nat.sub_zero,h₁,h₂] at h
  norm_num at h ⊢
  linear_combination -h

def frsTriWeight (N k r : ℕ) : ℕ := k^2 * N * (r+1) * (r+2)

def frsTriDegree (N m k r : ℕ) : ℕ :=
  frsStrictCubeRoot ((m-1)*r*frsTriWeight N k r)

-- Exact integer form of the floor in Theorem 3.4, after cubing and using n = Nm.
def frsTriAgreement (N m k r : ℕ) : ℕ :=
  frsStrictCubeRoot (frsTriWeight N k r / (((m-1)*r)^2)) + 1

lemma frsTriDegree_lt_agreement {N m k r : ℕ} (hm : 1 < m) (hr : 1 ≤ r) :
    frsTriDegree N m k r < (m-1)*r*frsTriAgreement N m k r := by
  let s := (m-1)*r
  let w := frsTriWeight N k r
  let b := frsStrictCubeRoot (w / (s^2))
  have hs : 0 < s := Nat.mul_pos (by omega) (by omega)
  have hb : w/s^2 < b^3 := frsStrictCubeRoot_spec _
  have hw := (Nat.div_lt_iff_lt_mul (pow_pos hs 2)).mp hb
  have hcube : s*w < (s*b)^3 := by
    calc
      s*w < s*(b^3*s^2) := Nat.mul_lt_mul_of_pos_left hw hs
      _ = _ := by ring
  have hc := frsStrictCubeRoot_le hcube
  change frsStrictCubeRoot (s*w) < s*(b+1)
  rw [Nat.mul_succ]
  omega

def frsTriInputPoints {K : Type} [Field K] [DecidableEq K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) : Finset (Fin 3 → K) :=
  Finset.univ.image (frsInterpolationPair γ z)

def frsTriAdmissible {K : Type} [Field K] [DecidableEq K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) (k r : ℕ) (Q : MvPolynomial (Fin 3) K) : Prop :=
  Q ≠ 0 ∧ frsTrivariateWeightedDegree Q k (frsTriDegree N m k r) ∧
    ∀ v ∈ frsTriInputPoints γ z, frsTrivariateMultiplicity v Q r

def frsTriOutput {K : Type} [Field K] [DecidableEq K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) (k r : ℕ) (Q : MvPolynomial (Fin 3) K) :
    Set K[X] :=
  {f | f.natDegree ≤ k ∧ frsTrivariateSubstitute Q f (frsScaleArgument f γ) = 0 ∧
    frsTriAgreement N m k r ≤ (frsBlockAgree γ z f).card}

def claim_15 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (γ : K) (m k r : ℕ),
    let N := frsBlockCount K m
    1 < m → 0 < k → k < N*m → 1 ≤ r → orderOf γ = Fintype.card K - 1 →
    ∀ z : Fin N → Fin m → K, frsTriAgreement N m k r ≤ N →
      (∃ Q, frsTriAdmissible γ z k r Q) ∧
      ∀ Q, frsTriAdmissible γ z k r Q →
        frsTriOutput γ z k r Q = {f | f.natDegree ≤ k ∧
          frsTriAgreement N m k r ≤ (frsBlockAgree γ z f).card}

theorem prove_claim_15 : claim_15 := by
  classical
  intro K _ _ _ γ m k r
  dsimp only
  intro hm hk _ hr hγ z _
  let N := frsBlockCount K m
  let points := frsTriInputPoints γ z
  have hcard : points.card = N*(m-1) := by
    change (Finset.univ.image (frsInterpolationPair γ z)).card = _
    rw [Finset.card_image_of_injective _ (frsInterpolationPair_injective γ z hγ),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let D := frsTriDegree N m k r
  have hbound : 6*k^2*points.card*(r+2).choose 3 < D^3 := by
    have hd := frsStrictCubeRoot_spec ((m-1)*r*frsTriWeight N k r)
    change (m-1)*r*frsTriWeight N k r < D^3 at hd
    rw [hcard]
    calc
      _ = k^2*N*(m-1)*(6*(r+2).choose 3) := by ring
      _ = (m-1)*r*frsTriWeight N k r := by
        rw [frsChooseMultiplicity,frsTriWeight]
        ring
      _ < _ := hd
  refine ⟨prove_claim_trivariate_existence K points k D r hk hr hbound, ?_⟩
  intro Q hQ
  ext f
  change (f.natDegree ≤ k ∧ _ ∧ _) ↔ (f.natDegree ≤ k ∧ _)
  refine ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
  refine prove_claim_14 K m k D r (frsTriAgreement N m k r) γ z Q f hm hγ hr
    hQ.1 hQ.2.1 (fun i => hQ.2.2 _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)) h.1 h.2 ?_
  exact frsTriDegree_lt_agreement hm hr

def frsFlatSymbol {K : Type} {N m : ℕ} (z : Fin N → Fin m → K) (i : Fin (N*m)) : K :=
  z i.divNat i.modNat

def frsCrossLeft {n : ℕ} (i : Fin (n-1)) : Fin n := i.castLE (Nat.sub_le n 1)

def frsCrossRight {n : ℕ} (i : Fin (n-1)) : Fin n :=
  ⟨i.val+1,by have := i.isLt; omega⟩

def frsCrossPair {K : Type} [Field K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) (i : Fin (N*m-1)) : Fin 3 → K :=
  ![γ ^ i.val, frsFlatSymbol z (frsCrossLeft i), frsFlatSymbol z (frsCrossRight i)]

abbrev frsCrossCorrect {K : Type} [Field K] [DecidableEq K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) (f : K[X]) (i : Fin (N*m-1)) : Prop :=
  f.eval (γ^i.val) = frsFlatSymbol z (frsCrossLeft i) ∧
  f.eval (γ^(i.val+1)) = frsFlatSymbol z (frsCrossRight i)

def frsCrossGood {K : Type} [Field K] [DecidableEq K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) (f : K[X]) : Finset (Fin (N*m-1)) :=
  Finset.univ.filter (frsCrossCorrect γ z f)

def claim_19 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (γ : K) (m : ℕ),
    let N := frsBlockCount K m
    0 < m → orderOf γ = Fintype.card K - 1 →
    ∀ (z : Fin N → Fin m → K) (f : K[X]),
      N*m-1 - frsHammingDistance (frsWord γ f N m) z * (m+1) ≤ (frsCrossGood γ z f).card

lemma frsCrossPairBound {K : Type} [Field K] [DecidableEq K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) (f : K[X]) (hm : 0 < m) :
    N*m-1 - frsHammingDistance (frsWord γ f N m) z * (m+1) ≤ (frsCrossGood γ z f).card := by
  let correct := frsCrossCorrect γ z f
  let bad := (Finset.univ : Finset (Fin (N*m-1))).filter fun i => ¬ correct i
  let badBlocks := (Finset.univ : Finset (Fin N)).filter fun j => frsWord γ f N m j ≠ z j
  let witness (i : Fin (N*m-1)) :=
    if f.eval (γ^i.val) = frsFlatSymbol z (frsCrossLeft i) then frsCrossRight i else frsCrossLeft i
  let assign (i : Fin (N*m-1)) : Fin N × ℕ :=
    ((witness i).divNat, i.val+1 - (witness i).divNat.val*m)
  have hw (i : Fin (N*m-1)) : (witness i).val = i.val ∨ (witness i).val = i.val+1 := by
    unfold witness
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hsum (i : Fin (N*m-1)) : (assign i).1.val*m + (assign i).2 = i.val+1 := by
    have h : (witness i).divNat.val*m ≤ (witness i).val := Nat.div_mul_le_self _ _
    have hh : (witness i).val ≤ i.val+1 := by rcases hw i with hi | hi <;> omega
    exact Nat.add_sub_cancel' (h.trans hh)
  have hi : Function.Injective assign := by
    intro i j h
    have he := congrArg (fun p : Fin N × ℕ => p.1.val*m+p.2) h
    rw [hsum,hsum] at he
    exact Fin.ext (by omega)
  have hdigit (w : Fin (N*m)) : w.divNat.val*m+w.modNat.val = w.val := by
    change w.val/m*m+w.val%m = w.val
    simpa [Nat.mul_comm] using Nat.div_add_mod w.val m
  have hs : bad.image assign ⊆ badBlocks ×ˢ Finset.range (m+1) := by
    intro p hp
    obtain ⟨i, hiBad, rfl⟩ := Finset.mem_image.mp hp
    have hfail : ¬ correct i := (Finset.mem_filter.mp hiBad).2
    have hcomponent : f.eval (γ^(witness i).val) ≠ frsFlatSymbol z (witness i) := by
      unfold witness
      split
      · rename_i hleft
        intro hright
        exact hfail ⟨hleft,hright⟩
      · rename_i hleft
        exact hleft
    apply Finset.mem_product.mpr
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro he
      have hv := congrFun he (witness i).modNat
      change f.eval (γ^((witness i).divNat.val*m+(witness i).modNat.val)) =
        frsFlatSymbol z (witness i) at hv
      rw [hdigit] at hv
      exact hcomponent hv
    · apply Finset.mem_range.mpr
      have hmod := (witness i).modNat.isLt
      have hdecomp := hdigit (witness i)
      have hass := hsum i
      change (witness i).divNat.val * m + (assign i).2 = i.val+1 at hass
      rcases hw i with h | h <;> omega
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hi, Finset.card_product, Finset.card_range] at hc
  have hcSum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (N*m-1)))) correct
  change (frsCrossGood γ z f).card + bad.card = Finset.univ.card at hcSum
  rw [Finset.card_univ, Fintype.card_fin] at hcSum
  change N*m-1 - badBlocks.card * (m+1) ≤ _
  omega

theorem prove_claim_19 : claim_19 := by
  intro K _ _ _ γ m
  dsimp only
  intro hm _ z f
  exact frsCrossPairBound γ z f hm

def frsCrossDegree (n k r : ℕ) : ℕ := frsStrictCubeRoot (k^2*(n-1)*r*(r+1)*(r+2))

-- The floor and strict error bound in Theorem 3.8 are equivalent to
-- (e+2)(m+1) ≤ n(1-ρ); clearing the positive denominators gives the cube test.
def frsCrossRadius (n m k r e : ℕ) : Prop :=
  (e+2)*(m+1) ≤ n ∧
  n*k^2*(r+1)*(r+2) ≤ (n-(e+2)*(m+1))^3 * r^2

lemma frsCrossRadius_suffices {n m k r e : ℕ} (hk : 0 < k) (hn : 0 < n) (hr : 1 ≤ r)
    (he : frsCrossRadius n m k r e) :
    frsCrossDegree n k r < r*(n-1-e*(m+1)) := by
  let margin := n-(e+2)*(m+1)
  have hA : k^2*(n-1)*r*(r+1)*(r+2) < (r*margin)^3 := by
    calc
      k^2*(n-1)*r*(r+1)*(r+2) = (n-1)*(k^2*r*(r+1)*(r+2)) := by ring
      _ < n*(k^2*r*(r+1)*(r+2)) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = r*(n*k^2*(r+1)*(r+2)) := by ring
      _ ≤ r*(margin^3*r^2) := Nat.mul_le_mul_left r he.2
      _ = _ := by ring
  have hd := frsStrictCubeRoot_le hA
  have ht : margin < n-1-e*(m+1) := by
    dsimp only [margin]
    have hh := he.1
    rw [Nat.add_mul] at hh ⊢
    omega
  exact hd.trans_lt (Nat.mul_lt_mul_of_pos_left ht (by omega))

lemma frsCrossPair_injective {K : Type} [Field K] [Fintype K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) (hγ : orderOf γ = Fintype.card K-1)
    (hn : N*m ≤ Fintype.card K-1) :
    Function.Injective (frsCrossPair γ z) := by
  intro i j hij
  apply Fin.ext
  have hbound (a : Fin (N*m-1)) : a.val < orderOf γ := by
    rw [hγ]
    exact a.isLt.trans_le ((Nat.sub_le _ _).trans hn)
  exact pow_injOn_Iio_orderOf (hbound i) (hbound j) (congrFun hij 0)

def frsCrossInputPoints {K : Type} [Field K] [DecidableEq K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) : Finset (Fin 3 → K) :=
  Finset.univ.image (frsCrossPair γ z)

def frsCrossAdmissible {K : Type} [Field K] [DecidableEq K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) (k r : ℕ) (Q : MvPolynomial (Fin 3) K) : Prop :=
  Q ≠ 0 ∧ frsTrivariateWeightedDegree Q k (frsCrossDegree (N*m) k r) ∧
    ∀ v ∈ frsCrossInputPoints γ z, frsTrivariateMultiplicity v Q r

def frsCrossOutput {K : Type} [Field K] [DecidableEq K] {N m : ℕ}
    (γ : K) (z : Fin N → Fin m → K) (k r : ℕ) (Q : MvPolynomial (Fin 3) K) :
    Set K[X] :=
  {f | f.natDegree ≤ k ∧ frsTrivariateSubstitute Q f (frsScaleArgument f γ) = 0 ∧
    frsCrossRadius (N*m) m k r (frsHammingDistance (frsWord γ f N m) z)}

def claim_20 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (γ : K) (m k r : ℕ),
    let N := frsBlockCount K m
    0 < m → 0 < k → k < N*m → 1 ≤ r → orderOf γ = Fintype.card K-1 →
    ∀ z : Fin N → Fin m → K,
      (∃ Q, frsCrossAdmissible γ z k r Q) ∧
      ∀ Q, frsCrossAdmissible γ z k r Q →
        frsCrossOutput γ z k r Q =
          {f | f.natDegree ≤ k ∧
            frsCrossRadius (N*m) m k r (frsHammingDistance (frsWord γ f N m) z)}

theorem prove_claim_20 : claim_20 := by
  classical
  intro K _ _ _ γ m k r
  dsimp only
  intro hm hk hkn hr hγ z
  let N := frsBlockCount K m
  let n := N*m
  have hn : n ≤ Fintype.card K-1 := Nat.div_mul_le_self _ _
  let points := frsCrossInputPoints γ z
  have hinj := frsCrossPair_injective γ z hγ hn
  have hcard : points.card = n-1 := by
    change (Finset.univ.image (frsCrossPair γ z)).card = _
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let D := frsCrossDegree n k r
  have hbound : 6*k^2*points.card*(r+2).choose 3 < D^3 := by
    have hd := frsStrictCubeRoot_spec (k^2*(n-1)*r*(r+1)*(r+2))
    rw [hcard]
    calc
      _ = k^2*(n-1)*(6*(r+2).choose 3) := by ring
      _ = k^2*(n-1)*r*(r+1)*(r+2) := by
        rw [frsChooseMultiplicity]
        ring
      _ < _ := hd
  refine ⟨prove_claim_trivariate_existence K points k D r hk hr hbound, ?_⟩
  intro Q hQ
  ext f
  change (f.natDegree ≤ k ∧ _ ∧ _) ↔ (f.natDegree ≤ k ∧ _)
  refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,?_,h.2⟩⟩
  let g := frsScaleArgument f γ
  have hg : g.natDegree ≤ k := by
    apply natDegree_comp_le.trans
    have hdeg : (C γ * X : K[X]).natDegree ≤ 1 :=
      by simpa using natDegree_C_mul_X_pow_le γ 1
    exact (Nat.mul_le_mul h.1 hdeg).trans (by simp)
  let good := frsCrossGood γ z f
  have hsub : good.image (frsCrossPair γ z) ⊆ frsTrivariateMatches points f g := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    have he := (Finset.mem_filter.mp hi).2
    apply (frsTrivariateMatches_mem points f g _).mpr
    refine ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,he.1,?_⟩
    change g.eval (γ^i.val) = frsFlatSymbol z (frsCrossRight i)
    rw [show g = f.comp (C γ * X) from rfl, eval_comp, eval_mul, eval_C, eval_X, ←pow_succ']
    exact he.2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hc
  let e := frsHammingDistance (frsWord γ f N m) z
  let t := n-1-e*(m+1)
  have ht : t ≤ good.card := frsCrossPairBound γ z f hm
  have hD : D < r*t := frsCrossRadius_suffices hk (by dsimp [n,N]; omega) hr h.2
  exact prove_claim_11 K points Q f g k D r t hQ.1 hr hQ.2.1 hQ.2.2 h.1 hg (ht.trans hc) hD

noncomputable def frsRadiusInside (m R : ℝ) : ℝ :=
  1 - (m*R/(m-1))^(2/3 : ℝ)

noncomputable def frsRadiusAcross (m R : ℝ) : ℝ :=
  m/(m+1) * (1-R^(2/3 : ℝ))

noncomputable def frsRadiusGS (R : ℝ) : ℝ :=
  1-Real.sqrt R

noncomputable def frsRadiusCrossover (m : ℝ) : ℝ :=
  (1-1/m) * (1/(m+1-(m*(m-1)^2)^(1/3 : ℝ)))^(3/2 : ℝ)

def claim_21 : Prop :=
  ∀ (m : ℕ) (R : ℝ), 2 ≤ m → 0 < R → R < 1 →
    (frsRadiusCrossover m ≤ R → frsRadiusInside m R ≤ frsRadiusAcross m R) ∧
    (1-1/(m:ℝ) ≤ R → frsRadiusInside m R < frsRadiusAcross m R)

theorem prove_claim_21 : claim_21 := by
  intro m R hm hR _
  let x : ℝ := m
  have hx : 2 ≤ x := by
    dsimp [x]
    exact_mod_cast hm
  let a := (x/(x-1))^(2/3 : ℝ)
  let b := (x*(x-1)^2)^(1/3 : ℝ)
  let d := x+1-b
  let y := (x*R/(x-1))^(2/3 : ℝ)
  have hxm : 0 < x-1 := by linarith
  have hxp : 0 < x := by linarith
  have hb : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hb3 : b^3 = x*(x-1)^2 := by
    dsimp only [b]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have ha3 : a^3 = (x/(x-1))^2 := by
    dsimp only [a]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num [Real.rpow_natCast]
  have hbx : b < x := by
    apply lt_of_pow_lt_pow_left₀ 3 hxp.le
    rw [hb3,show x^3 = x*x^2 by ring]
    apply mul_lt_mul_of_pos_left ?_ hxp
    exact pow_lt_pow_left₀ (by linarith) hxm.le (by decide)
  have hd : 1 < d := by dsimp [d]; linarith
  have hab : a*b = x := by
    have h : (a*b)^3 = x^3 := by
      rw [mul_pow,ha3,hb3]
      field_simp <;> ring
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hxp.le h.le)
      (le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (mul_nonneg ha.le hb.le) h.symm.le)
  have hy : y = a*(R^(2/3 : ℝ)) := by
    dsimp only [y,a]
    rw [show x*R/(x-1) = (x/(x-1))*R by ring]
    exact Real.mul_rpow (by positivity) hR.le
  have hdiff : frsRadiusAcross x R - frsRadiusInside x R = (d*y-1)/(x+1) := by
    unfold frsRadiusAcross frsRadiusInside
    change x/(x+1)*(1-R^(2/3 : ℝ))-(1-y) = (d*y-1)/(x+1)
    have hby : b*y = x * (R^(2/3 : ℝ)) := by rw [hy, ← mul_assoc, mul_comm b a, hab]
    calc
      _ = (x*(1-R^(2/3 : ℝ))-(x+1)*(1-y))/(x+1) := by field_simp <;> ring
      _ = _ := by
        congr 1
        dsimp only [d]
        linear_combination hby
  change (frsRadiusCrossover x ≤ R → frsRadiusInside x R ≤ frsRadiusAcross x R) ∧
    (1-1/x ≤ R → frsRadiusInside x R < frsRadiusAcross x R)
  constructor
  · intro h
    have hd0 : 0 < d := by linarith
    let v := (1/d)^(3/2 : ℝ)
    have hv : v ≤ x*R/(x-1) := by
      apply (le_div_iff₀ hxm).mpr
      change (1-1/x)*v ≤ R at h
      have hratio : 1-1/x = (x-1)/x := by field_simp <;> ring
      rw [hratio,div_mul_eq_mul_div,div_le_iff₀ hxp] at h
      simpa only [mul_comm] using h
    have hvr : v^(2/3 : ℝ) = 1/d := by
      dsimp only [v]
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    have hy' := Real.rpow_le_rpow (by positivity : 0 ≤ v) hv (by norm_num : (0:ℝ) ≤ 2/3)
    change v^(2/3 : ℝ) ≤ y at hy'
    rw [hvr,div_le_iff₀ hd0] at hy'
    have hnum : 0 ≤ d*y-1 := by linarith
    apply sub_nonneg.mp
    rw [hdiff]
    exact div_nonneg hnum (by positivity)
  · intro h
    have hratio : 1-1/x = (x-1)/x := by field_simp <;> ring
    have hy1 : 1 ≤ x*R/(x-1) := by
      apply (le_div_iff₀ hxm).mpr
      rw [hratio,div_le_iff₀ hxp] at h
      linarith
    have hy2 : 1 ≤ y := by
      have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hy1 (by norm_num : (0:ℝ) ≤ 2/3)
      simpa [y] using hh
    have hnum : 0 < d*y-1 := by nlinarith only [hd,hy2,mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hy2)]
    apply sub_pos.mp
    rw [hdiff]
    exact div_pos hnum (by positivity)

lemma frsSixthRootPowers (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    let x := R^(1/6 : ℝ)
    0 < x ∧ x < 1 ∧ x^6 = R ∧ x^3 = Real.sqrt R ∧ x^4 = R^(2/3 : ℝ) := by
  dsimp only
  refine ⟨Real.rpow_pos_of_pos hR _, Real.rpow_lt_one hR.le hR1 (by norm_num), ?_, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast hR.le]
    norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hR.le]
    norm_num
  · rw [← Real.rpow_mul_natCast hR.le]
    norm_num

def claim_22 : Prop :=
  ∀ R : ℝ, (44/100 : ℝ) ≤ R → R < 1 → frsRadiusGS R < frsRadiusAcross 4 R

theorem prove_claim_22 : claim_22 := by
  intro R hR hR1
  let x := R^(1/6 : ℝ)
  obtain ⟨hx,hx1,h6,h3,h4⟩ := frsSixthRootPowers R (by linarith) hR1
  change 0 < x at hx
  have hxa : (87/100 : ℝ) ≤ x := by
    by_contra! hless
    have h := pow_lt_pow_left₀ hless hx.le (by decide : (6:ℕ) ≠ 0)
    change x^6 < (87/100 : ℝ)^6 at h
    rw [h6] at h
    norm_num at h
    linarith
  have hx2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 87/100) hxa 2
  have hax := mul_le_mul_of_nonneg_right hxa (by norm_num : (0:ℝ) ≤ 87/100)
  have hfac : 0 ≤ 4*(x^2+x*(87/100)+(87/100)^2)-x-87/100-1 := by
    change x < 1 at hx1
    nlinarith only [hx1,hx2,hax]
  have hp : 0 < 4*x^3-x^2-x-1 := by
    have h := mul_nonneg (sub_nonneg.mpr hxa) hfac
    nlinarith only [h]
  unfold frsRadiusGS frsRadiusAcross
  rw [← h3, ← h4]
  change x < 1 at hx1
  have h := mul_pos (sub_pos.mpr hx1) hp
  change 1-x^3 < 4/(4+1)*(1-x^4)
  nlinarith only [h]

def claim_23 : Prop :=
  ∀ R : ℝ, 0 < R → R < 1 →
    frsRadiusGS R < max (frsRadiusInside 5 R) (frsRadiusAcross 5 R)

theorem prove_claim_23 : claim_23 := by
  intro R hR hR1
  let x := R^(1/6 : ℝ)
  obtain ⟨hx,hx1,h6,h3,h4⟩ := frsSixthRootPowers R hR hR1
  change 0 < x at hx
  change x < 1 at hx1
  by_cases hxa : (4/5 : ℝ) ≤ x
  · refine lt_of_lt_of_le ?_ (le_max_right _ _)
    have hx2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/5) hxa 2
    have hax := mul_le_mul_of_nonneg_right hxa (by norm_num : (0:ℝ) ≤ 4/5)
    have hfac : 0 ≤ 5*(x^2+x*(4/5)+(4/5)^2)-x-4/5-1 := by
      nlinarith only [hx1,hx2,hax]
    have hp : 0 < 5*x^3-x^2-x-1 := by
      have h := mul_nonneg (sub_nonneg.mpr hxa) hfac
      nlinarith only [h]
    unfold frsRadiusGS frsRadiusAcross
    rw [← h3, ← h4]
    have h := mul_pos (sub_pos.mpr hx1) hp
    change 1-x^3 < 5/(5+1)*(1-x^4)
    nlinarith only [h]
  · refine lt_of_lt_of_le ?_ (le_max_left _ _)
    let y := (5*R/4)^(2/3 : ℝ)
    have hy3 : y^3 = (5*R/4)^2 := by
      dsimp only [y]
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num [Real.rpow_natCast]
    have hx3 : x^3 < (4/5 : ℝ)^2 := by
      have h := pow_lt_pow_left₀ (lt_of_not_ge hxa) hx.le (by decide : (3:ℕ) ≠ 0)
      norm_num at h ⊢
      linarith
    have hprod := mul_lt_mul_of_pos_right hx3 (pow_pos hx 9)
    have hxy : y^3 < (x^3)^3 := by
      rw [hy3, ← h6]
      change (5*x^6/4)^2 < (x^3)^3
      nlinarith only [hprod]
    have hy : y < x^3 := lt_of_pow_lt_pow_left₀ 3 (pow_nonneg hx.le _) hxy
    unfold frsRadiusGS frsRadiusInside
    rw [← h3,show (5:ℝ)-1 = 4 by norm_num]
    change 1-x^3 < 1-y
    linarith

def frsMultiWeight {K : Type} [Field K] {s : ℕ}
    (Q : MvPolynomial (Fin (s+1)) K) (k D : ℕ) : Prop :=
  ∀ e ∈ Q.support, e 0 + k*(∑ j : Fin s, e j.succ) ≤ D

noncomputable def frsMultiShift {K : Type} [Field K] {s : ℕ}
    (v : Fin (s+1) → K) (Q : MvPolynomial (Fin (s+1)) K) :=
  MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) Q

def frsMultiMultiplicity {K : Type} [Field K] {s : ℕ}
    (v : Fin (s+1) → K) (Q : MvPolynomial (Fin (s+1)) K) (r : ℕ) : Prop :=
  ∀ e ∈ (frsMultiShift v Q).support, r ≤ ∑ j, e j

noncomputable def frsMultiArgs {K : Type} [Field K] (s : ℕ) (γ : K) (f : K[X]) :
    Fin (s+1) → K[X] :=
  Fin.cases X fun j : Fin s => frsScaleArgument f (γ^j.val)

noncomputable def frsMultiSubstitute {K : Type} [Field K] {s : ℕ}
    (Q : MvPolynomial (Fin (s+1)) K) (γ : K) (f : K[X]) : K[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (frsMultiArgs s γ f) Q

lemma frsMultiSub_degree {K : Type} [Field K] {s k D : ℕ}
    {Q : MvPolynomial (Fin (s+1)) K} {γ : K} {f : K[X]}
    (hQ : frsMultiWeight Q k D) (hf : f.natDegree ≤ k) :
    (frsMultiSubstitute Q γ f).natDegree ≤ D := by
  classical
  unfold frsMultiSubstitute
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [MvPolynomial.eval₂Hom_monomial,
    Finsupp.prod_fintype e (fun j n => (frsMultiArgs s γ f j)^n) (by simp)]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
  have h1 (j : Fin s) : ((frsMultiArgs s γ f j.succ)^e j.succ).natDegree ≤ k*e j.succ := by
    rw [Polynomial.natDegree_pow, Nat.mul_comm (e j.succ)]
    apply Nat.mul_le_mul_right
    change (f.comp (C (γ^j.val) * X)).natDegree ≤ k
    have hd : (C (γ^j.val) * X : K[X]).natDegree ≤ 1 := by
      simpa using natDegree_C_mul_X_pow_le (γ^j.val) 1
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hf hd).trans (by simp))
  rw [Fin.sum_univ_succ]
  change (X^(e 0)).natDegree +
    (∑ j : Fin s, ((frsMultiArgs s γ f j.succ)^e j.succ).natDegree) ≤ D
  rw [Polynomial.natDegree_X_pow]
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h1 j)
  rw [← Finset.mul_sum] at hs
  have hw := hQ e he
  omega

lemma frsMultiSub_root {K : Type} [Field K] {s r : ℕ}
    {Q : MvPolynomial (Fin (s+1)) K} {γ : K} {f : K[X]} {v : Fin (s+1) → K}
    (hQ : frsMultiMultiplicity v Q r)
    (hv : ∀ j, (frsMultiArgs s γ f j).eval (v 0) = v j) :
    (X-C (v 0))^r ∣ frsMultiSubstitute Q γ f := by
  classical
  let U (j : Fin (s+1)) : K[X] := frsMultiArgs s γ f j - C (v j)
  let S := frsMultiShift v Q
  have hEval : MvPolynomial.eval₂Hom Polynomial.C U S = frsMultiSubstitute Q γ f := by
    unfold S frsMultiShift frsMultiSubstitute
    rw [MvPolynomial.eval₂Hom_bind₁]
    have he : (fun i => MvPolynomial.eval₂Hom Polynomial.C U
        (MvPolynomial.X i + MvPolynomial.C (v i))) = frsMultiArgs s γ f := by
      funext j
      simp [U]
    rw [he]
  have hdiv (i : Fin (s+1)) : X - C (v 0) ∣ U i := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    simp [U, hv i]
  rw [← hEval]
  conv_rhs => rw [S.as_sum]
  rw [map_sum]
  apply Finset.dvd_sum
  intro e he
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype e (fun j n => U j^n) (by simp)]
  apply dvd_mul_of_dvd_right
  refine (pow_dvd_pow _ (hQ e he)).trans ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => pow_dvd_pow_of_dvd (hdiv j) _)

def frsMultiPoint {K : Type} [Field K] {N m s : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    (γ : K) (z : Fin N → Fin m → K) (i : Fin N × Fin (m-s+1)) : Fin (s+1) → K :=
  Fin.cases (γ^(i.1.val*m+i.2.val))
    (fun j : Fin s => z i.1 ⟨i.2.val+j.val,by have := i.2.isLt; have := j.isLt; omega⟩)

lemma frsMultiPoint_injective {K : Type} [Field K] [Fintype K] {N m s : ℕ}
    (hs : 1 ≤ s) (hsm : s ≤ m)
    (γ : K) (z : Fin N → Fin m → K) (hγ : orderOf γ = Fintype.card K-1)
    (hn : N*m ≤ Fintype.card K-1) :
    Function.Injective (frsMultiPoint hs hsm γ z) := by
  intro i j h
  have hb (a : Fin N × Fin (m-s+1)) : a.1.val*m + a.2.val < orderOf γ := by
    rw [hγ]
    calc
      _ < (a.1.val+1)*m := by
        rw [Nat.add_mul,Nat.one_mul]
        have := a.2.isLt
        omega
      _ ≤ _ := (Nat.mul_le_mul_right m (Nat.succ_le_of_lt a.1.isLt)).trans hn
  exact frsGridStart_injective (by omega : m-s+1 ≤ m)
    (pow_injOn_Iio_orderOf (hb i) (hb j) (congrFun h 0))

def claim_26 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (γ : K) (m s k D r t : ℕ)
      (hs : 1 ≤ s) (hsm : s ≤ m),
    let N := frsBlockCount K m
    orderOf γ = Fintype.card K-1 → 1 ≤ r →
    ∀ (z : Fin N → Fin m → K) (Q : MvPolynomial (Fin (s+1)) K) (f : K[X]),
      Q ≠ 0 → frsMultiWeight Q k D →
      (∀ i, frsMultiMultiplicity (frsMultiPoint hs hsm γ z i) Q r) →
      f.natDegree ≤ k → t ≤ (frsBlockAgree γ z f).card → D < (m-s+1)*r*t →
      frsMultiSubstitute Q γ f = 0

theorem prove_claim_26 : claim_26 := by
  classical
  intro K _ _ _ γ m s k D r t hs hsm
  dsimp only
  intro hγ _ z Q f _ hweight hmult hf ht hthreshold
  let N := frsBlockCount K m
  let W := frsBlockAgree γ z f ×ˢ (Finset.univ : Finset (Fin (m-s+1)))
  let P := frsMultiPoint hs hsm γ z
  let U (i : Fin N × Fin (m-s+1)) : K[X] := (X-C ((P i) 0))^r
  let R := frsMultiSubstitute Q γ f
  have hdeg : R.natDegree ≤ D := frsMultiSub_degree hweight hf
  have hcop : (W : Set _).Pairwise (fun i j => IsCoprime (U i) (U j)) := by
    intro i hi j hj hij
    have hp : (P i) 0 ≠ (P j) 0 := by
      intro he
      have hpow (a : Fin N × Fin (m-s+1)) : a.1.val*m + a.2.val < orderOf γ := by
        rw [hγ]
        calc
          _ < (a.1.val+1)*m := by
            rw [Nat.add_mul,Nat.one_mul]
            have := a.2.isLt
            omega
          _ ≤ _ := (Nat.mul_le_mul_right m (Nat.succ_le_of_lt a.1.isLt)).trans (Nat.div_mul_le_self _ _)
      exact hij (frsGridStart_injective (by omega : m-s+1 ≤ m)
        (pow_injOn_Iio_orderOf (hpow i) (hpow j) he))
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hp).isUnit).pow
  have hj (i : Fin N × Fin (m-s+1)) (hi : i ∈ W) : U i ∣ R := by
    apply frsMultiSub_root (hmult i)
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · exact eval_X
    · have hblock : ∀ a : Fin m, f.eval (γ^(i.1.val*m+a.val)) = z i.1 a :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hi).1).2
      change (frsScaleArgument f (γ^l.val)).eval (γ^(i.1.val*m+i.2.val)) =
        z i.1 ⟨i.2.val+l.val,by have := i.2.isLt; have := l.isLt; omega⟩
      rw [frsScaleArgument, eval_comp, eval_mul, eval_C, eval_X, ← pow_add]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        hblock ⟨i.2.val+l.val,by have := i.2.isLt; have := l.isLt; omega⟩
  have hdvd : ∏ i ∈ W, U i ∣ R := Finset.prod_dvd_of_coprime hcop hj
  have hprod : (∏ i ∈ W, U i).natDegree = r*(W.card) := by
    rw [Polynomial.natDegree_prod_of_monic W U (fun i _ => (monic_X_sub_C ((P i) 0)).pow r)]
    simp [U, Polynomial.natDegree_pow, Nat.mul_comm]
  by_contra hR
  have hc := Polynomial.natDegree_le_of_dvd hdvd hR
  rw [hprod] at hc
  have hcard : t*(m-s+1) ≤ W.card := by
    simpa only [W, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      using Nat.mul_le_mul_right (m-s+1) ht
  have hbad := (Nat.mul_le_mul_left r hcard).trans (hc.trans hdeg)
  exact hthreshold.not_ge (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hbad)


open Polynomial
open scoped BigOperators

noncomputable def wordPolynomial {F : Type} [Field F] (m : ℕ) (v : Fin m → F) : F[X] :=
  ∑ i, monomial i.val (v i)

theorem wordPolynomial_coeff {F : Type} [Field F] (m : ℕ) (v : Fin m → F)
    (i : Fin m) : (wordPolynomial m v).coeff i.val = v i := by
  classical
  rw [wordPolynomial, finsetSum_coeff, Finset.sum_eq_single i]
  · exact coeff_monomial_same _ _
  · intro j _ hji
    exact coeff_monomial_of_ne _ (fun h => hji (Fin.ext h).symm)
  · simp

theorem wordPolynomial_injective {F : Type} [Field F] (m : ℕ) :
    Function.Injective (wordPolynomial (F := F) m) := by
  intro v w h
  funext i
  rw [← wordPolynomial_coeff m v i, ← wordPolynomial_coeff m w i, h]

theorem wordPolynomial_degree {F : Type} [Field F] (k : ℕ) (v : Fin (k + 1) → F) :
    (wordPolynomial (k + 1) v).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  rw [wordPolynomial, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  exact coeff_monomial_of_ne _ (by have := j.isLt; omega)

-- A polynomial in X and Y₂ is a permitted input of Y₁-degree zero.
noncomputable def allWordsQ {F : Type} [Field F] [Fintype F]
    (γ : F) (m : ℕ) : (F[X])[X] := by
  classical
  exact Finset.univ.prod
    (fun v : Fin m → F => X - C ((wordPolynomial m v).comp (C γ * X)))

theorem allWordsQ_ne_zero {F : Type} [Field F] [Fintype F] (γ : F) (m : ℕ) :
    allWordsQ γ m ≠ 0 := by
  classical
  unfold allWordsQ
  exact (monic_prod_X_sub_C (fun v : Fin m → F => (wordPolynomial m v).comp (C γ * X)) Finset.univ).ne_zero

theorem allWordsQ_eval {F : Type} [Field F] [Fintype F]
    (γ : F) (m : ℕ) (v : Fin m → F) :
    (allWordsQ γ m).eval ((wordPolynomial m v).comp (C γ * X)) = 0 := by
  classical
  rw [allWordsQ, eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  simp

theorem output_size_lower_bound {F : Type} [Field F] [Fintype F]
    (γ : F) (k : ℕ) (out : List F[X])
    (complete : ∀ f : F[X], f.natDegree ≤ k →
      (allWordsQ γ (k + 1)).eval (f.comp (C γ * X)) = 0 → f ∈ out) :
    Fintype.card F ^ (k + 1) ≤ out.length := by
  classical
  have hs : (Finset.univ : Finset (Fin (k + 1) → F)).image (wordPolynomial (k + 1)) ⊆ out.toFinset := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    apply List.mem_toFinset.2
    exact complete _ (wordPolynomial_degree k v)
      (allWordsQ_eval γ (k + 1) v)
  have hcard := (Finset.card_le_card hs).trans (List.toFinset_card_le out)
  simpa [Finset.card_image_of_injective _ (wordPolynomial_injective _), Fintype.card_fun] using hcard

-- A necessary bound for a polynomial-time algorithm that writes its list explicitly.
def polynomialOutputBound : Prop :=
  ∃ C₀ D : ℕ, ∀ (F : Type) [Field F] [Fintype F] (γ : F),
    γ ≠ 0 → orderOf γ = Fintype.card F - 1 →
    ∀ k : ℕ, k < Fintype.card F - 1 → ∀ Q : (F[X])[X], Q ≠ 0 →
      ∃ out : List F[X], (∀ f : F[X], f.natDegree ≤ k →
        Q.eval (f.comp (C γ * X)) = 0 → f ∈ out) ∧
        out.length ≤ C₀ * Fintype.card F ^ D

set_option maxHeartbeats 1000000 in
theorem no_polynomial_output_bound : ¬ polynomialOutputBound := by
  intro h
  obtain ⟨C₀, D, bound⟩ := h
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (max (C₀ + 1) (D + 2))
  letI : Fact p.Prime := ⟨prime⟩
  letI : NeZero p := ⟨prime.ne_zero⟩
  let F := ZMod p
  obtain ⟨γ, hgen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hprim : orderOf (γ : F) = Fintype.card F - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card,
      Fintype.card_units]
  have hcard : Fintype.card F = p := ZMod.card p
  have hp2 := prime.two_le
  have hk : p - 2 < Fintype.card F - 1 := by rw [hcard]; omega
  obtain ⟨out, hout, hlength⟩ :=
    bound F (γ : F) (Units.ne_zero γ) hprim (p - 2) hk (allWordsQ (γ : F) (p - 2 + 1))
      (allWordsQ_ne_zero (γ : F) _)
  have hlo := output_size_lower_bound (γ : F) (p - 2) out hout
  rw [hcard, show p - 2 + 1 = p - 1 by omega] at hlo
  rw [hcard] at hlength
  have hCp : C₀ < p := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hp)
  have hlt : C₀ * p ^ D < p ^ (p - 1) := by
    calc
      C₀ * p ^ D < p * p ^ D := Nat.mul_lt_mul_of_pos_right hCp (by positivity)
      _ = p ^ (D + 1) := by rw [pow_succ, mul_comm]
      _ ≤ p ^ (p - 1) := by
        apply Nat.pow_le_pow_right (by omega)
        have := (le_max_right (C₀ + 1) (D + 2)).trans hp
        omega
  exact (not_lt_of_ge (hlo.trans hlength)) hlt

-- The innermost indeterminate is X, the next is Y₂, and the outermost is Y₁.
abbrev FRSInput (F : Type) [Field F] := ((F[X])[X])[X]

noncomputable def frsSubstitute {F : Type} [Field F] (γ : F)
    (Q : FRSInput F) (f : F[X]) : F[X] :=
  Q.eval₂ (evalRingHom (f.comp (C γ * X))) f

-- Generating an explicit list of length L costs at least L output steps.
def claim_17 : Prop :=
  ∃ decode : ∀ (F : Type) [Field F] [Fintype F], F → FRSInput F → ℤ → List F[X],
  ∃ time : ∀ (F : Type) [Field F] [Fintype F], F → FRSInput F → ℤ → ℕ,
  ∃ C₀ D : ℕ,
    ∀ (F : Type) [Field F] [Fintype F] (γ : F), γ ≠ 0 →
      orderOf γ = Fintype.card F - 1 →
      ∀ (Q : FRSInput F), Q ≠ 0 → Q.natDegree < Fintype.card F →
        ∀ k : ℤ, k < ((Fintype.card F - 1 : ℕ) : ℤ) →
          (decode F γ Q k).length ≤ time F γ Q k ∧
          time F γ Q k ≤ C₀ * Fintype.card F ^ D ∧
          ∀ f : F[X], f ∈ decode F γ Q k ↔
            (f = 0 ∨ (f.natDegree : ℤ) ≤ k) ∧ frsSubstitute γ Q f = 0

theorem refute_claim_17 : ¬ claim_17 := by
  intro h
  obtain ⟨decode, time, C₀, D, correct⟩ := h
  apply no_polynomial_output_bound
  use C₀, D
  intro F _ _ γ hγ hprim k hk Q hQ
  have hd : (C Q : FRSInput F).natDegree < Fintype.card F := by
    simpa using (Fintype.card_pos : 0 < Fintype.card F)
  have hh := correct F γ hγ hprim (C Q) (C_ne_zero.mpr hQ) hd k (by exact_mod_cast hk)
  refine ⟨decode F γ (C Q) k, ?_, hh.1.trans hh.2.1⟩
  intro f hfk hz
  exact (hh.2.2 f).2 ⟨Or.inr (by exact_mod_cast hfk), by simpa [frsSubstitute] using hz⟩


open Polynomial

noncomputable def frsModulus {F : Type} [Field F] [Fintype F] (γ : F) : F[X] :=
  X ^ (Fintype.card F - 1) - C γ

def claim_16 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (γ : F), γ ≠ 0 →
    orderOf γ = Fintype.card F - 1 →
    Irreducible (frsModulus γ) ∧
      ∀ f : F[X], f.natDegree < Fintype.card F - 1 →
        frsModulus γ ∣ f.comp (C γ * X) - f ^ Fintype.card F

theorem irreducible_frsModulus {F : Type} [Field F] [Fintype F] (γ : F)
    (hγ : γ ≠ 0) (hprim : orderOf γ = Fintype.card F - 1) :
    Irreducible (frsModulus γ) := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hq1 : q - 1 + 1 = q := by omega
  have hE : frsModulus γ ≠ 0 := X_pow_sub_C_ne_zero (by omega) γ
  have hEunit : ¬ IsUnit (frsModulus γ) :=
    not_isUnit_of_natDegree_pos (frsModulus γ) (by
      rw [frsModulus, natDegree_X_pow_sub_C]
      omega)
  by_contra hi
  obtain ⟨g, hmonic, hg, hdvd⟩ := exists_monic_irreducible_factor (frsModulus γ) hEunit
  letI : Fact (Irreducible g) := ⟨hg⟩
  let K := AdjoinRoot g
  let x : K := AdjoinRoot.root g
  let y : K := algebraMap F K γ
  have hxy : x ^ (q - 1) = y := by
    have h := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hdvd (AdjoinRoot.eval₂_root g)
    change eval₂ (AdjoinRoot.of g) x (X ^ (q - 1) - C γ) = 0 at h
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
    exact h
  have hxq : x ^ q = y * x := by
    nth_rw 1 [← hq1]
    rw [pow_succ, hxy]
  have hyq : y ^ q = y := by
    simp only [y, ← map_pow]
    rw [FiniteField.pow_card]
  have hx0 : x ≠ 0 := by
    intro hx
    exact hγ ((algebraMap F K).injective (by simpa [hx, zero_pow (show q - 1 ≠ 0 by omega), y] using hxy.symm))
  have frobIter (b : ℕ) : x ^ q ^ b = y ^ b * x := by
    induction b with
    | zero => simp
    | succ b ih =>
        rw [pow_succ q b, pow_mul, ih, mul_pow, pow_right_comm y b q, hyq, hxq, pow_succ y b, mul_assoc]
  haveI : Module.Finite F K := hmonic.finite_adjoinRoot
  have hK : Nat.card K = q ^ g.natDegree := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
    change q ^ Module.finrank F (F[X] ⧸ Ideal.span {g}) = q ^ g.natDegree
    rw [finrank_quotient_span_eq_natDegree]
  letI : Finite K := Nat.finite_of_card_ne_zero (hK ▸ pow_ne_zero _ (by omega))
  letI : Fintype K := Fintype.ofFinite K
  have hxd : x ^ q ^ g.natDegree = x := by
    rw [← hK, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hyd : y ^ g.natDegree = 1 := by
    apply mul_right_cancel₀ hx0
    rw [← frobIter, hxd, one_mul]
  have hd : q - 1 ∣ g.natDegree := by
    rw [← hprim, orderOf_dvd_iff_pow_eq_one]
    apply (algebraMap F K).injective
    simpa only [y, map_pow, map_one] using hyd
  have hdeg : (frsModulus γ).natDegree ≤ g.natDegree := by
    simp only [frsModulus, natDegree_X_pow_sub_C]
    exact Nat.le_of_dvd hg.natDegree_pos hd
  exact hi ((associated_of_dvd_of_natDegree_le hdvd hE hdeg).irreducible hg)

theorem prove_claim_16 : claim_16 := by
  classical
  intro F _ _ γ hγ hprim
  have hE := irreducible_frsModulus γ hγ hprim
  refine ⟨hE, ?_⟩
  intro f _hdeg
  let K := AdjoinRoot (frsModulus γ)
  let x : K := AdjoinRoot.root (frsModulus γ)
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hq1 : q - 1 + 1 = q := by omega
  have hroot : x ^ (q - 1) = algebraMap F K γ := by
    have h := AdjoinRoot.eval₂_root (frsModulus γ)
    change eval₂ (AdjoinRoot.of (frsModulus γ)) x (X ^ (q - 1) - C γ) = 0 at h
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
    exact h
  have hxq : x ^ q = (algebraMap F K γ) * x := by
    nth_rw 1 [← hq1]
    rw [pow_succ, hroot]
  have hhom : aeval (x ^ q) =
      (FiniteField.frobeniusAlgHom F K).comp (aeval x) := by
    ext
    simp [FiniteField.coe_frobeniusAlgHom, q]
  have hf : aeval (x ^ q) f = (aeval x f) ^ q := by
    rw [hhom]
    rfl
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
  simp only [map_sub, map_pow, aeval_comp, map_mul, aeval_C, aeval_X, sub_eq_zero]
  change aeval ((algebraMap F K γ) * x) f = (aeval x f) ^ q
  rw [← hxq]
  exact hf

def frsFoldWordEquiv {K : Type} {N m : ℕ} :
    (Fin (N*m) → K) ≃ (Fin N → Fin m → K) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl K)).trans (Equiv.curry _ _ _)

lemma frsFoldWordEquiv_eval {K : Type} [Field K] (γ : K) (f : K[X]) (N m : ℕ) :
    frsFoldWordEquiv (fun i : Fin (N*m) => f.eval (γ^i.val)) = frsWord γ f N m := by
  funext j l
  change f.eval (γ^(l.val+m*j.val)) = f.eval (γ^(j.val*m+l.val))
  rw [Nat.mul_comm m j.val, Nat.add_comm l.val]

noncomputable def frsRate {W : Type} (C : Finset W) (alphabetSize blockLength : ℕ) : ℝ :=
  Real.log (C.card : ℝ) / Real.log (((alphabetSize^blockLength : ℕ)) : ℝ)

noncomputable def frsUnfoldedCode {K : Type} [Field K] [Fintype K]
    (γ : K) (N m k : ℕ) : Finset (Fin (N*m) → K) := by
  classical
  exact (Finset.univ : Finset (Fin (k+1) → K)).image fun c i =>
    (wordPolynomial (k+1) c).eval (γ^i.val)

noncomputable def frsFoldedCode {K : Type} [Field K] [Fintype K]
    (γ : K) (N m k : ℕ) : Finset (Fin N → Fin m → K) := by
  classical
  exact (Finset.univ : Finset (Fin (k+1) → K)).image fun c =>
    frsWord γ (wordPolynomial (k+1) c) N m

def claim_4 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (γ : K) (m k : ℕ),
    let N := frsBlockCount K m
    0 < m → k < N*m → orderOf γ = Fintype.card K-1 →
    frsRate (frsFoldedCode γ N m k) (Fintype.card K ^ m) N =
      frsRate (frsUnfoldedCode γ N m k) (Fintype.card K) (N*m)

theorem prove_claim_4 : claim_4 := by
  classical
  intro K _ _ γ m k
  dsimp only
  intro _ _ _
  let N := frsBlockCount K m
  have hFolded : frsFoldedCode γ N m k =
      (frsUnfoldedCode γ N m k).image frsFoldWordEquiv := by
    unfold frsFoldedCode frsUnfoldedCode
    rw [Finset.image_image]
    exact Finset.image_congr (fun c _ => (frsFoldWordEquiv_eval γ (wordPolynomial (k+1) c) N m).symm)
  unfold frsRate
  rw [hFolded, Finset.card_image_of_injective _ frsFoldWordEquiv.injective, ← pow_mul, Nat.mul_comm m N]
def frsMatchingCoordinates {Alphabet : Type} [DecidableEq Alphabet] {N : ℕ}
    (c : Fin N → Alphabet) (S : Fin N → Finset Alphabet) : ℕ :=
  (Finset.univ.filter fun i => c i ∈ S i).card

def frsOrdinaryErrors {Alphabet : Type} [DecidableEq Alphabet] {N : ℕ}
    (c w : Fin N → Alphabet) : ℕ :=
  (Finset.univ.filter fun i => c i ≠ w i).card

noncomputable def frsListRecoveryBound {Alphabet : Type} [DecidableEq Alphabet] {N : ℕ}
    (code : Finset (Fin N → Alphabet)) (ζ : ℝ) (ℓ L : ℕ) : Prop :=
  ∀ S : Fin N → Finset Alphabet, (∀ i, (S i).card ≤ ℓ) →
    (code.filter fun c => ζ*N ≤ (frsMatchingCoordinates c S : ℝ)).card ≤ L

noncomputable def frsOrdinaryListBound {Alphabet : Type} [DecidableEq Alphabet] {N : ℕ}
    (code : Finset (Fin N → Alphabet)) (ρ : ℝ) (L : ℕ) : Prop :=
  ∀ w : Fin N → Alphabet, (code.filter fun c => (frsOrdinaryErrors c w : ℝ) ≤ ρ*N).card ≤ L

def claim_31 : Prop :=
  ∀ (Alphabet : Type) [DecidableEq Alphabet] [Nonempty Alphabet] (N L : ℕ) (ζ : ℝ)
      (code : Finset (Fin N → Alphabet)),
    frsListRecoveryBound code ζ 1 L ↔ frsOrdinaryListBound code (1-ζ) L

lemma frsSingletonAgreement_add_errors {Alphabet : Type} [DecidableEq Alphabet] {N : ℕ}
    (c w : Fin N → Alphabet) :
    frsMatchingCoordinates c (fun i => {w i}) + frsOrdinaryErrors c w = N := by
  unfold frsMatchingCoordinates frsOrdinaryErrors
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (fun i => c i ∈ ({w i} : Finset Alphabet))
  have he : (Finset.univ.filter fun i => c i ≠ w i) =
      (Finset.univ.filter fun i => c i ∉ ({w i} : Finset Alphabet)) := by
    ext i
    simp
  rw [he]
  simpa using hc

theorem prove_claim_31 : claim_31 := by
  classical
  intro Alphabet _ _ N L ζ code
  have hequiv (c w : Fin N → Alphabet) :
      (frsOrdinaryErrors c w : ℝ) ≤ (1-ζ)*N ↔
      ζ*N ≤ (frsMatchingCoordinates c (fun i => {w i}) : ℝ) := by
    have h : (frsMatchingCoordinates c (fun i => {w i}) : ℝ) +
        (frsOrdinaryErrors c w : ℝ) = (N : ℝ) := by
      exact_mod_cast frsSingletonAgreement_add_errors c w
    constructor <;> intro hh <;> linarith
  constructor
  · intro h w
    have hr := h (fun i => {w i}) (fun _ => by simp)
    have he : (code.filter fun c => (frsOrdinaryErrors c w : ℝ) ≤ (1-ζ)*N) =
        (code.filter fun c => ζ*N ≤ (frsMatchingCoordinates c (fun i => {w i}) : ℝ)) := by
      ext c
      simp only [Finset.mem_filter, hequiv]
    rw [he]
    exact hr
  · intro h S hs
    choose w hw using fun i => Finset.card_le_one_iff_subset_singleton.mp (hs i)
    refine (Finset.card_le_card ?_).trans (h w)
    intro c hc
    have hh := Finset.mem_filter.mp hc
    apply Finset.mem_filter.mpr
    refine ⟨hh.1, (hequiv c w).mpr ?_⟩
    have hcard : frsMatchingCoordinates c S ≤ frsMatchingCoordinates c (fun i => {w i}) := by
      unfold frsMatchingCoordinates
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw i (Finset.mem_filter.mp hi).2⟩
    exact hh.2.trans (by exact_mod_cast hcard)

def claim_1 : Prop :=
  ∀ (Alphabet : Type) [DecidableEq Alphabet] (N : ℕ) (ρ : ℝ) (code : Finset (Fin N → Alphabet)),
    0 < N → 0 ≤ ρ → ρ ≤ 1 →
    (∀ a ∈ code, ∀ b ∈ code, a ≠ b → 2*ρ*N ≤ (frsOrdinaryErrors a b : ℝ)) →
    frsOrdinaryListBound code ρ 1

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let a : Fin 2 → Bool := fun _ => false
  let b : Fin 2 → Bool := fun _ => true
  let w : Fin 2 → Bool := fun i => decide (i.val = 0)
  let code : Finset (Fin 2 → Bool) := {a,b}
  have hab : a ≠ b := by decide
  have hdist : ∀ x ∈ code, ∀ y ∈ code, x ≠ y →
      2*(1/2 : ℝ)*(2:ℕ) ≤ (frsOrdinaryErrors x y : ℝ) := by
    intro x hx y hy hxy
    change x ∈ ({a,b}:Finset _) at hx
    change y ∈ ({a,b}:Finset _) at hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · have hd : frsOrdinaryErrors a b = 2 := by decide
      rw [hd]
      norm_num
    · have hd : frsOrdinaryErrors b a = 2 := by decide
      rw [hd]
      norm_num
    · exact (hxy rfl).elim
  have hl := h Bool 2 (1/2) code (by decide) (by norm_num) (by norm_num) hdist w
  have ha : a ∈ code.filter (fun x => (frsOrdinaryErrors x w : ℝ) ≤ (1/2)*(2:ℕ)) := by
    have hd : frsOrdinaryErrors a w = 1 := by decide
    exact Finset.mem_filter.mpr ⟨by simp [code],by rw [hd]; norm_num⟩
  have hb : b ∈ code.filter (fun x => (frsOrdinaryErrors x w : ℝ) ≤ (1/2)*(2:ℕ)) := by
    have hd : frsOrdinaryErrors b w = 1 := by decide
    exact Finset.mem_filter.mpr ⟨by simp [code],by rw [hd]; norm_num⟩
  exact hab (Finset.card_le_one.mp hl _ ha _ hb)

def frsExpandPV {Alphabet : Type} {N m : ℕ}
    (u : Fin N → Fin m → Alphabet) (i : Fin N × Fin (m-1)) : Alphabet × Alphabet :=
  (u i.1 ⟨i.2.val,by have := i.2.isLt; omega⟩,
   u i.1 ⟨i.2.val+1,by have := i.2.isLt; omega⟩)

def claim_8 : Prop :=
  ∀ (Alphabet : Type) (N : ℕ) (u : Fin N → Fin 4 → Alphabet)
    (j : Fin N) (l : Fin 3),
      frsExpandPV u (j,l) = ![(u j 0,u j 1),(u j 1,u j 2),(u j 2,u j 3)] l

theorem prove_claim_8 : claim_8 := by
  intro Alphabet N u j l
  fin_cases l <;> rfl

lemma frsExpandPV_injective {Alphabet : Type} {N m : ℕ} (hm : 1 < m) :
    Function.Injective (@frsExpandPV Alphabet N m) := by
  intro u v huv
  funext j l
  by_cases hl : l.val < m-1
  · let i : Fin (m-1) := ⟨l.val,hl⟩
    have he := congrArg Prod.fst (congrFun huv (j,i))
    exact he
  · let i : Fin (m-1) := ⟨l.val-1,by have := l.isLt; omega⟩
    have he := congrArg Prod.snd (congrFun huv (j,i))
    have h : (⟨i.val+1,by have := i.isLt; omega⟩ : Fin m) = l := by
      apply Fin.ext
      change l.val-1+1 = l.val
      omega
    change u j ⟨i.val+1,_⟩ = v j ⟨i.val+1,_⟩ at he
    rwa [h] at he

def frsPVBlockErrors {Alphabet : Type} [DecidableEq Alphabet] {N m : ℕ}
    (u v : Fin N → Fin m → Alphabet) : ℕ :=
  (Finset.univ.filter fun i => frsExpandPV u i ≠ frsExpandPV v i).card

def claim_10 : Prop :=
  ∀ (Alphabet : Type) [DecidableEq Alphabet] (N m : ℕ) (u v : Fin N → Fin m → Alphabet),
    1 < m → frsPVBlockErrors u v ≤ frsHammingDistance u v*(m-1)

theorem prove_claim_10 : claim_10 := by
  intro Alphabet _ N m u v _
  let bad := (Finset.univ : Finset (Fin N)).filter fun j => u j ≠ v j
  have hsub : (Finset.univ.filter fun i => frsExpandPV u i ≠ frsExpandPV v i) ⊆
      bad ×ˢ (Finset.univ : Finset (Fin (m-1))) := by
    intro i hi
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Finset.mem_univ _⟩
    intro h
    apply (Finset.mem_filter.mp hi).2
    exact Prod.ext (congrFun h _) (congrFun h _)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_univ,Fintype.card_fin] at hc
  exact hc

def claim_7 : Prop :=
  ∀ m l : ℕ, 0 < l → l < m-1 →
    ((Finset.univ : Finset (Fin (m-1) × Bool)).filter fun i =>
      i.1.val + (if i.2 then 1 else 0) = l).card = 2

theorem prove_claim_7 : claim_7 := by
  intro m l hlo hhi
  let i₀ : Fin (m-1) × Bool := (⟨l,hhi⟩,false)
  let i₁ : Fin (m-1) × Bool := (⟨l-1,by omega⟩,true)
  have h : ((Finset.univ : Finset (Fin (m-1) × Bool)).filter fun i =>
      i.1.val + (if i.2 then 1 else 0) = l) = {i₀,i₁} := by
    ext i
    obtain ⟨j,b⟩ := i
    cases b
    · simp only [Finset.mem_filter,Finset.mem_univ,true_and,Bool.false_eq_true, if_false,
        Nat.add_zero, Finset.mem_insert,Finset.mem_singleton]
      simp [i₀,i₁,Fin.ext_iff]
    · simp only [Finset.mem_filter,Finset.mem_univ,true_and,if_true,
        Finset.mem_insert,Finset.mem_singleton]
      simp [i₀,i₁,Fin.ext_iff] <;> omega
  rw [h]
  have hne : i₀ ≠ i₁ := fun he => by cases congrArg Prod.snd he
  simp [hne]

def claim_9 : Prop :=
  ∀ (Alphabet : Type) [Fintype Alphabet] [DecidableEq Alphabet] (N m : ℕ)
    (C : Finset (Fin N → Fin m → Alphabet)),
    0 < N → 1 < m → 1 < Fintype.card Alphabet →
    (frsRate C (Fintype.card Alphabet ^ m) N =
      (2-2/(m:ℝ)) * frsRate (C.image frsExpandPV) (Fintype.card Alphabet ^ 2) (N*(m-1)))

theorem prove_claim_9 : claim_9 := by
  classical
  intro Alphabet _ _ N m C hN hm hA
  have hN0 : (N:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm1 : (m:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne')
  have hL : Real.log (Fintype.card Alphabet : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hA)).ne'
  unfold frsRate
  rw [Finset.card_image_of_injective _ (frsExpandPV_injective hm)]
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  field_simp [hL,hN0,hm0,hm1] <;> ring

inductive frsGate (K : Type) where
  | constant (value : K)
  | input (index : ℕ)
  | add (left right : ℕ)
  | subtract (left right : ℕ)
  | multiply (left right : ℕ)
  | inverse (index : ℕ)
  | ifZero (test onZero onNonzero : ℕ)

def frsGate.eval {K : Type} [Field K] [DecidableEq K]
    (input registers : Array K) : frsGate K → K
  | .constant value => value
  | .input index => input[index]?.getD 0
  | .add left right => registers[left]?.getD 0 + registers[right]?.getD 0
  | .subtract left right => registers[left]?.getD 0 - registers[right]?.getD 0
  | .multiply left right => registers[left]?.getD 0 * registers[right]?.getD 0
  | .inverse index => (registers[index]?.getD 0)⁻¹
  | .ifZero test onZero onNonzero =>
      if registers[test]?.getD 0 = 0 then registers[onZero]?.getD 0 else registers[onNonzero]?.getD 0

structure frsCircuit (K : Type) (s : ℕ) where
  program : List (frsGate K)
  outputs : List ((Fin (s+1) →₀ ℕ) × ℕ)

def frsCircuit.cost {K : Type} {s : ℕ} (c : frsCircuit K s) : ℕ :=
  c.program.length + c.outputs.length

noncomputable def frsCircuit.polynomial {K : Type} [Field K] [DecidableEq K]
    {s : ℕ} (c : frsCircuit K s) (entries : Array K) : MvPolynomial (Fin (s+1)) K :=
  let registers := c.program.foldl (fun result g => result.push (g.eval entries result)) #[]
  (c.outputs.map fun (e, i) => MvPolynomial.monomial e (registers[i]?.getD 0)).sum

def frsFlattenPoints {K : Type} {n s : ℕ} (v : Fin n → Fin (s+1) → K) : Array K :=
  (List.ofFn (fun i : Fin n => List.ofFn (v i))).flatten.toArray

-- Field-operation interpretation of the polynomial-time clause in Lemma 3.2.
-- In particular, the circuit depends on the parameters, not on the points.
def claim_12 : Prop :=
  ∃ C d : ℕ, 0 < C ∧ ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (n₀ k D r : ℕ),
    0 < k → 1 ≤ r → 6*k^2*n₀*(r+2).choose 3 < D^3 →
    ∃ c : frsCircuit K 2, c.cost ≤ C * (n₀+r+1)^d ∧
      ∀ points : Fin n₀ → Fin 3 → K, Function.Injective points →
        let Q := c.polynomial (frsFlattenPoints points)
        Q ≠ 0 ∧ frsTrivariateWeightedDegree Q k D ∧
        ∀ i, frsTrivariateMultiplicity (points i) Q r

def frsFlattenWindows {K : Type} {N m s : ℕ} [Field K]
    (hs : 1 ≤ s) (hsm : s ≤ m) (γ : K) (z : Fin N → Fin m → K) : Array K :=
  frsFlattenPoints (fun i : Fin (N*(m-s+1)) =>
    frsMultiPoint hs hsm γ z (finProdFinEquiv.symm i))

-- Lemma 4.1(i) uses the s-variable extension on the within-block windows.
def claim_25 : Prop :=
  ∃ C d : ℕ, 0 < C ∧
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
      (γ : K) (m s k D r : ℕ) (hs : 1 ≤ s) (hsm : s ≤ m),
      let N := frsBlockCount K m
      let n := N*m
      let n₀ := N*(m-s+1)
      let cst := Nat.factorial (s+1) * k^s * n₀ * (r+s).choose (s+1)
      orderOf γ = Fintype.card K-1 → 0 < k → k < n → 1 ≤ r → cst < D^(s+1) →
      ∃ c : frsCircuit K s, c.cost ≤ C * (n+r^s+1)^d ∧
        ∀ z : Fin N → Fin m → K,
          let Q := c.polynomial (frsFlattenWindows hs hsm γ z)
          Q ≠ 0 ∧ frsMultiWeight Q k D ∧
          ∀ i, frsMultiMultiplicity (frsMultiPoint hs hsm γ z i) Q r

noncomputable def frsPVSequence {K : Type} [Field K] [Fintype K]
    (γ : K) (f : K[X]) : ℕ → K[X]
  | 0 => f
  | j+1 => ((frsPVSequence γ f j) ^ Fintype.card K) %ₘ frsModulus γ

lemma frsScaledDegree {K : Type} [Field K] (f : K[X]) (u : K) :
    (frsScaleArgument f u).natDegree ≤ f.natDegree := by
  have h : (C u * X : K[X]).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le u 1
  exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left f.natDegree h)

lemma frsPVSequence_eq_shift {K : Type} [Field K] [Fintype K]
    (γ : K) (f : K[X]) (hγ : γ ≠ 0) (hord : orderOf γ = Fintype.card K-1)
    (hf : f.natDegree < Fintype.card K-1) (j : ℕ) :
    frsPVSequence γ f j = frsScaleArgument f (γ^j) := by
  induction j with
  | zero => simp [frsPVSequence,frsScaleArgument]
  | succ j ih =>
    rw [frsPVSequence,ih]
    let p := frsScaleArgument f (γ^j)
    let g := frsScaleArgument p γ
    have hmod := (prove_claim_16 K γ hγ hord).2 p ((frsScaledDegree f (γ^j)).trans_lt hf)
    have hE : (frsModulus γ).Monic := by
      unfold frsModulus
      apply monic_X_pow_sub_C
      have := Fintype.one_lt_card (α := K)
      omega
    have hgn : g.natDegree < (frsModulus γ).natDegree := by
      rw [frsModulus,natDegree_X_pow_sub_C]
      exact (frsScaledDegree p γ).trans_lt ((frsScaledDegree f (γ^j)).trans_lt hf)
    have hg : g %ₘ frsModulus γ = g :=
      (modByMonic_eq_self_iff hE).mpr (degree_lt_degree hgn)
    change (p ^ Fintype.card K) %ₘ frsModulus γ = frsScaleArgument f (γ^(j+1))
    rw [← modByMonic_eq_of_dvd_sub hE hmod]
    change g %ₘ frsModulus γ = frsScaleArgument f (γ^(j+1))
    rw [hg]
    unfold g p frsScaleArgument
    rw [Polynomial.comp_assoc, mul_comp, C_comp, X_comp, pow_succ, Polynomial.C_mul, mul_assoc]

def claim_6 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (γ : K) (m k : ℕ),
    let N := frsBlockCount K m
    0 < m → k < N*m → γ ≠ 0 → orderOf γ = Fintype.card K-1 →
    ∀ (f : K[X]), f.natDegree ≤ k → ∀ (j : Fin N) (l : Fin m),
      (frsPVSequence γ f l.val).eval (γ^(j.val*m)) = frsWord γ f N m j l

theorem prove_claim_6 : claim_6 := by
  intro K _ _ γ m k
  dsimp only
  intro _ hk hγ hord f hf j l
  have hn : frsBlockCount K m*m ≤ Fintype.card K-1 := Nat.div_mul_le_self _ _
  rw [frsPVSequence_eq_shift γ f hγ hord (hf.trans_lt (hk.trans_le hn)),
    frsScaleArgument,eval_comp,eval_mul,eval_C,eval_X,← pow_add,frsWord,Nat.add_comm l.val]

def frsMultiExponents (s k D : ℕ) :=
  {e : Fin (s+1) → ℕ // e 0 + k*(∑ j : Fin s, e j.succ) ≤ D}

noncomputable def frsMultiStarsBars (s D : ℕ) :
    frsMultiExponents s 1 D ≃ Sym (Fin (s+2)) D := by
  let withSlack : frsMultiExponents s 1 D ≃ {f : Fin (s+2) → ℕ // ∑ i, f i = D} :=
  { toFun := fun e => ⟨Fin.cases (D-∑ i, e.val i) e.val, by
      rw [Fin.sum_univ_succ]
      have he : (∑ i, e.val i) ≤ D := by
        rw [Fin.sum_univ_succ]
        simpa only [one_mul] using e.property
      exact Nat.sub_add_cancel he⟩
    invFun := fun f => ⟨fun i => f.val i.succ, by
      have hf := f.property
      rw [Fin.sum_univ_succ] at hf
      rw [one_mul, ← Fin.sum_univ_succ (fun i : Fin (s+1) => f.val i.succ)]
      omega⟩
    left_inv := fun _ => rfl
    right_inv := fun f => by
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      have hf := f.property
      rw [Fin.sum_univ_succ] at hf
      change D - (∑ j : Fin (s+1), f.val j.succ) = f.val 0
      omega }
  exact withSlack.trans (Sym.equivNatSumOfFintype (Fin (s+2)) D).symm

lemma frsMultiUnweightedCount (s D : ℕ) :
    Nat.card (frsMultiExponents s 1 D) = (D+s+1).choose (s+1) := by
  rw [Nat.card_congr (frsMultiStarsBars s D), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show s+2+D-1 = D+s+1 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

lemma frsMultiWeightedCountLower (s k D : ℕ) (hk : 0 < k) :
    (D+s+1).choose (s+1) ≤ Nat.card (frsMultiExponents s k D) * k^s := by
  let enc (e : frsMultiExponents s 1 D) : frsMultiExponents s k D × (Fin s → Fin k) :=
    (⟨Fin.cases (e.val 0) (fun j => e.val j.succ/k),by
        change e.val 0+k*(∑ j : Fin s, e.val j.succ/k) ≤ D
        rw [Finset.mul_sum]
        have hsum : (∑ j : Fin s, k*(e.val j.succ/k)) ≤ ∑ j : Fin s, e.val j.succ :=
          Finset.sum_le_sum fun j _ => by
            simpa [Nat.mul_comm] using Nat.div_mul_le_self (e.val j.succ) k
        exact (Nat.add_le_add_left hsum _).trans (by simpa using e.property)⟩,
      fun j => ⟨e.val j.succ%k,Nat.mod_lt _ hk⟩)
  have hinj : Function.Injective enc := by
    intro e f h
    apply Subtype.ext
    funext i
    refine Fin.cases (congrArg (fun p => p.1.val 0) h) (fun j => ?_) i
    have hq : e.val j.succ/k = f.val j.succ/k := congrArg (fun p => p.1.val j.succ) h
    have hr : e.val j.succ%k = f.val j.succ%k := congrArg (fun p => (p.2 j).val) h
    rw [← Nat.div_add_mod (e.val j.succ) k,hq,hr,Nat.div_add_mod]
  haveI : Finite (frsMultiExponents s 1 D) := Finite.of_equiv _ (frsMultiStarsBars s D).symm
  -- The weighted set injects into the unweighted set because k is positive.
  let unweight (e : frsMultiExponents s k D) : frsMultiExponents s 1 D :=
    ⟨e.val,by
      rw [one_mul]
      have he := e.property
      have hsum : (∑ j : Fin s, e.val j.succ) ≤ k*(∑ j : Fin s,e.val j.succ) := by
        simpa using Nat.mul_le_mul_right (∑ j : Fin s,e.val j.succ) (Nat.one_le_iff_ne_zero.mpr hk.ne')
      exact (Nat.add_le_add_left hsum _).trans he⟩
  haveI : Finite (frsMultiExponents s k D) :=
    Finite.of_injective unweight fun _ _ h =>
      Subtype.ext (congrArg (fun p : frsMultiExponents s 1 D => p.val) h)
  simpa [frsMultiUnweightedCount, Nat.card_prod, Nat.card_fun, Nat.card_fin] using
    Nat.card_le_card_of_injective enc hinj

lemma frsMultiExponents_finite (s k D : ℕ) (hk : 0 < k) :
    Finite (frsMultiExponents s k D) := by
  haveI : Finite (frsMultiExponents s 1 D) := Finite.of_equiv _ (frsMultiStarsBars s D).symm
  let f (e : frsMultiExponents s k D) : frsMultiExponents s 1 D :=
    ⟨e.val,by
      rw [one_mul]
      have he := e.property
      have hsum : (∑ j : Fin s,e.val j.succ) ≤ k*(∑ j : Fin s,e.val j.succ) := by
        simpa using Nat.mul_le_mul_right (∑ j : Fin s,e.val j.succ) (Nat.one_le_iff_ne_zero.mpr hk.ne')
      exact (Nat.add_le_add_left hsum _).trans he⟩
  exact Finite.of_injective f fun _ _ h =>
    Subtype.ext (congrArg (fun p : frsMultiExponents s 1 D => p.val) h)

noncomputable def frsMultiExponent {s k D : ℕ} (p : frsMultiExponents s k D) :
    Fin (s+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm p.val

lemma frsMultiExponent_injective (s k D : ℕ) : Function.Injective (@frsMultiExponent s k D) :=
  Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective

def claim_41_existence : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (s : ℕ) (points : Finset (Fin (s+1) → K)) (k D r : ℕ),
    0 < k → 1 ≤ r →
    Nat.factorial (s+1) * k^s * points.card * (r+s).choose (s+1) < D^(s+1) →
    ∃ Q : MvPolynomial (Fin (s+1)) K, Q ≠ 0 ∧ frsMultiWeight Q k D ∧
      ∀ v ∈ points, frsMultiMultiplicity v Q r

theorem prove_claim_41_existence : claim_41_existence := by
  classical
  intro K _ _ s points k D r hk hr hb
  let A := frsMultiExponents s k D
  let B := frsMultiExponents s 1 (r-1)
  letI : Finite A := frsMultiExponents_finite s k D hk
  letI : Finite B := frsMultiExponents_finite s 1 (r-1) (by decide)
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype B := Fintype.ofFinite _
  have hB : Fintype.card B = (r+s).choose (s+1) := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (frsMultiExponents s 1 (r-1)) = _
    rw [frsMultiUnweightedCount, show r-1+s+1 = r+s by omega]
  have hvol : D^(s+1) ≤ Nat.factorial (s+1)*(D+s+1).choose (s+1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have h := Nat.pow_sub_le_descFactorial (D+s+1) (s+1)
    rw [show D+s+1+1-(s+1) = D+1 by omega] at h
    exact (Nat.pow_le_pow_left (Nat.le_succ D) _).trans h
  have hdim : Fintype.card (points × B) < Fintype.card A := by
    have hA := frsMultiWeightedCountLower s k D hk
    change (D+s+1).choose (s+1) ≤ Nat.card A*k^s at hA
    rw [Nat.card_eq_fintype_card] at hA
    rw [Fintype.card_prod,Fintype.card_coe,hB]
    by_contra! he
    have hmul := Nat.mul_le_mul_right (k^s) he
    have hd := Nat.mul_le_mul_left (Nat.factorial (s+1)) (hA.trans hmul)
    apply hb.not_ge
    refine hvol.trans (hd.trans ?_)
    exact le_of_eq (by ring)
  let poly (a : A → K) := ∑ j : A, MvPolynomial.monomial (frsMultiExponent j) (a j)
  have hcoeff (a : A → K) (j : A) : (poly a).coeff (frsMultiExponent j) = a j := by
    unfold poly
    rw [MvPolynomial.coeff_sum,Finset.sum_eq_single j]
    · simp [MvPolynomial.coeff_monomial]
    · intro l _ hlj
      rw [MvPolynomial.coeff_monomial,if_neg]
      exact fun h => hlj ((frsMultiExponent_injective s k D) h)
    · simp
  let T (a : A → K) (i : points × B) :=
    (frsMultiShift i.1 (poly a)).coeff (frsMultiExponent i.2)
  have hnot : ¬ Function.Injective T := by
    intro h
    have hc := Fintype.card_le_of_injective T h
    simp only [Fintype.card_fun] at hc
    exact (pow_lt_pow_right₀ Fintype.one_lt_card hdim).not_ge hc
  obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hnot
  let Q := poly a-poly b
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro h
    apply hne
    funext j
    rw [← hcoeff a j,← hcoeff b j,sub_eq_zero.mp h]
  · intro e he
    have hneq := MvPolynomial.mem_support_iff.mp he
    by_contra! hbig
    have hz (a : A → K) : (poly a).coeff e = 0 := by
      unfold poly
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro hj
      subst e
      exact hbig.not_ge j.property
    apply hneq
    change (MvPolynomial.lcoeff K e) (poly a-poly b) = 0
    rw [map_sub]
    simp [MvPolynomial.lcoeff,hz]
  · intro v hv e he
    by_contra! hbad
    let j : B := ⟨e,by
      rw [one_mul, ← Fin.sum_univ_succ (fun i : Fin (s+1) => e i)]
      omega⟩
    have hej : frsMultiExponent j = e := Finsupp.equivFunOnFinite_symm_coe _
    have hT := congrFun hab (⟨v,hv⟩,j)
    change (frsMultiShift v (poly a)).coeff (frsMultiExponent j) =
      (frsMultiShift v (poly b)).coeff (frsMultiExponent j) at hT
    rw [hej] at hT
    apply (MvPolynomial.mem_support_iff.mp he)
    change (MvPolynomial.lcoeff K e) (MvPolynomial.bind₁
      (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) (poly a-poly b)) = 0
    rw [map_sub,map_sub]
    exact sub_eq_zero.mpr hT

noncomputable def frsRealCubeRoot (x : ℝ) : ℝ := x^(1/3 : ℝ)

lemma frsRealCubeRoot_cube {x : ℝ} (hx : 0 ≤ x) : (frsRealCubeRoot x)^3 = x := by
  unfold frsRealCubeRoot
  rw [← Real.rpow_mul_natCast hx]
  norm_num

lemma frsStrictCubeRoot_eq_floor_quotient (a b : ℕ) (hb : 0 < b) :
    ⌊frsRealCubeRoot ((a:ℝ)/b)⌋₊ + 1 = frsStrictCubeRoot (a/b) := by
  let n := frsStrictCubeRoot (a/b)
  have hupper : a/b < n^3 := frsStrictCubeRoot_spec _
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    rw [this] at hupper
    simp at hupper
  have hlower : (n-1)^3 ≤ a/b := by
    by_contra! h
    have hh := frsStrictCubeRoot_le h
    change n ≤ n-1 at hh
    omega
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have hnon : 0 ≤ (a:ℝ)/b := by positivity
  let x := frsRealCubeRoot ((a:ℝ)/b)
  have hx : 0 ≤ x := Real.rpow_nonneg hnon _
  have hc : x^3 = (a:ℝ)/b := frsRealCubeRoot_cube hnon
  have hlo : ((n-1:ℕ):ℝ) ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hx
    rw [hc]
    apply (le_div_iff₀ hbR).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le hb).mp hlower
  have hhi : x < (n:ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    rw [hc]
    apply (div_lt_iff₀ hbR).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp hupper
  have hf : ⌊x⌋₊ = n-1 := by
    apply (Nat.floor_eq_iff hx).mpr
    refine ⟨hlo,?_⟩
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn)),Nat.cast_one,sub_add_cancel]
    exact hhi
  change ⌊x⌋₊ + 1 = n
  omega

lemma frsTriAgreement_printed {N m k r : ℕ} (hN : 0 < N) (hm : 1 < m) (hr : 0 < r) :
    frsTriAgreement N m k r =
      ⌊(N:ℝ)*frsRealCubeRoot (((m:ℝ)*k/(((m:ℝ)-1)*((N*m:ℕ):ℝ)))^2*
        (1+1/(r:ℝ))*(1+2/(r:ℝ)))⌋₊+2 := by
  let W := frsTriWeight N k r
  let S := (m-1)*r
  have hS : 0 < S := Nat.mul_pos (by omega) hr
  have hmR : 1 < (m:ℝ) := by exact_mod_cast hm
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hrR : 0 < (r:ℝ) := by exact_mod_cast hr
  let n : ℝ := (N*m : ℕ)
  let v := ((m:ℝ)*k/(((m:ℝ)-1)*n))^2*(1+1/(r:ℝ))*(1+2/(r:ℝ))
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hW : 0 ≤ (W:ℝ)/((S^2:ℕ):ℝ) := by positivity
  have hc : frsRealCubeRoot ((W:ℝ)/((S^2:ℕ):ℝ)) = (N:ℝ)*frsRealCubeRoot v := by
    have h : (frsRealCubeRoot ((W:ℝ)/((S^2:ℕ):ℝ)))^3 = ((N:ℝ)*frsRealCubeRoot v)^3 := by
      rw [frsRealCubeRoot_cube hW]
      conv_rhs => rw [mul_pow,frsRealCubeRoot_cube hv]
      dsimp [W,S,frsTriWeight,v,n]
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
      field_simp <;> ring
    exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by
      unfold frsRealCubeRoot
      positivity) h.le) (le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0)
      (Real.rpow_nonneg hW _) h.symm.le)
  have hf := frsStrictCubeRoot_eq_floor_quotient W (S^2) (pow_pos hS 2)
  rw [hc] at hf
  change frsStrictCubeRoot (W/S^2)+1 = ⌊(N:ℝ)*frsRealCubeRoot v⌋₊+2
  omega

lemma frsCrossRadius_printed {n m k r e : ℕ} (hn : 0 < n) (hr : 0 < r) :
    frsCrossRadius n m k r e ↔
      (e:ℤ) < ⌊(n:ℝ)/((m:ℝ)+1) * (1 - frsRealCubeRoot (((k:ℝ)/n)^2*
        (1+1/(r:ℝ))*(1+2/(r:ℝ))))⌋ - 1 := by
  let v := ((k:ℝ)/n)^2*(1+1/(r:ℝ))*(1+2/(r:ℝ))
  let x := (n:ℝ)*frsRealCubeRoot v
  let b := (e+2)*(m+1)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hrR : 0 < (r:ℝ) := by exact_mod_cast hr
  have hmR : 0 < (m:ℝ)+1 := by positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hx : 0 ≤ x := mul_nonneg hnR.le (Real.rpow_nonneg hv _)
  have hc : x^3 = (n:ℝ)*(k:ℝ)^2*((r:ℝ)+1)*((r:ℝ)+2)/(r:ℝ)^2 := by
    dsimp only [x]
    rw [mul_pow,frsRealCubeRoot_cube hv]
    dsimp only [v]
    field_simp <;> ring
  have hp : ((e:ℤ) < ⌊(n:ℝ)/((m:ℝ)+1)*(1-frsRealCubeRoot v)⌋ - 1) ↔
      (b:ℝ) ≤ (n:ℝ)-x := by
    have ha : ((e:ℤ) < ⌊(n:ℝ)/((m:ℝ)+1)*(1-frsRealCubeRoot v)⌋ - 1) ↔
        (e:ℤ)+2 ≤ ⌊(n:ℝ)/((m:ℝ)+1)*(1-frsRealCubeRoot v)⌋ := by omega
    rw [ha,Int.le_floor,div_mul_eq_mul_div,le_div_iff₀ hmR]
    dsimp [x,b]
    push_cast
    constructor <;> intro h
    · nlinarith only [h]
    · nlinarith only [h]
  change frsCrossRadius n m k r e ↔
    ((e:ℤ) < ⌊(n:ℝ)/((m:ℝ)+1)*(1-frsRealCubeRoot v)⌋ - 1)
  rw [hp]
  constructor
  · intro h
    have hm : 0 ≤ ((n-b:ℕ):ℝ) := by positivity
    have ht : x ≤ ((n-b:ℕ):ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hm
      rw [hc]
      apply (div_le_iff₀ (pow_pos hrR _)).mpr
      exact_mod_cast h.2
    rw [Nat.cast_sub h.1] at ht
    linarith
  · intro h
    have hn' : b ≤ n := by exact_mod_cast (show (b:ℝ) ≤ (n:ℝ) by linarith)
    refine ⟨hn',?_⟩
    have ha : x ≤ ((n-b:ℕ):ℝ) := by rw [Nat.cast_sub hn']; linarith
    have hm := pow_le_pow_left₀ hx ha 3
    rw [hc,div_le_iff₀ (pow_pos hrR _)] at hm
    exact_mod_cast hm

structure frsFiniteDescription where
  K : Type
  field : Field K
  finite : Fintype K
  alphabetIndex : K ≃ Fin (@Fintype.card K finite)
  generator : K
  folding : ℕ
  degreeBound : ℕ

def frsFiniteDescription.q (d : frsFiniteDescription) : ℕ :=
  @Fintype.card d.K d.finite

def frsFiniteDescription.length (d : frsFiniteDescription) : ℕ :=
  (d.q-1)/d.folding

noncomputable def frsFiniteDescription.rate (d : frsFiniteDescription) : ℝ :=
  ((d.degreeBound+1:ℕ):ℝ)/((d.length*d.folding:ℕ):ℝ)

def frsFiniteDescription.valid (d : frsFiniteDescription) (p : ℕ) : Prop :=
  letI := d.field
  CharP d.K p ∧ orderOf d.generator = d.q-1 ∧ d.generator ≠ 0 ∧
  0 < d.folding ∧ d.degreeBound < d.length*d.folding

abbrev frsFiniteDescription.symbol (d : frsFiniteDescription) : Type :=
  Fin d.folding → d.K

abbrev frsFiniteDescription.word (d : frsFiniteDescription) : Type :=
  Fin d.length → d.symbol

noncomputable def frsFiniteDescription.code (d : frsFiniteDescription) : Finset d.word :=
  @frsFoldedCode d.K d.field d.finite d.generator d.length d.folding d.degreeBound

def frsFiniteDescription.symbolEncoding (d : frsFiniteDescription) (x : d.symbol) : List ℕ :=
  List.ofFn fun j => (d.alphabetIndex (x j)).val

def frsFiniteDescription.wordEncoding (d : frsFiniteDescription) (x : d.word) : List ℕ :=
  (List.ofFn fun i => d.symbolEncoding (x i)).flatten

def frsFiniteDescription.description (d : frsFiniteDescription) : List ℕ :=
  letI := d.field
  let id (x : d.K) := (d.alphabetIndex x).val
  let fieldTable (op : d.K → d.K → d.K) :=
    (List.ofFn fun i : Fin d.q =>
      List.ofFn fun j : Fin d.q => id (op (d.alphabetIndex.symm i) (d.alphabetIndex.symm j))).flatten
  [d.q, id 0, id 1, id d.generator, d.folding, d.degreeBound] ++
    fieldTable (·+·) ++ fieldTable (·*·)

def frsFiniteDescription.listInput (d : frsFiniteDescription)
    (S : Fin d.length → List d.symbol) : List ℕ :=
  d.description ++
    (List.ofFn fun i => (S i).length :: ((S i).map fun z => d.symbolEncoding z).flatten).flatten

def frsFiniteDescription.listOutput (d : frsFiniteDescription) (L : List d.word) : List ℕ :=
  L.length :: (L.map d.wordEncoding).flatten

def frsNatBits (xs : List ℕ) : List Bool :=
  xs.flatMap fun x => List.replicate x true ++ [false]

def frsRunsIn (machine : Turing.TM2ComputableAux Bool Bool) (time : ℕ)
    (input output : List ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime machine.tm
    (List.map machine.inputAlphabet.invFun (frsNatBits input))
    (some (List.map machine.outputAlphabet.invFun (frsNatBits output))) time)

noncomputable def frsListRecoveryAnswer (d : frsFiniteDescription) (ζ : ℝ)
    (S : Fin d.length → List d.symbol) (L : List d.word) : Prop := by
  classical
  exact L.Nodup ∧ ∀ c, c ∈ L ↔ c ∈ d.code ∧ ζ*d.length ≤
    ((Finset.univ.filter fun i => c i ∈ S i).card : ℝ)

def claim_33 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ℓ p : ℕ) (R ε : ℝ), 1 ≤ ℓ → p.Prime → 0 < R → R < 1 → 0 < ε →
    ∃ (family : ℕ → frsFiniteDescription)
      (constructionMachine decodeMachine : Turing.TM2ComputableAux Bool Bool)
      (N₀ Cbuild Cdecode dbuild ddecode : ℕ),
      (∀ B : ℕ, ∃ i, B ≤ (family i).length) ∧
      ∀ i, let d := family i
        d.valid p ∧ R ≤ d.rate ∧
        (N₀ ≤ d.length →
          ((d.q^d.folding:ℕ):ℝ) ≤ ((d.length:ℝ)/ε^2)^(C*frsListRecoveryAlphabetExponent ℓ R ε)) ∧
        frsRunsIn constructionMachine (Cbuild*(d.length+1)^dbuild) [i] d.description ∧
        ∀ S : Fin d.length → List d.symbol, (∀ j, (S j).Nodup ∧ (S j).length ≤ ℓ) →
          ∃ L : List d.word, frsListRecoveryAnswer d (R+ε) S L ∧
            L.length ≤ Cdecode*(d.length+1)^ddecode ∧
            frsRunsIn decodeMachine (Cdecode*(d.length+1)^ddecode) (d.listInput S) (d.listOutput L)

theorem refute_claim_33 : ¬ claim_33 := by
  rintro ⟨C,_,h⟩
  obtain ⟨family,_,_,N₀,_,_,_,_,hN,h⟩ := h 1 2 (1/2) (1/4)
    (by decide) Nat.prime_two (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨i,hi⟩ := hN N₀
  let d := family i
  have hd := h i
  have hfold : 0 < d.folding := hd.1.2.2.2.1
  have hq : 1 < d.q := by
    letI := d.field
    letI := d.finite
    exact Fintype.one_lt_card
  have ha : 1 < d.q^d.folding := one_lt_pow₀ hq hfold.ne'
  have hb := hd.2.2.1 hi
  simp [frsListRecoveryAlphabetExponent] at hb
  exact ha.not_ge (by exact_mod_cast hb)

def frsHardDecodeRuns (d : frsFiniteDescription) (machine : Turing.TM2ComputableAux Bool Bool)
    (ζ : ℝ) (time listLimit : ℕ) : Prop :=
  ∀ w : d.word, ∃ L : List d.word, L.length ≤ listLimit ∧
    frsListRecoveryAnswer d ζ (fun i => [w i]) L ∧
    frsRunsIn machine time (d.listInput (fun i => [w i])) (d.listOutput L)

def claim_18 : Prop :=
  ∀ R : ℝ, 0 < R → R < 1 →
    ∃ (Cfold : ℝ) (Ctime dtime : ℕ), 0 < Cfold ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (p : ℕ) (family : ℕ → frsFiniteDescription) (machine : Turing.TM2ComputableAux Bool Bool),
          p.Prime ∧ (∀ B, ∃ i, B ≤ (family i).length) ∧
          ∀ i, let d := family i
            let time := Ctime*(d.length+⌈1/ε⌉₊+1)^dtime
            d.valid p ∧ R ≤ d.rate ∧ (d.folding:ℝ) ≤ Cfold/ε ∧
              frsHardDecodeRuns d machine ((1+ε)*R^(2/3 : ℝ)) time time

noncomputable def frsHigherAgreement (d : frsFiniteDescription) (s r : ℕ) : ℝ :=
  (((d.length:ℝ)*d.degreeBound/((d.folding-s+1:ℕ):ℝ))^s *
    (∏ j ∈ Finset.Icc 1 s, (1+(j:ℝ)/r)))^(1/((s+1:ℕ):ℝ)) + 2

noncomputable def frsHigherDegree (N m k s r : ℕ) : ℕ :=
  ⌊(((k^s * (N*(m-s+1)) * (∏ j ∈ Finset.range (s+1), (r+j)):ℕ):ℝ))^
    (1/((s+1:ℕ):ℝ))⌋₊+1

noncomputable def frsHigherCertificate (d : frsFiniteDescription) (s r t : ℕ)
    (hs : 1 ≤ s) (hsm : s ≤ d.folding) (z : d.word) (L : List d.word) : Prop := by
  classical
  letI := d.field
  exact ∃ Q : MvPolynomial (Fin (s+1)) d.K,
    Q ≠ 0 ∧ frsMultiWeight Q d.degreeBound (frsHigherDegree d.length d.folding d.degreeBound s r) ∧
    (∀ i, frsMultiMultiplicity (frsMultiPoint hs hsm d.generator z i) Q r) ∧
    ∀ c, c ∈ L ↔ ∃ f : d.K[X], f.natDegree ≤ d.degreeBound ∧
      c = frsWord d.generator f d.length d.folding ∧
      frsMultiSubstitute Q d.generator f = 0 ∧
      t ≤ frsMatchingCoordinates c (fun i => {z i})

def claim_27 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∃ machine : Turing.TM2ComputableAux Bool Bool,
      ∀ (p : ℕ) (d : frsFiniteDescription) (s r t : ℕ)
        (hs : 1 ≤ s) (hsm : s ≤ d.folding),
        d.valid p → 1 ≤ r → t ≤ d.length → frsHigherAgreement d s r ≤ t →
        ∀ z : d.word, ∃ L : List d.word, L.Nodup ∧ L.length ≤ d.q^s ∧
          frsHigherCertificate d s r t hs hsm z L ∧
          frsListRecoveryAnswer d ((t:ℝ)/d.length) (fun i => [z i]) L ∧
          frsRunsIn machine ((d.length*d.folding)^(C*s))
            (s :: r :: t :: d.listInput (fun i => [z i])) (d.listOutput L)

def claim_28 : Prop :=
  ∀ R : ℝ, 0 < R → R < 1 →
    ∃ (Cfold : ℝ) (Ctime Csize Calphabet : ℕ), 0 < Cfold ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s : ℕ, 1 ≤ s →
        ∃ (p : ℕ) (family : ℕ → frsFiniteDescription) (machine : Turing.TM2ComputableAux Bool Bool),
          p.Prime ∧ (∀ B, ∃ i, B ≤ (family i).length) ∧
          ∀ i, let d := family i
            let n := d.length*d.folding
            d.valid p ∧ R ≤ d.rate ∧ (d.folding:ℝ) ≤ Cfold*s/δ ∧
              d.q^d.folding ≤ n^(Calphabet*d.folding) ∧
              frsHardDecodeRuns d machine ((1+δ)*R^((s:ℝ)/((s+1:ℕ):ℝ)))
                (n^(Ctime*s)) (n^(Csize*s))

noncomputable def frsCapacityTimeBound (N : ℕ) (C R ε : ℝ) : ℝ :=
  ((N:ℝ)/ε^2)^(C*Real.log (1/R)/ε)

def claim_29 : Prop :=
  ∃ Ctime Calphabet : ℝ, 0 < Ctime ∧ 0 < Calphabet ∧
    ∀ R ε : ℝ, 0 < R → R < 1 → 0 < ε →
      ∃ (p : ℕ) (family : ℕ → frsFiniteDescription)
        (buildMachine decodeMachine : Turing.TM2ComputableAux Bool Bool) (Cbuild dbuild : ℕ),
        p.Prime ∧ (∀ B, ∃ i, B ≤ (family i).length) ∧
        ∀ i, let d := family i
          let time := ⌊frsCapacityTimeBound d.length Ctime R ε⌋₊
          d.valid p ∧ R ≤ d.rate ∧
          ((d.q^d.folding:ℕ):ℝ) ≤ ((d.length:ℝ)/ε^2)^(Calphabet/ε^2) ∧
          frsRunsIn buildMachine (Cbuild*(d.length+1)^dbuild) [i] d.description ∧
          frsHardDecodeRuns d decodeMachine (R+ε) time time

structure frsFiniteCode where
  alphabetSize : ℕ
  length : ℕ
  messageCount : ℕ
  encode : Fin messageCount → Fin length → Fin alphabetSize
  encode_injective : Function.Injective encode

noncomputable def frsFiniteCode.code (d : frsFiniteCode) : Finset (Fin d.length → Fin d.alphabetSize) :=
  Finset.univ.image d.encode

noncomputable def frsFiniteCode.rate (d : frsFiniteCode) : ℝ :=
  frsRate d.code d.alphabetSize d.length

def frsFiniteCode.wordEncoding (d : frsFiniteCode) (w : Fin d.length → Fin d.alphabetSize) :
    List ℕ :=
  List.ofFn fun i => (w i).val

def frsFiniteCode.explicit (d : frsFiniteCode)
    (parameters encoder : Turing.TM2ComputableAux Bool Bool) (i time : ℕ) : Prop :=
  frsRunsIn parameters time [i] [d.alphabetSize,d.length,d.messageCount] ∧
  ∀ message, frsRunsIn encoder time [i,message.val] (d.wordEncoding (d.encode message))

def frsFiniteCode.decodes (d : frsFiniteCode) (decoder : Turing.TM2ComputableAux Bool Bool)
    (i : ℕ) (ρ : ℝ) (time : ℕ) : Prop :=
  ∀ w : Fin d.length → Fin d.alphabetSize,
    ∃ out : List (Fin d.length → Fin d.alphabetSize),
      out.Nodup ∧
      (∀ c, c ∈ out ↔ c ∈ d.code ∧ (frsOrdinaryErrors c w : ℝ) ≤ ρ*d.length) ∧
      frsRunsIn decoder time (i :: d.wordEncoding w)
        (out.length :: (out.map d.wordEncoding).flatten)

def frsFiniteCode.binaryLinear (d : frsFiniteCode) (h : d.alphabetSize = 2) : Prop :=
  let z : Fin d.length → Fin d.alphabetSize := fun _ => ⟨0,by omega⟩
  z ∈ d.code ∧ ∀ x ∈ d.code, ∀ y ∈ d.code,
    (fun i => ⟨((x i).val+(y i).val)%2,
      lt_of_lt_of_eq (Nat.mod_lt _ Nat.zero_lt_two) h.symm⟩) ∈ d.code

noncomputable def frsBinaryEntropy (x : ℝ) : ℝ :=
  (-x*Real.log x - (1-x)*Real.log (1-x))/Real.log 2

noncomputable def frsBinaryEntropyInverse (y : ℝ) : ℝ :=
  sInf {x | 0 ≤ x ∧ x ≤ 1/2 ∧ y ≤ frsBinaryEntropy x}

def claim_34 : Prop :=
  ∀ R r ε : ℝ, 0 < R → R < 1 → 0 < r → r < 1 → 0 < ε →
    ∃ (family : ℕ → frsFiniteCode)
      (parameters encoder decoder : Turing.TM2ComputableAux Bool Bool) (C d₀ : ℕ),
      (∀ B, ∃ i, B ≤ (family i).length) ∧
      ∀ i, let d := family i
        let time := C*(d.length+1)^d₀
        ∃ h : d.alphabetSize = 2,
          0 < d.length ∧ d.binaryLinear h ∧ R*r ≤ d.rate ∧
          d.explicit parameters encoder i time ∧
          d.decodes decoder i ((1-R)*frsBinaryEntropyInverse (1-r)-ε) time

def claim_36 : Prop :=
  ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
    ∀ R ε : ℝ, 0 < R → R < 1 → 0 < ε →
      ∃ (q : ℕ) (family : ℕ → frsFiniteCode)
        (parameters encoder decoder : Turing.TM2ComputableAux Bool Bool) (Ctime d₀ : ℕ),
        1 < q ∧ (ε ≤ ε₀ → (q:ℝ) ≤ (2:ℝ)^(C*Real.log (1/ε)/ε^4)) ∧
        (∀ B, ∃ i, B ≤ (family i).length) ∧
        ∀ i, let d := family i
          let time := Ctime*(d.length+1)^d₀
          d.alphabetSize = q ∧ 0 < d.length ∧ R ≤ d.rate ∧
          d.explicit parameters encoder i time ∧ d.decodes decoder i (1-R-ε) time

def frsRedistribute {Alphabet : Type} {N D : ℕ}
    (edges : (Fin N × Fin D) ≃ (Fin N × Fin D))
    (w : Fin N → Fin D → Alphabet) (j : Fin N) (i : Fin D) : Alphabet :=
  w (edges.symm (j,i)).1 (edges.symm (j,i)).2

lemma frsRedistribute_injective {Alphabet : Type} {N D : ℕ}
    (edges : (Fin N × Fin D) ≃ (Fin N × Fin D)) :
    Function.Injective (@frsRedistribute Alphabet N D edges) := by
  intro w v h
  funext j i
  have he := congrFun (congrFun h (edges (j,i)).1) (edges (j,i)).2
  simpa [frsRedistribute] using he

def claim_37 : Prop :=
  ∀ (Alphabet : Type) (N : ℕ) (edges : (Fin N × Fin 3) ≃ (Fin N × Fin 3))
    (w : Fin N → Fin 3 → Alphabet) (j : Fin N) (a b c : Fin N × Fin 3),
    edges a = (j,0) → edges b = (j,1) → edges c = (j,2) →
    frsRedistribute edges w j = ![w a.1 a.2,w b.1 b.2,w c.1 c.2]

theorem prove_claim_37 : claim_37 := by
  intro Alphabet N edges w j a b c ha hb hc
  have ha' : edges.symm (j,0) = a := (edges.symm_apply_eq).mpr ha.symm
  have hb' : edges.symm (j,1) = b := (edges.symm_apply_eq).mpr hb.symm
  have hc' : edges.symm (j,2) = c := (edges.symm_apply_eq).mpr hc.symm
  funext i
  fin_cases i <;> simp [frsRedistribute,ha',hb',hc']

def claim_38 : Prop :=
  ∀ (Alphabet : Type) [Fintype Alphabet] [DecidableEq Alphabet] (N D : ℕ)
    (edges : (Fin N × Fin D) ≃ (Fin N × Fin D))
    (code : Finset (Fin N → Fin D → Alphabet)),
    frsRate (code.image (frsRedistribute edges)) (Fintype.card Alphabet ^ D) N =
      frsRate code (Fintype.card Alphabet ^ D) N

theorem prove_claim_38 : claim_38 := by
  intro Alphabet _ _ N D edges code
  unfold frsRate
  rw [Finset.card_image_of_injective _ (frsRedistribute_injective edges)]

noncomputable def frsBadSmallBlocks {N n : ℕ} (votes : Fin N → Fin n → ℝ) (R ε : ℝ) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun j => votes i j < R+6*ε).card

noncomputable def frsGoodInner {N n : ℕ} (votes : Fin N → Fin n → ℝ) (R ε : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i => (R+4*ε)*n ≤ ∑ j, votes i j

def claim_39 : Prop :=
  ∀ (N n : ℕ) (R ε : ℝ) (votes : Fin N → Fin n → ℝ),
    0 < n → 0 ≤ R → 0 < ε → R+7*ε ≤ 1 →
    (∀ i j, 0 ≤ votes i j) →
    (∑ i, (frsBadSmallBlocks votes R ε i : ℝ)) ≤ ε^2*N*n →
    (1-ε)*N ≤ ((frsGoodInner votes R ε).card : ℝ)

theorem prove_claim_39 : claim_39 := by
  classical
  intro N n R ε votes hn hR he hcap hv hsum
  let bad := (Finset.univ : Finset (Fin N)).filter fun i =>
    ε*n < (frsBadSmallBlocks votes R ε i : ℝ)
  have hh : (bad.card : ℝ)*(ε*n) ≤ ∑ i ∈ bad, (frsBadSmallBlocks votes R ε i : ℝ) := by
    have h : (∑ i ∈ bad, ε*n) ≤ ∑ i ∈ bad, (frsBadSmallBlocks votes R ε i : ℝ) :=
      Finset.sum_le_sum fun i hi => ((Finset.mem_filter.mp hi).2).le
    simpa using h
  have hbad : (bad.card : ℝ) ≤ ε*N := by
    have hh' := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad)
      (fun i _ _ => show 0 ≤ (frsBadSmallBlocks votes R ε i : ℝ) from Nat.cast_nonneg _)).trans hsum
    have hp : 0 < ε*(n:ℝ) := mul_pos he (by exact_mod_cast hn)
    apply le_of_not_gt
    intro h
    have hm := mul_lt_mul_of_pos_right h hp
    nlinarith only [hh,hh',hm]
  have hsub : Finset.univ \ bad ⊆ frsGoodInner votes R ε := by
    intro i hi
    have hnum : (frsBadSmallBlocks votes R ε i : ℝ) ≤ ε*n := by
      simpa [bad] using (Finset.mem_sdiff.mp hi).2
    let good := (Finset.univ : Finset (Fin n)).filter fun j => ¬ votes i j < R+6*ε
    have hparts := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j => votes i j < R+6*ε)
    change frsBadSmallBlocks votes R ε i + good.card = (Finset.univ : Finset (Fin n)).card at hparts
    rw [Finset.card_univ,Fintype.card_fin] at hparts
    have hparts' : (frsBadSmallBlocks votes R ε i : ℝ)+(good.card:ℝ) = n := by exact_mod_cast hparts
    have hg : (1-ε)*n ≤ (good.card:ℝ) := by nlinarith only [hnum,hparts']
    have hf : 0 ≤ R+6*ε := by positivity
    have hlow : (good.card:ℝ)*(R+6*ε) ≤ ∑ j, votes i j := by
      have hs : (∑ j ∈ good, (R+6*ε)) ≤ ∑ j ∈ good, votes i j := by
        apply Finset.sum_le_sum
        intro j hj
        change j ∈ ((Finset.univ : Finset (Fin n)).filter fun j => ¬ votes i j < R+6*ε) at hj
        exact le_of_not_gt (Finset.mem_filter.mp hj).2
      exact (by simpa [mul_add] using hs : (good.card:ℝ)*(R+6*ε) ≤ ∑ j ∈ good, votes i j).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good) fun j _ _ => hv i j)
    have hmin : R+4*ε ≤ (1-ε)*(R+6*ε) := by
      have hprod := mul_nonneg he.le (show 0 ≤ 2-R-6*ε by linarith)
      nlinarith only [hprod]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 := mul_le_mul_of_nonneg_right hmin (show 0 ≤ (n:ℝ) from Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hg hf
    nlinarith only [h1,h2,hlow]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad),Finset.card_univ,Fintype.card_fin] at hc
  have hp : bad.card ≤ N := by simpa using Finset.card_le_univ bad
  have hreal : ((N-bad.card:ℕ):ℝ) ≤ ((frsGoodInner votes R ε).card:ℝ) := by exact_mod_cast hc
  rw [Nat.cast_sub hp] at hreal
  nlinarith only [hreal,hbad]

noncomputable def frsRemark41Across (m s : ℕ) (R : ℝ) : ℝ :=
  (m:ℝ)/((m+s-1:ℕ):ℝ) *
    (1-(R^s * (∏ j ∈ Finset.Icc 1 s, (1+(j:ℝ)/s)))^(1/((s+1:ℕ):ℝ)))

noncomputable def frsRemark41Inside (m s r : ℕ) (R : ℝ) : ℝ :=
  1-((((m:ℝ)*R)/((m-s+1:ℕ):ℝ))^s *
    (∏ j ∈ Finset.Icc 1 s, (1+(j:ℝ)/r)))^(1/((s+1:ℕ):ℝ))

def claim_30 : Prop :=
  (∀ (d : frsFiniteDescription) (p s r : ℕ), d.valid p → 1 ≤ s → s ≤ d.folding → 1 ≤ r →
    ∃ machine : Turing.TM2ComputableAux Bool Bool, ∃ time bound : ℕ,
      frsHardDecodeRuns d machine
        (1-max (frsRemark41Across d.folding s d.rate) (frsRemark41Inside d.folding s r d.rate))
        time bound) ∧
  ∀ m s r : ℕ, 1 ≤ s → s ≤ m → 1 ≤ r →
    ∃ R₀ : ℝ, R₀ < 1 ∧ ∀ R : ℝ, 0 < R → R₀ < R → R < 1 →
      frsRemark41Inside m s r R < frsRemark41Across m s R

lemma frsRemark41_counterrange {R : ℝ} (hR : (9/10 : ℝ) ≤ R) (hR1 : R ≤ 1) :
    frsRemark41Across 10 2 R < frsRemark41Inside 10 2 100 R := by
  have hI : Finset.Icc (1:ℕ) 2 = {1,2} := by decide
  have hA : frsRemark41Across 10 2 R =
      10/11 * (1-frsRealCubeRoot (3*R^2)) := by
    unfold frsRemark41Across frsRealCubeRoot
    rw [hI]
    norm_num
    ring_nf
  have hB : frsRemark41Inside 10 2 100 R =
      1-frsRealCubeRoot ((10*R/9)^2*(101/100)*(102/100)) := by
    unfold frsRemark41Inside frsRealCubeRoot
    rw [hI]
    norm_num
    ring_nf
  have hlow : (4/3:ℝ) < frsRealCubeRoot (3*R^2) := by
    apply lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg (by positivity) _)
    change (4/3:ℝ)^3 < frsRealCubeRoot (3*R^2)^3
    rw [frsRealCubeRoot_cube (by positivity)]
    have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ (9/10:ℝ)) hR 2
    nlinarith only [hsq]
  have hhi : frsRealCubeRoot ((10*R/9)^2*(101/100)*(102/100)) < (5/4:ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    rw [frsRealCubeRoot_cube (by positivity)]
    have hj : 0 ≤ R := by linarith
    have hs := pow_le_pow_left₀ hj hR1 2
    nlinarith only [hs]
  rw [hA,hB]
  linarith

theorem refute_claim_30 : ¬ claim_30 := by
  intro h
  obtain ⟨R₀,hR₀,h⟩ := h.2 10 2 100 (by decide) (by decide) (by decide)
  let R := max (9/10 : ℝ) ((R₀+1)/2)
  have hlo : (9/10 : ℝ) ≤ R := le_max_left _ _
  have hhigh : R < 1 := max_lt (by norm_num) (by linarith)
  have hlarge : R₀ < R := (show R₀ < (R₀+1)/2 by linarith).trans_le (le_max_right _ _)
  exact (frsRemark41_counterrange hlo hhigh.le).not_ge (h R (by linarith) hlarge hhigh).le

def claim_2 : Prop :=
  ∀ R : ℝ, 0 < R → R < 1 →
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ (p : ℕ) (family : ℕ → frsFiniteDescription)
          (decoder : Turing.TM2ComputableAux Bool Bool) (A d₀ N₀ : ℕ),
          p.Prime ∧ (∀ B,∃ i, B ≤ (family i).length) ∧
          ∀ i, let d := family i
            let time := A*(d.length+1)^d₀
            d.valid p ∧ R ≤ d.rate ∧
            (N₀ ≤ d.length → ((d.q^d.folding:ℕ):ℝ) ≤ (d.length:ℝ)^(C/ε)) ∧
            frsHardDecodeRuns d decoder (R+ε) time time

def claim_3 : Prop :=
  ∀ R : ℝ, 0 < R → R < 1 →
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (family : ℕ → frsFiniteCode) (decoder : Turing.TM2ComputableAux Bool Bool) (A d₀ : ℕ),
      (∀ B,∃ i, B ≤ (family i).length) →
      (∀ i, let d := family i
        1 < d.alphabetSize ∧ 0 < d.length ∧ R ≤ d.rate ∧
          d.decodes decoder i (1-R-ε) (A*(d.length+1)^d₀)) →
      ∃ N₀, ∀ i, N₀ ≤ (family i).length → (2:ℝ)^(c/ε) ≤ ((family i).alphabetSize:ℝ)

noncomputable def frsListRecoveryThreshold (d : frsFiniteDescription) (s r ℓ : ℕ) : ℝ :=
  ((((d.degreeBound:ℝ)/((d.folding-s+1:ℕ):ℝ))^s *
    (d.length:ℝ)*ℓ * (∏ j ∈ Finset.Icc 1 s, (1+(j:ℝ)/r)))^(1/((s+1:ℕ):ℝ))) + 2

def claim_32 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
    ∃ machine : Turing.TM2ComputableAux Bool Bool,
      ∀ p : ℕ, ∀ d : frsFiniteDescription, ∀ s r : ℕ, ∀ ζ : ℝ,
        d.valid p → 1 ≤ s → s ≤ d.folding → 1 ≤ r → 0 ≤ ζ → ζ ≤ 1 →
        frsListRecoveryThreshold d s r ℓ ≤ ζ*d.length →
        ∀ S : Fin d.length → List d.symbol, (∀ i, (S i).Nodup ∧ (S i).length ≤ ℓ) →
          ∃ L : List d.word, frsListRecoveryAnswer d ζ S L ∧
            L.length ≤ (d.length*d.folding*ℓ+1)^(C*s) ∧
            frsRunsIn machine ((d.length*d.folding*ℓ+1)^(C*s))
                (s :: r :: d.listInput S) (d.listOutput L)

def claim_35 : Prop :=
  ∃ c ε₀ Ctime Csize : ℝ, 0 < c ∧ 0 < ε₀ ∧ ε₀ < 1/2 ∧ 0 < Ctime ∧ 0 < Csize ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ (family : ℕ → frsFiniteCode)
        (parameters encoder decoder : Turing.TM2ComputableAux Bool Bool),
        (∀ B,∃ i, B ≤ (family i).length) ∧
        ∀ i, let d := family i
          let time := ⌊(d.length:ℝ)^(Ctime*Real.log (1/ε)/ε^2)⌋₊
          let listLimit := ⌊(d.length:ℝ)^(Csize*Real.log (1/ε)/ε)⌋₊
          ∃ h : d.alphabetSize = 2, 0 < d.length ∧ d.binaryLinear h ∧ c*ε^3 ≤ d.rate ∧
          d.explicit parameters encoder i time ∧ d.decodes decoder i (1/2-ε) time ∧
          frsOrdinaryListBound d.code (1/2-ε) listLimit

end Audit.A6051
