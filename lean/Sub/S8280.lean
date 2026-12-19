import Mathlib
import Audit.A3004

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8280

open Audit.A3004

open Finset Polynomial

variable {F : Type} [Field F] {n : ℕ} {x : Fin n → F}

noncomputable def kernelPoly (x : Fin n → F) : F[X] :=
  (∏ i, (1 - C (x i) * X)) - ∏ i, (C (x i) - X)

theorem kernelDegree (x : Fin n → F) : (kernelPoly x).natDegree ≤ n := by
  have hd (f : Fin n → F[X]) (h : ∀ i, (f i).natDegree ≤ 1) :
      (∏ i, f i).natDegree ≤ n := by
    apply (natDegree_prod_le _ _).trans
    simpa using (sum_le_sum (s:=(univ:Finset (Fin n))) (fun i _ => h i))
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply hd
    intro i
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  apply hd
  intro i
  exact (natDegree_sub_le _ _).trans (by simp)

theorem kernelValue (x : Fin n → F) (t : F) :
    (kernelPoly x).eval t = (∏ i, (1 - x i*t)) - ∏ i, (x i-t) := by
  simp only [kernelPoly,eval_sub,eval_prod,eval_C,eval_X,eval_mul,eval_one]

-- Interpolate the quotient by X+1. The numerator vanishes at -1,
-- so the quotient has degree strictly below the number of variables.
theorem kernelQuotient (x : Fin n → F) :
    ∃ g : F[X], kernelPoly x = (X-C (-1))*g ∧ g.degree < (n:WithBot ℕ) := by
  have hd : X-C (-1:F) ∣ kernelPoly x := by
    rw [dvd_iff_isRoot,IsRoot.def,kernelValue]
    simp [add_comm]
  obtain ⟨g,hg⟩ := hd
  refine ⟨g,hg,?_⟩
  by_cases ht : g = 0
  · simp [ht]
  have he := kernelDegree x
  rw [hg,natDegree_mul (X_sub_C_ne_zero _) ht,natDegree_X_sub_C] at he
  exact degree_le_natDegree.trans_lt (by exact_mod_cast (show g.natDegree < n by omega))

theorem initialValue {g : F[X]} (hg : kernelPoly x = (X-C (-1))*g) :
    g.eval 0 = 1 - ∏ i, x i := by
  have he := kernelValue x 0
  rw [hg] at he
  simpa using he

theorem nodeValue {g : F[X]} (hg : kernelPoly x = (X-C (-1))*g)
    (i : Fin n) (ht : x i ≠ -1) :
    g.eval (x i) = (1-x i) * ∏ j ∈ univ.erase i, (1-x j*x i) := by
  have he := kernelValue x (x i)
  have hz : (∏ j, (x j-x i)) = 0 := prod_eq_zero (mem_univ i) (sub_self _)
  rw [hg,eval_mul,eval_sub,eval_X,eval_C,hz,sub_zero,
    ← mul_prod_erase _ (fun j => 1-x j*x i) (mem_univ i)] at he
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
  rw [he]
  ring

theorem basisValue (x : Fin n → F) (i : Fin n) :
    (Lagrange.basis univ x i).eval 0 =
      (∏ j ∈ univ.erase i, x j) / (∏ j ∈ univ.erase i, (x j-x i)) := by
  rw [Lagrange.basis,eval_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro j _
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_C,eval_X,zero_sub,
    div_eq_mul_inv,← neg_sub (x i) (x j),inv_neg]
  ring

noncomputable def weightAt (x : Fin n → F) (i : Fin n) : F :=
  ((1-x i)*∏ j ∈ univ.erase i, (1-x j*x i)) *
    ((∏ j ∈ univ.erase i, x j) / ∏ j ∈ univ.erase i, (x j-x i))

theorem weightSum (hi : Function.Injective x) (hm : ∀ i, x i ≠ -1) :
    (∑ i, weightAt x i) = 1 - ∏ i, x i := by
  obtain ⟨g,hg,hd⟩ := kernelQuotient x
  have hh := Lagrange.eq_interpolate (s:=univ) hi.injOn (f:=g) (by simpa using hd)
  have he := congrArg (Polynomial.eval (0:F)) hh
  rw [initialValue hg,Lagrange.interpolate_apply,eval_finsetSum] at he
  apply Eq.trans _ he.symm
  exact sum_congr rfl (fun i _ => by rw [eval_mul,eval_C,nodeValue hg i (hm i),basisValue];rfl)

theorem eraseViaFin (f : Fin (n+1) → F) (i : Fin (n+1)) :
    ∏ j ∈ univ.erase i, f j = ∏ j, f (i.succAbove j) := by
  symm
  apply prod_bij (fun j _ => i.succAbove j)
  · exact fun j _ => mem_erase.mpr ⟨i.succAbove_ne j,mem_univ _⟩
  · exact fun _ _ _ _ h => i.succAboveEmb.injective h
  · intro j hj
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (mem_erase.mp hj).1
    exact ⟨k,mem_univ _,hk⟩
  exact fun _ _ => rfl

noncomputable def upperProduct (f : F → F → F) (x : Fin n → F) :=
  ∏ i, ∏ j ∈ Ioi i, f (x i) (x j)

theorem upperAll (f : F → F → F) (x : Fin n → F) :
    upperProduct f x = ∏ i, ∏ j, if i < j then f (x i) (x j) else 1 := by
  apply prod_congr rfl
  intro i _
  rw [← prod_filter]
  exact prod_congr (by ext; simp) (fun _ _ => rfl)

theorem upperFirst (f : F → F → F) (x : Fin (n+1) → F) :
    upperProduct f x = (∏ j : Fin n, f (x 0) (x j.succ)) * upperProduct f (x ∘ Fin.succ) := by
  rw [upperProduct,Fin.prod_univ_succ,Fin.Ioi_zero_eq_map,prod_map]
  simp only [Fin.Ioi_succ,prod_map,Fin.coe_succEmb,upperProduct,Function.comp_apply]

-- Removing one variable separates the factors that involve it.
theorem upperDrop (f : F → F → F) (hf : ∀ a b, f a b = f b a)
    (x : Fin (n+1) → F) (i : Fin (n+1)) :
    upperProduct f x = (∏ j : Fin n, f (x (i.succAbove j)) (x i)) *
      upperProduct f (x ∘ i.succAbove) := by
  let h (a b : Fin (n+1)) := if a<b then f (x a) (x b) else 1
  have he (a : Fin (n+1)) : ∏ b, h a b = h a i * ∏ j, h a (i.succAbove j) :=
    Fin.prod_univ_succAbove _ _
  have hc (j : Fin n) : h i (i.succAbove j) * h (i.succAbove j) i = f (x (i.succAbove j)) (x i) := by
    rcases lt_or_gt_of_ne (i.succAbove_ne j) with h'|h'
    · simp [h,h',not_lt.mpr h'.le]
    simp [h,h',not_lt.mpr h'.le,hf (x i)]
  rw [upperAll,upperAll]
  change (∏ a, ∏ b, h a b) = _
  rw [Fin.prod_univ_succAbove (fun a => ∏ b, h a b) i,he i,
    show h i i=1 by simp [h],one_mul]
  have hd : (∏ j, ∏ b, h (i.succAbove j) b) =
      (∏ j, h (i.succAbove j) i) *
        (∏ j, ∏ k, h (i.succAbove j) (i.succAbove k)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => he _
  rw [hd,← mul_assoc,← prod_mul_distrib]
  refine congrArg₂ (·*·) (prod_congr rfl fun j _ => hc j) ?_
  simp only [h,Fin.succAbove_lt_succAbove_iff,Function.comp_apply]

noncomputable def vand (x : Fin n → F) := upperProduct (fun a b => b-a) x

noncomputable def divisor (x : Fin n → F) :=
  (∏ i, (1-x i)) * upperProduct (fun a b => 1-a*b) x

theorem divisorDrop (x : Fin (n+1) → F) (i : Fin (n+1)) :
    divisor x = ((1-x i) * ∏ j ∈ univ.erase i, (1-x j*x i)) *
      divisor (x ∘ i.succAbove) := by
  rw [divisor,divisor,upperDrop _ (fun a b => by rw [mul_comm a b]) x i,
    eraseViaFin,Fin.prod_univ_succAbove (fun j => 1-x j) i]
  simp only [Function.comp_apply]
  ring

structure Admissible (x : Fin n → F) : Prop where
  distinct : Function.Injective x
  notMinus : ∀ i, x i ≠ -1
  noUnit : ∀ S : Finset (Fin n), S.Nonempty → ∏ i ∈ S, x i ≠ 1

theorem Admissible.drop {x : Fin (n+1) → F} (h : Admissible x) (i : Fin (n+1)) :
    Admissible (x ∘ i.succAbove) := by
  refine ⟨h.distinct.comp i.succAboveEmb.injective,fun _ => h.notMinus _,?_⟩
  intro S hs
  have he := h.noUnit (S.map i.succAboveEmb) hs.map
  rw [prod_map] at he
  exact he

theorem Admissible.factor (h : Admissible x) (i : Fin n) :
    (1-x i)*∏ j ∈ univ.erase i, (1-x j*x i) ≠ 0 := by
  have ha : x i ≠ 1 := by simpa using h.noUnit {i} (by simp)
  apply mul_ne_zero (sub_ne_zero.mpr ha.symm)
  apply prod_ne_zero_iff.mpr
  intro j hj
  have he : x j*x i ≠ 1 := by
    simpa [prod_pair (mem_erase.mp hj).1] using h.noUnit {j,i} (by simp)
  exact sub_ne_zero.mpr he.symm

theorem vandNonzero (h : Function.Injective x) : vand x ≠ 0 := by
  unfold vand upperProduct
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  exact fun j hj => sub_ne_zero.mpr (h.ne (mem_Ioi.mp hj).ne')

theorem vandPerm (x : Fin n → F) (π : Equiv.Perm (Fin n)) :
    vand (x ∘ π) = ((Equiv.Perm.sign π : ℤ):F) * vand x := by
  unfold vand upperProduct
  rw [← Matrix.det_vandermonde,← Matrix.det_vandermonde]
  have ht : Matrix.vandermonde (x ∘ π) = (Matrix.vandermonde x).submatrix π id := by
    ext i j
    simp [Matrix.vandermonde_apply]
  rw [ht,Matrix.det_permute]

noncomputable def staircase (x : Fin n → F) :=
  (∏ i, x i ^ (i.val+1)) / ∏ i, (1-∏ j ∈ Ici i, x j)

theorem topStep (x : Fin (n+1) → F) :
    staircase x = ((∏ i, x i)/(1-∏ i, x i)) * staircase (x ∘ Fin.succ) := by
  have h₁ : (∏ i, x i ^ (i.val+1)) =
      (∏ i, x i)*(∏ i : Fin n, x i.succ ^ (i.val+1)) := by
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ x,mul_assoc,← prod_mul_distrib]
    simp only [Fin.val_zero,zero_add,pow_one,Fin.val_succ]
    exact congrArg _ (prod_congr rfl fun _ _ => pow_succ' _ _)
  have h₂ : (∏ i, (1-∏ j ∈ Ici i, x j)) =
      (1-∏ i, x i) * ∏ i : Fin n, (1-∏ j ∈ Ici i, x j.succ) := by
    rw [Fin.prod_univ_succ]
    have hi (i : Fin n) : Ici i.succ = (Ici i).map (Fin.succEmb n) := by
      ext j
      cases j using Fin.cases <;> simp
    simp only [show Ici (0:Fin (n+1)) = univ by ext;simp,hi,prod_map,Fin.coe_succEmb]
  rw [staircase,h₁,h₂,mul_div_mul_comm]
  rfl

-- Dividing by the alternating Vandermonde factor turns the signed
-- sum into an ordinary sum, which can be grouped by the first index.
noncomputable def normalized (x : Fin n → F) :=
  ∑ π : Equiv.Perm (Fin n), staircase (x ∘ π) / vand (x ∘ π)

noncomputable def deletedDiff (x : Fin n → F) (i : Fin n) :=
  ∏ j ∈ univ.erase i, (x j-x i)

theorem groupTerm (x : Fin (n+2) → F) (i : Fin (n+2)) (σ : Equiv.Perm (Fin (n+1))) :
    let π := Equiv.Perm.decomposeFin'Symm i σ
    staircase (x ∘ π) / vand (x ∘ π) =
      ((∏ j, x j)/(1-∏ j, x j)) *
        ((staircase ((x ∘ i.succAbove) ∘ σ) / vand ((x ∘ i.succAbove) ∘ σ)) /
          deletedDiff x i) := by
  intro π
  have htail : (x ∘ π) ∘ Fin.succ = (x ∘ i.succAbove) ∘ σ := rfl
  have hdiff : (∏ j : Fin (n+1), ((x ∘ π) j.succ - (x ∘ π) 0)) = deletedDiff x i := by
    rw [deletedDiff,eraseViaFin]
    exact Equiv.prod_comp σ (fun j => x (i.succAbove j)-x i)
  have hv : vand (x ∘ π) = deletedDiff x i * vand ((x ∘ i.succAbove) ∘ σ) := by
    rw [vand,upperFirst,hdiff,htail]
    rfl
  rw [topStep,hv,htail,show (∏ j, (x ∘ π) j) = ∏ j, x j from Equiv.prod_comp π x]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem groupByFirst (x : Fin (n+2) → F) :
    normalized x = ((∏ i, x i)/(1-∏ i, x i)) *
      ∑ i, normalized (x ∘ i.succAbove) / deletedDiff x i := by
  rw [normalized,← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [normalized,sum_div,mul_sum]
  exact sum_congr rfl (fun σ _ => groupTerm x i σ)

theorem missingTerm {x : Fin (n+1) → F} (h : Admissible x) (i : Fin (n+1)) :
    ((∏ j, (x ∘ i.succAbove) j) / divisor (x ∘ i.succAbove)) / deletedDiff x i =
      weightAt x i / divisor x := by
  rw [weightAt,deletedDiff,divisorDrop x i,eraseViaFin x i]
  let t := (1-x i) * ∏ j ∈ univ.erase i, (1-x j*x i)
  have ht : t ≠ 0 := h.factor i
  rw [mul_div_mul_left _ _ ht]
  simp only [Function.comp_apply,div_eq_mul_inv]
  ring

theorem normalizeEval (h : Admissible x) :
    normalized x = (∏ i, x i) / divisor x := by
  induction n with
  | zero => simp [normalized,staircase,vand,upperProduct,divisor]
  | succ n ih =>
    cases n with
    | zero =>
      rw [normalized,sum_eq_single_of_mem 1 (mem_univ _)]
      · simp [staircase,vand,upperProduct,divisor]
      intro π _ hπ
      exact (hπ (Equiv.ext fun i => Fin.ext (by omega))).elim
    | succ n =>
      have hd : 1 - (∏ i, x i) ≠ 0 :=
        sub_ne_zero.mpr (h.noUnit univ univ_nonempty).symm
      rw [groupByFirst]
      have he (i : Fin (n+2)) : normalized (x ∘ i.succAbove) / deletedDiff x i =
          weightAt x i / divisor x := by
        rw [ih (h.drop i)]
        exact missingTerm h i
      simp_rw [he]
      rw [← sum_div,weightSum h.distinct h.notMinus,← mul_div_assoc,div_mul_cancel₀ _ hd]

theorem signedIdentity (h : Admissible x) :
    (∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ):F)*staircase (x ∘ π)) =
      ((∏ i, x i)*vand x)/divisor x := by
  have hv := vandNonzero h.distinct
  apply Eq.trans (b:=normalized x * vand x)
  · rw [normalized,sum_mul]
    apply sum_congr rfl
    intro π _
    rw [vandPerm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hp|hp
    · simp [hp,hv]
    simp [hp,div_neg,hv]
  rw [normalizeEval h,div_mul_eq_mul_div]

abbrev IssaiRing (n : ℕ) := MvPolynomial (Fin n) ℚ
abbrev IssaiField (n : ℕ) := FractionRing (IssaiRing n)

noncomputable def scalarX (i : Fin n) : IssaiField n :=
  algebraMap (IssaiRing n) (IssaiField n) (MvPolynomial.X i)

theorem variableConditions (n : ℕ) : Admissible (scalarX (n:=n)) := by
  let f := algebraMap (IssaiRing n) (IssaiField n)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  let atZero := MvPolynomial.eval (fun _ : Fin n => (0:ℚ))
  constructor
  · exact hf.comp MvPolynomial.X_injective
  · intro i he
    change f (MvPolynomial.X i) = -1 at he
    rw [← map_one f,← map_neg] at he
    have h := congrArg atZero (hf he)
    simp [atZero] at h
  intro S hs he
  change (∏ i ∈ S, f (MvPolynomial.X i)) = 1 at he
  rw [← map_prod,← map_one f] at he
  obtain ⟨i,hi⟩ := hs
  have h := congrArg atZero (hf he)
  rw [map_prod,map_one,prod_eq_zero hi (MvPolynomial.eval_X i)] at h
  exact zero_ne_one h

theorem prove_claim_14 : Audit.A3004.claim_14 := by
  intro n f t
  let x := scalarX (n:=n)
  apply Eq.trans (b:=∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π:ℤ):IssaiField n) *
    staircase (x ∘ π))
  · apply sum_congr rfl
    intro π _
    refine congrArg (fun a => ((Equiv.Perm.sign π:ℤ):IssaiField n)*a) ?_
    simp only [t,f,permActRat,map_div₀,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      AlgEquiv.coe_toRingEquiv,permActPoly,MvPolynomial.renameEquiv_apply,map_prod,map_pow,map_sub,
      map_one,MvPolynomial.rename_X,staircase,x,scalarX,Function.comp_apply]
  rw [signedIdentity (variableConditions n)]
  simp only [f,map_mul,map_prod,map_sub,map_one,vandermondePoly,vand,upperProduct,divisor,scalarX]

end Sub.S8280
