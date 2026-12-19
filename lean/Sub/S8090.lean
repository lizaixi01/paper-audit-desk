import Mathlib
import Audit.A7280

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8090

open Audit.A7280

open Polynomial Finset

variable {F : Type} [Field F] [CharZero F] {n : ℕ}

-- Parameterize by the actual critical points, including the first one.
noncomputable def criticalQ {A : Type} [CommRing A] (n : ℕ) (x : ℕ → A) : A[X] :=
  C (n:A) * ∏ i ∈ Icc 1 (n-1), (X-C (x i))

noncomputable def criticalValue (F : Type) [Field F] (n i : ℕ) : MvPolynomial ℕ F :=
  ∑ k ∈ range n, (criticalQ n (fun j => MvPolynomial.X j : ℕ → MvPolynomial ℕ F)).coeff k *
    MvPolynomial.C (((k:F)+1)⁻¹) * MvPolynomial.X i ^ (k+1)

omit [CharZero F] in
theorem mapQ (x : ℕ → F) (n : ℕ) :
    (criticalQ n (fun j => MvPolynomial.X j : ℕ → MvPolynomial ℕ F)).map
      (MvPolynomial.eval x) = criticalQ n x := by
  simp only [criticalQ,Polynomial.map_mul,Polynomial.map_prod,Polynomial.map_C,
    Polynomial.map_sub,Polynomial.map_X,MvPolynomial.eval_X]
  rw [map_natCast (MvPolynomial.eval x)]

omit [CharZero F] in
theorem evalCrit (x : ℕ → F) (n i : ℕ) :
    MvPolynomial.eval x (criticalValue F n i) =
      ∑ k ∈ range n, (criticalQ n x).coeff k * ((k:F)+1)⁻¹ * x i ^ (k+1) := by
  unfold criticalValue
  rw [map_sum]
  refine sum_congr rfl ?_
  intro k _
  rw [map_mul,map_mul,← coeff_map,mapQ,MvPolynomial.eval_C,map_pow,MvPolynomial.eval_X]

theorem scaledQa (x : ℕ → F) (hn : 2 ≤ n) :
    Qa n (fun i => if i=1 then (n:F)*x i else x i) = criticalQ n x := by
  have h' : (n:F) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h₁ : 1 ∈ Icc 1 (n-1) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have he : (Icc 1 (n-1)).erase 1 = Icc 2 (n-1) := by
    ext k
    simp only [mem_erase,mem_Icc]
    omega
  simp only [Qa,criticalQ,ite_true]
  rw [mul_div_cancel_left₀ _ h',← mul_prod_erase _ _ h₁,he,← mul_assoc]
  apply congrArg (C (n:F) * (X-C (x 1)) * ·)
  refine prod_congr rfl ?_
  intro k hk
  rw [ite_eq_right (show k ≠ 1 by rw [mem_Icc] at hk; omega)]

theorem valSpecializes (x : ℕ → F) (hn : 2 ≤ n) (i : ℕ) :
    valPt n (fun i => if i=1 then (n:F)*x i else x i) i =
      MvPolynomial.eval x (criticalValue F n i) := by
  have hn₀ : (n:F) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd : (criticalQ n x).natDegree+1 ≤ n := by
    unfold criticalQ
    have hp := natDegree_prod_le (Icc 1 (n-1)) (fun k => X-C (x k))
    simp only [natDegree_X_sub_C,sum_const,Nat.card_Icc,smul_eq_mul,mul_one] at hp
    have hh := natDegree_mul_le (p:=C (n:F)) (q:=∏ k ∈ Icc 1 (n-1), (X-C (x k)))
    rw [natDegree_C] at hh
    omega
  unfold valPt Pab
  rw [zero_add,scaledQa x hn,evalCrit]
  have he : (if i=1 then (if (1:ℕ) = 1 then (n:F)*x 1 else x 1)/n else
      (if i=1 then (n:F)*x i else x i)) = x i := by
    by_cases hi : i=1
    · subst i; simp [hn₀]
    · simp [hi]
  rw [he,antideriv,eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X,div_eq_mul_inv]
  apply sum_subset (range_mono hd)
  intro k _ hk
  rw [mem_range] at hk
  rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul,zero_mul]

-- To distinguish one pair, specialize one critical point to 1 and
-- all others to 0. Integrating the resulting two monomials suffices.
theorem distinctPolys {i j : ℕ} (hn : 2 ≤ n) (hi : i ∈ Icc 1 (n-1)) (hij : i ≠ j) :
    criticalValue F n i ≠ criticalValue F n j := by
  let a (k : ℕ) : F := if k=i then 1 else 0
  have hai : a i = 1 := ite_eq_left rfl
  have haj : a j = 0 := ite_eq_right hij.symm
  have hprod : (∏ k ∈ (Icc 1 (n-1)).erase i, (X - C (a k))) = X^(n-2) := by
    have hs : ((Icc 1 (n-1)).erase i).card = n-2 := by
      rw [card_erase_of_mem hi,Nat.card_Icc]
      omega
    calc
      _ = ∏ _k ∈ (Icc 1 (n-1)).erase i, (X : F[X]) := by
        refine prod_congr rfl ?_
        intro k hk
        simp [a,(mem_erase.mp hk).1]
      _ = _ := by rw [prod_const,hs]
  have hq : criticalQ n a = C (n:F)*X^(n-1) - C (n:F)*X^(n-2) := by
    rw [criticalQ,← mul_prod_erase _ _ hi,hprod,hai,map_one,
      show n-1=n-2+1 by omega,pow_succ]
    ring
  intro he
  have hv := congrArg (MvPolynomial.eval a) he
  rw [evalCrit,evalCrit,haj,hai] at hv
  simp only [zero_pow (Nat.succ_ne_zero _),mul_zero,sum_const_zero,one_pow,mul_one,
    hq,coeff_sub,coeff_C_mul_X_pow,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq',mem_range,ite_eq_left (show n-1<n by omega),ite_eq_left (show n-2<n by omega)] at hv
  have h₁ : ((n-1:ℕ):F)+1 = n := by
    rw [← Nat.cast_succ,show (n-1).succ = n by omega]
  have h₂ : ((n-2:ℕ):F)+1 = n-1 := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  rw [h₁,h₂] at hv
  have h₀ : (n:F) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hm : (n:F)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  field_simp at hv
  exact one_ne_zero (α:=F) (by linear_combination -hv)

theorem prove_claim_7 : Audit.A7280.claim_7 := by
  intro K _ _ k hk
  let s := (Icc 1 (k-1)).offDiag
  let D (p : ℕ × ℕ) := criticalValue K k p.1 - criticalValue K k p.2
  have hD : (∏ p ∈ s, D p) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro p hp
    obtain ⟨hi,_,hne⟩ := mem_offDiag.mp hp
    exact sub_ne_zero.mpr (distinctPolys hk hi hne)
  rw [Ne,MvPolynomial.funext_iff] at hD
  push Not at hD
  obtain ⟨a,ha⟩ := hD
  rw [map_prod,map_zero] at ha
  refine ⟨fun i => if i=1 then (k:K)*a i else a i,?_⟩
  intro i hi j hj hne
  have hh := prod_ne_zero_iff.mp ha (i,j) (mem_offDiag.mpr ⟨hi,hj,hne⟩)
  rw [valSpecializes a hk,valSpecializes a hk]
  exact sub_ne_zero.mp (by simpa only [D,map_sub] using hh)

end Sub.S8090
