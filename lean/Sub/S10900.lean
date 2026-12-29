import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Audit.A4011

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10900

open Polynomial Finset Audit.A4011 Filter
open scoped Topology BigOperators

noncomputable def pole (j : ℕ) : ℂ[X] := X + C ((j:ℂ)+1)
noncomputable def many (a : ℕ) (s : Finset ℕ) : ℂ[X] := ∏ j ∈ s, pole j ^ a
noncomputable def up (m : ℕ) (b : ℂ) : ℂ[X] := ∏ l ∈ range m, (X + C (b+l))
noncomputable def topPoly (a r n : ℕ) : ℂ[X] :=
  C ((n.factorial:ℂ)^(a-2*r)) * up (r*n) (-((r*n:ℕ):ℂ)+1) * up (r*n) (n+2)
noncomputable def piece (a n j k : ℕ) : ℂ[X] :=
  (pole j)^k * many a ((range (n+1)).erase j)
noncomputable def parts (a n : ℕ) (b : ℕ → ℕ → ℂ) : ℂ[X] :=
  ∑ j ∈ range (n+1), ∑ k ∈ range a, C (b j k) * piece a n j k

lemma pole_monic (j : ℕ) : (pole j).Monic := monic_X_add_C _
lemma many_monic (a : ℕ) (s : Finset ℕ) : (many a s).Monic :=
  monic_prod_of_monic _ _ fun j _ => (pole_monic j).pow a
lemma many_deg (a : ℕ) (s : Finset ℕ) : (many a s).natDegree = s.card * a := by
  unfold many
  rw [natDegree_prod_of_monic _ _ (fun i _ => (pole_monic i).pow a)]
  simp only [pole,natDegree_pow,natDegree_X_add_C,mul_one]
  simp

lemma piece_monic (a n j k : ℕ) : (piece a n j k).Monic :=
  ((pole_monic j).pow k).mul (many_monic _ _)
lemma piece_deg (a n j k : ℕ) (hj : j ∈ range (n+1)) :
    (piece a n j k).natDegree = k + n*a := by
  rw [piece,natDegree_mul ((pole_monic _).pow _).ne_zero (many_monic _ _).ne_zero,
      many_deg,card_erase_of_mem hj,card_range]
  simp only [pole,natDegree_pow,natDegree_X_add_C,mul_one]
  simp

lemma up_deg (m : ℕ) (b : ℂ) : (up m b).natDegree = m := by
  unfold up
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C]
  simp
lemma top_deg {a r n : ℕ} (ar : admissibleRivoal a r) :
    (topPoly a r n).natDegree + 1 < (n+1)*a := by
  have e := Nat.mul_le_mul_right n ar.2.le
  unfold topPoly
  apply lt_of_le_of_lt (Nat.add_le_add_right natDegree_mul_le _)
  apply lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.add_le_add_right natDegree_mul_le _) _)
  rw [Polynomial.natDegree_C,up_deg,up_deg]
  have an := ar.1
  have atwo := ar.2
  nlinarith

lemma parts_deg {a n : ℕ} (ha : 0 < a) (b : ℕ → ℕ → ℂ) :
    (parts a n b).natDegree ≤ (n+1)*a - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,piece_deg a n j k hj,Nat.succ_mul]
  have := mem_range.mp hk
  omega

lemma partial_decomposition {a r n : ℕ} (ar : admissibleRivoal a r) :
    ∃ b : ℕ → ℕ → ℂ, topPoly a r n = parts a n b := by
  let s := range (n+1)
  have cop : (↑s : Set ℕ).Pairwise fun i j => IsCoprime (pole i) (pole j) := by
    intro i _ j _ ne
    have h : -((i:ℂ)+1) ≠ -((j:ℂ)+1) := by simpa using ne
    simpa only [pole,map_neg,sub_neg_eq_add] using
      isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))
  obtain ⟨q,u,hu,h⟩ := Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow
    (topPoly a r n) (fun j (_ : j ∈ s) => pole_monic j) cop (fun _ => a)
  let b := fun (j k : ℕ) => if hk : k<a then (u j ⟨k,hk⟩).coeff 0 else (0:ℂ)
  have eq : topPoly a r n = q * many a s + parts a n b := by
    rw [h]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [← Fin.sum_univ_eq_sum_range (fun k => C (b j k) * piece a n j k)]
    apply sum_congr rfl
    intro k _
    have dat : (u j k).degree < 1 := by simpa only [pole,degree_X_add_C] using hu j hj k
    have de : (u j k).natDegree = 0 := by
      by_cases e : u j k = 0
      · simp [e]
      · exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
          ((natDegree_lt_iff_degree_lt e).mpr (by simpa using dat)))
    simp only [b,dite_eq_left k.isLt,Fin.eta,piece,← eq_C_of_natDegree_eq_zero de,mul_assoc]
    rfl
  refine ⟨b,?_⟩
  by_cases z : q=0
  · simpa [z] using eq
  have deg := top_deg (n:=n) ar
  have diff := natDegree_sub_le (topPoly a r n) (parts a n b)
  have ps := parts_deg (n:=n) (show 0<a by have:=ar.2;omega) b
  rw [eq_sub_iff_add_eq.mpr eq.symm |>.symm, natDegree_mul z (many_monic _ _).ne_zero,
      many_deg,show s.card=n+1 from card_range _] at diff
  omega

/- No term of order d-1 occurs in the numerator, so the simple residues sum to zero. -/
lemma total_residue {a r n : ℕ} (ar : admissibleRivoal a r)
    {b : ℕ → ℕ → ℂ} (he : topPoly a r n = parts a n b) :
    ∑ j ∈ range (n+1), b j (a-1) = 0 := by
  let h := (n+1)*a-1
  have low := top_deg (n:=n) ar
  have ha : 0 < a := by have := ar.2;omega
  have eq : (topPoly a r n).coeff h = 0 :=
    coeff_eq_zero_of_natDegree_lt (by unfold h;omega)
  rw [he,parts] at eq
  simp only [finsetSum_coeff,coeff_C_mul] at eq
  refine Eq.trans ?_ eq
  apply sum_congr rfl
  intro j hj
  have form : h = (a-1) + n*a := by unfold h;rw [Nat.succ_mul];omega
  rw [sum_eq_single_of_mem (a-1) (mem_range.mpr (by omega))]
  · rw [form,← piece_deg a n j (a-1) hj,(piece_monic _ _ _ _).coeff_natDegree,mul_one]
  · intro k hk ne
    have := mem_range.mp hk
    rw [coeff_eq_zero_of_natDegree_lt (by rw [piece_deg a n j k hj];omega),mul_zero]

lemma eval_up (m : ℕ) (b x : ℂ) : (up m b).eval x = rising (x+b) m := by
  simp only [up,eval_prod,eval_add,eval_X,eval_C,rising,add_assoc]
lemma eval_top (a r n : ℕ) (x : ℂ) :
    (topPoly a r n).eval x = rivoalNumerator a r n x := by
  simp only [topPoly,eval_mul,eval_C,eval_up,rivoalNumerator,sub_eq_add_neg,add_assoc]
lemma eval_pole (j : ℕ) (x : ℂ) : (pole j).eval x = x+j+1 := by
  rw [pole,eval_add,eval_X,eval_C,add_assoc]
lemma eval_many (a : ℕ) (s : Finset ℕ) (x : ℂ) :
    (many a s).eval x = ∏ j ∈ s, (x+j+1)^a := by
  simp only [many,eval_prod,eval_pow,eval_pole]

noncomputable def localPart (a j : ℕ) (b : ℕ → ℕ → ℂ) : ℂ[X] :=
  ∑ k ∈ range a, C (b j k) * pole j ^ k

lemma separate_pole {a r n j : ℕ} {b : ℕ → ℕ → ℂ}
    (he : topPoly a r n = parts a n b) (hj : j ∈ range (n+1)) :
    ∃ p : ℂ[X], topPoly a r n =
        localPart a j b * many a ((range (n+1)).erase j) + pole j ^ a * p := by
  let s := range (n+1)
  let f := fun l => localPart a l b * many a (s.erase l)
  have eq : parts a n b = ∑ l ∈ s, f l := by
    apply sum_congr rfl
    intro l _
    simp only [f,localPart,sum_mul,mul_assoc,piece,s]
  have dv : pole j ^ a ∣ ∑ l ∈ s.erase j, f l := by
    apply Finset.dvd_sum
    intro l hl
    have p : j ∈ s.erase l := mem_erase.mpr ⟨(mem_erase.mp hl).1.symm,hj⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i => pole i ^ a) p) _
  obtain ⟨p,hp⟩ := dv
  refine ⟨p,?_⟩
  rw [he,eq,← add_sum_erase _ f hj,hp]

lemma powers_at_center (x : ℂ) (k m : ℕ) :
    iteratedDeriv m (fun t => (t-x)^k) x =
      if k=m then (m.factorial:ℂ) else 0 := by
  rw [iteratedDeriv_comp_sub_const m (fun z : ℂ => z^k)]
  simp only [iteratedDeriv_pow,sub_self]
  rcases lt_trichotomy k m with h|h|h
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h,h.ne]
  · subst k
    simp [Nat.descFactorial_self]
  · simp [zero_pow (by omega : k-m ≠ 0),h.ne']

lemma local_coefficient (a j m : ℕ) (b : ℕ → ℕ → ℂ) (hm : m<a) :
    iteratedDeriv m (fun t => (localPart a j b).eval t) (-((j:ℂ)+1)) =
      b j m * m.factorial := by
  let x := -((j:ℂ)+1)
  have f : (fun t => (localPart a j b).eval t) =
      fun t => ∑ k ∈ range a, b j k * (t-x)^k := by
    funext t
    simp only [localPart,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_pole,x,
      sub_neg_eq_add,add_assoc]
  rw [f]
  change iteratedDeriv m _ x = _
  rw [iteratedDeriv_fun_sum (f:=fun k t => b j k * (t-x)^k)
    (fun k _ => by fun_prop)]
  simp only [iteratedDeriv_const_mul_field,powers_at_center]
  rw [sum_eq_single_of_mem m (mem_range.mpr hm)]
  · simp
  · intro k _ ne
    simp [ne]

lemma eval_many_ne {j n : ℕ} (a : ℕ) :
    (many a ((range (n+1)).erase j)).eval (-((j:ℂ)+1)) ≠ 0 := by
  rw [eval_many]
  apply Finset.prod_ne_zero_iff.mpr
  intro l hl
  apply pow_ne_zero
  have ne : (l:ℂ) ≠ j := by exact_mod_cast (mem_erase.mp hl).1
  rw [show -((j:ℂ)+1)+l+1 = l-(j:ℂ) by ring]
  exact sub_ne_zero.mpr ne

lemma term_vanish {x : ℂ} {g : ℂ → ℂ} {m a : ℕ}
    (hg : AnalyticAt ℂ g x) (hm : m<a) :
    iteratedDeriv m (fun t => (t-x)^a * g t) x = 0 := by
  rw [iteratedDeriv_fun_mul (f:=fun t => (t-x)^a) (by fun_prop) hg.contDiffAt]
  apply Finset.sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [powers_at_center,ite_eq_right (by omega : a ≠ i),mul_zero,zero_mul]

lemma coefficients_agree {a r n j m : ℕ} {b : ℕ → ℕ → ℂ}
    (he : topPoly a r n = parts a n b) (hj : j ∈ range (n+1)) (hm : m<a) :
    rivoalCoeff a r n (a-m) j = b j m := by
  let x := -((j:ℂ)+1)
  let H := many a ((range (n+1)).erase j)
  obtain ⟨p,hp⟩ := separate_pole he hj
  have nz : H.eval x ≠ 0 := eval_many_ne a
  have gh : AnalyticAt ℂ (fun t => p.eval t / H.eval t) x :=
    (p.differentiable.analyticAt x).div (H.differentiable.analyticAt x) nz
  have eh : (fun t : ℂ => rivoalNumerator a r n t /
      (∏ l ∈ (range (n+1)).erase j, (t+l+1)^a)) =ᶠ[𝓝 x]
      (fun t => (localPart a j b).eval t + (t-x)^a * (p.eval t/H.eval t)) := by
    filter_upwards [(H.differentiable.continuous.continuousAt (x:=x)).eventually_ne nz] with t ht
    rw [← eval_top,← eval_many,hp,eval_add,eval_mul,eval_mul,eval_pow,eval_pole]
    change (_ * H.eval t + _)/H.eval t = _
    rw [add_div,mul_div_cancel_right₀ _ ht,mul_div_assoc]
    simp only [x,sub_neg_eq_add,add_assoc]
  have hl : AnalyticAt ℂ (fun t => (localPart a j b).eval t) x :=
    (localPart a j b).differentiable.analyticAt x
  have hg : AnalyticAt ℂ (fun t => (t-x)^a * (p.eval t/H.eval t)) x :=
    ((analyticAt_id.sub analyticAt_const).pow _).mul gh
  unfold rivoalCoeff
  rw [Nat.sub_sub_self hm.le]
  change iteratedDeriv m _ x / _ = _
  rw [eh.iteratedDeriv_eq,iteratedDeriv_fun_add hl.contDiffAt hg.contDiffAt,
    term_vanish gh hm,add_zero,local_coefficient a j m b hm,
    mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero m)]

lemma sum_simple_zero {a r n : ℕ} (ar : admissibleRivoal a r) :
    ∑ j ∈ range (n+1), rivoalCoeff a r n 1 j = 0 := by
  obtain ⟨b,hb⟩ := partial_decomposition (n:=n) ar
  refine Eq.trans ?_ (total_residue ar hb)
  apply sum_congr rfl
  intro j hj
  have := ar.2
  simpa only [Nat.sub_sub_self (show 1 ≤ a by omega)] using
    coefficients_agree hb hj (show a-1<a by omega)

lemma linear_ne (k j : ℕ) : (k:ℂ)+j+1 ≠ 0 := by
  exact_mod_cast (by omega : k+j+1≠0)

lemma single_fraction {a n j : ℕ} (k m : ℕ) (c : ℂ)
    (hj : j ∈ range (n+1)) (hm : m < a) :
    (C c * piece a n j m).eval (k:ℂ) /
        (∏ l ∈ range (n+1), ((k:ℂ)+l+1)^a) = c / ((k:ℂ)+j+1)^(a-m) := by
  have nz : (∏ l ∈ (range (n+1)).erase j, ((k:ℂ)+l+1)^a) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (linear_ne k l))
  rw [eval_mul,eval_C,piece,eval_mul,eval_many,eval_pow,eval_pole,
    ← mul_prod_erase _ (fun l : ℕ => ((k:ℂ)+l+1)^a) hj,← mul_assoc,mul_div_mul_right _ _ nz]
  have e : ((k:ℂ)+j+1)^a = ((k:ℂ)+j+1)^(a-m)*((k:ℂ)+j+1)^m := by
    rw [← pow_add,Nat.sub_add_cancel hm.le]
  rw [e,mul_div_mul_right _ _ (pow_ne_zero _ (linear_ne k j))]

lemma expanded {a r n : ℕ} (ar : admissibleRivoal a r) (k : ℕ) :
    rivoalTerm a r n 1 k =
      ∑ i ∈ range a, ∑ j ∈ range (n+1),
        rivoalCoeff a r n (i+1) j / ((k:ℂ)+j+1)^(i+1) := by
  obtain ⟨b,hb⟩ := partial_decomposition (n:=n) ar
  have den : rising ((k:ℂ)+1) (n+1)^a =
      ∏ l ∈ range (n+1), ((k:ℂ)+l+1)^a := by
    rw [rising,prod_pow]
    congr 1
    exact prod_congr rfl fun l _ => by ring
  rw [rivoalTerm,one_zpow,mul_one,rivoalRational,den,← eval_top,hb,
      parts,eval_finsetSum,Finset.sum_div,Finset.sum_comm (s:=range a)]
  apply sum_congr rfl
  intro j hj
  rw [eval_finsetSum,Finset.sum_div,← sum_range_reflect
    (fun i => rivoalCoeff a r n (i+1) j / ((k:ℂ)+j+1)^(i+1))]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [single_fraction k i _ hj h,show a-1-i+1=a-i by omega,coefficients_agree hb hj h]

lemma reflect_top (a r n : ℕ) (z : ℂ) :
    rivoalNumerator a r n (-((n:ℂ)+2)-z) = rivoalNumerator a r n z := by
  unfold rivoalNumerator
  rw [rivoal_rising_reflect _ (r*n),rivoal_rising_reflect (-((n:ℂ)+2)-z+n+2) (r*n)]
  have h : (-1:ℂ)^(r*n) * (-1:ℂ)^(r*n) = 1 := by rw [← mul_pow];simp
  rw [show 1 - (-((n:ℂ)+2)-z-↑(r*n)+1) - ↑(r*n) = z+n+2 by ring,
      show 1 - (-((n:ℂ)+2)-z+n+2) - ↑(r*n) = z-↑(r*n)+1 by ring]
  linear_combination (n.factorial:ℂ)^(a-2*r) * rising (z-↑(r*n)+1) (r*n)
    * rising (z+n+2) (r*n) * h

lemma reflect_den {n j : ℕ} (hn : Even n) (hj : j ≤ n) (a : ℕ) (z : ℂ) :
    (∏ l ∈ (range (n+1)).erase (n-j), (-((n:ℂ)+2)-z+l+1)^a) =
      ∏ l ∈ (range (n+1)).erase j, (z+l+1)^a := by
  trans ∏ l ∈ (range (n+1)).erase j, (-(z+l+1))^a
  · apply prod_bij (fun l _ => n-l)
    · intro l hl
      simp only [mem_erase,mem_range] at *
      omega
    · intro l hl m hm
      simp only [mem_erase,mem_range] at *
      omega
    · intro m hm
      simp only [mem_erase,mem_range] at *
      exact ⟨n-m,by omega, by omega⟩
    · intro l hl
      have h := mem_range.mp (mem_erase.mp hl).2
      rw [Nat.cast_sub (show l ≤ n by omega)]
      congr 1
      ring
  · simp only [← neg_one_mul (z+_+1)]
    rw [prod_pow,prod_pow,prod_mul_distrib,prod_const,
      card_erase_of_mem (mem_range.mpr (show j < n+1 by omega)),card_range,
      Nat.add_sub_cancel,hn.neg_one_pow,one_mul]

lemma even_cancel {a n i : ℕ} (r : ℕ) (hn : Even n) (ha : Odd a)
    (hi : Even i) (le : i ≤ a) :
    ∑ j ∈ range (n+1), rivoalCoeff a r n i j = 0 := by
  let f := fun (j : ℕ) (t : ℂ) => rivoalNumerator a r n t /
    (∏ l ∈ (range (n+1)).erase j, (t+l+1)^a)
  have reflect (j : ℕ) (hj : j ≤ n) :
      rivoalCoeff a r n i j = -rivoalCoeff a r n i (n-j) := by
    have eq : f j = fun z => f (n-j) (-((n:ℂ)+2)-z) := by
      funext z
      unfold f
      rw [reflect_top,reflect_den hn hj]
    change iteratedDeriv (a-i) (f j) _ / _ = -(iteratedDeriv (a-i) (f (n-j)) _ / _)
    rw [eq,iteratedDeriv_comp_const_sub]
    simp only [smul_eq_mul,(Nat.Odd.sub_even le ha hi).neg_one_pow,neg_one_mul,neg_div]
    rw [Nat.cast_sub hj,show -((n:ℂ)+2) - (-(j+1)) = -((n:ℂ)-j+1) by ring]
  have eq : (∑ j ∈ range (n+1), rivoalCoeff a r n i j) =
      -(∑ j ∈ range (n+1), rivoalCoeff a r n i j) := by
    conv_rhs => rw [← sum_range_reflect,← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    simpa using reflect j (Nat.le_of_lt_succ (mem_range.mp hj))
  apply (mul_eq_zero.mp (show (2:ℂ)*_ = 0 from by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr eq)).resolve_left
  norm_num

/- Shift the finite sums first. Only after cancelling the whole simple
   residue do we pass to a limit. In particular no divergent sum is split. -/
noncomputable def inverseTerm (p k : ℕ) : ℂ := (((k:ℂ)+1)^p)⁻¹
noncomputable def invBlock (p N : ℕ) : ℂ := ∑ k ∈ range N, inverseTerm p k
noncomputable def lastBlock (p N j : ℕ) : ℂ := ∑ k ∈ range j, inverseTerm p (N+k)

lemma shift_blocks (p N j : ℕ) :
    ∑ k ∈ range N, inverseTerm p (k+j) = invBlock p N - invBlock p j + lastBlock p N j := by
  have h := sum_range_add (inverseTerm p) j N
  rw [Nat.add_comm j N,sum_range_add] at h
  simp only [Nat.add_comm j] at h
  unfold invBlock lastBlock
  linear_combination -h

lemma end_tends_zero (p j : ℕ) (hp : 0<p) :
    Tendsto (fun N => lastBlock p N j) atTop (𝓝 0) := by
  have h : Tendsto (inverseTerm p) atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => 1/((n:ℂ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    unfold inverseTerm
    simpa only [one_div,inv_pow,zero_pow hp.ne'] using t.pow p
  have hs := tendsto_finsetSum (f:=fun k (N:ℕ) => inverseTerm p (N+k))
    (a:=fun _ => (0:ℂ)) (range j) fun i _ => h.comp (tendsto_add_atTop_nat i)
  simpa [lastBlock] using hs

lemma inv_summable {p : ℕ} (hp : 1<p) : Summable (inverseTerm p) := by
  rw [← summable_norm_iff]
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hp)
  have hpos (n : ℕ) : |(n:ℝ)+1| = (n:ℝ)+1 := abs_of_nonneg (by positivity)
  simpa [inverseTerm,hpos,norm_pow,one_div,← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add] using h

lemma weighted_limit (p n : ℕ) (hp : 0<p) (w : ℕ → ℂ)
    (zero : p=1 → ∑ j ∈ range (n+1), w j = 0) :
    Tendsto (fun N => ∑ j ∈ range (n+1), ∑ k ∈ range N,
        w j * inverseTerm p (k+j)) atTop
      (𝓝 ((∑ j ∈ range (n+1), w j) * zetaPositive p -
        ∑ j ∈ range (n+1), w j * invBlock p j)) := by
  let s := range (n+1)
  have main : Tendsto (fun N => (∑ j ∈ s, w j) * invBlock p N) atTop
      (𝓝 ((∑ j ∈ s, w j) * zetaPositive p)) := by
    by_cases e : p=1
    · rw [show (∑ j ∈ s, w j) = 0 from zero e]
      simp
    · exact tendsto_const_nhds.mul (inv_summable (p:=p) (by omega)).hasSum.tendsto_sum_nat
  have tail : Tendsto (fun N => ∑ j ∈ s, w j * lastBlock p N j) atTop (𝓝 0) := by
    have t := tendsto_finsetSum (f:=fun j N => w j * lastBlock p N j)
      (a:=fun _ => (0:ℂ)) s (fun j _ =>
        by simpa using (end_tends_zero p j hp).const_mul (w j))
    simpa using t
  have ht := (main.sub_const (∑ j ∈ s, w j * invBlock p j)).add tail
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards with N
  simp only [← Finset.mul_sum,shift_blocks,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    Finset.sum_mul,s]

lemma keep_odd (F : ℕ → ℂ) (d : ℕ) (h : F 1 = 0)
    (he : ∀ i, i<d → F (2*(i+1))=0) :
    ∑ i ∈ range (2*d+1), F (i+1) = ∑ i ∈ range d, F (2*(i+1)+1) := by
  induction d with
  | zero => simp [h]
  | succ d ih =>
    rw [show 2*(d+1)+1 = 2*d+1+1+1 by omega,
      sum_range_succ,sum_range_succ,ih (fun i hi => he i (by omega)),
      sum_range_succ _ d,show 2*d+1+1=2*(d+1) by omega,he d (by omega),add_zero]

lemma odd_part {a r n : ℕ} (ar : admissibleRivoal a r) (hn : Even n) (ha : Odd a) :
    (∑ i ∈ range a, (∑ j ∈ range (n+1), rivoalCoeff a r n (i+1) j) *
      zetaPositive (i+1)) =
    ∑ i ∈ range ((a-1)/2), rivoalP a r n (2*(i+1)+1) 1 * zetaPositive (2*(i+1)+1) := by
  let F := fun i => (∑ j ∈ range (n+1), rivoalCoeff a r n i j) * zetaPositive i
  have h0 : F 1 = 0 := by unfold F;rw [sum_simple_zero ar,zero_mul]
  have de : a = 2*((a-1)/2)+1 := by obtain ⟨k,hk⟩ := ha;omega
  have he (i : ℕ) (hi : i<(a-1)/2) : F (2*(i+1)) = 0 := by
    unfold F
    rw [even_cancel r hn ha (even_two_mul _) (by omega),zero_mul]
  have t := keep_odd F _ h0 he
  rw [← de] at t
  simpa [F,rivoalP] using t

lemma correction_part (a r n : ℕ) :
    -(∑ i ∈ range a, ∑ j ∈ range (n+1), rivoalCoeff a r n (i+1) j *
        invBlock (i+1) j) = rivoalP a r n 0 1 := by
  unfold rivoalP
  simp only [ite_true,one_pow,one_div]
  rw [neg_inj]
  apply sum_congr rfl
  intro i _
  rw [sum_range_succ']
  simp [invBlock,inverseTerm]

theorem prove_claim_9 : Audit.A4011.claim_9 := by
  intro a r n ar hn ha _
  let f := fun (i j : ℕ) => rivoalCoeff a r n (i+1) j
  have h := tendsto_finsetSum (range a) (fun i (_ : i ∈ range a) =>
    weighted_limit (i+1) n (Nat.succ_pos i) (f i)
      (fun h => by
        have hi : i=0 := by omega
        subst i
        exact sum_simple_zero ar))
  have hs := (Audit.A4011.prove_claim_7 a r n 1 ar (by simp)).hasSum.tendsto_sum_nat
  have link : (fun N => ∑ k ∈ range N, rivoalTerm a r n 1 k) =
      fun N => ∑ i ∈ range a, ∑ j ∈ range (n+1), ∑ k ∈ range N,
        f i j * inverseTerm (i+1) (k+j) := by
    funext N
    simp only [expanded ar,f,inverseTerm,Nat.cast_add,div_eq_mul_inv]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [link] at hs
  have eq := tendsto_nhds_unique hs h
  unfold f at eq
  rw [sum_sub_distrib,odd_part ar hn ha,sub_eq_add_neg,correction_part] at eq
  exact eq.trans (add_comm _ _)

end Sub.S10900
