import Mathlib
import Audit.A3624

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8347

open Audit.A3624

open Finset Filter

-- Expose a marked point of an r-set, delete it and forget that the smaller
-- set avoided that point. All weights are nonnegative.
private noncomputable def subsetWeight {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ B ∈ kneserVerts n k, ∏ x ∈ B, w x

private lemma erase_weight {n : ℕ} {w : Fin n → ℝ} (hw : ∀ x, 0 ≤ w x) (k : ℕ) (x : Fin n) :
    (∑ B ∈ (kneserVerts n (k+1)).filter (fun B => x ∈ B), ∏ y ∈ B, w y) ≤
       w x * subsetWeight w k := by
  let S := (kneserVerts n (k+1)).filter (fun B => x ∈ B)
  let f (B : Finset (Fin n)) := B.erase x
  have hs : S.image f ⊆ kneserVerts n k := by
    intro C hC
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hC
    obtain ⟨hB,hx⟩ := mem_filter.mp hB
    apply mem_powersetCard.mpr
    exact ⟨subset_univ _,by rw [show f B = B.erase x from rfl,card_erase_of_mem hx,
      (mem_powersetCard.mp hB).2,Nat.add_sub_cancel]⟩
  have hinj : Set.InjOn f (S : Set (Finset (Fin n))) := by
    intro B hB C hC he
    have hi := congrArg (insert x) he
    simpa only [f,insert_erase (mem_filter.mp hB).2,insert_erase (mem_filter.mp hC).2] using hi
  calc
    _ = w x * ∑ C ∈ S.image f, ∏ y ∈ C, w y := by
      rw [sum_image hinj,mul_sum]
      apply sum_congr rfl
      intro B hB
      exact (mul_prod_erase B w (mem_filter.mp hB).2).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => prod_nonneg fun y _ => hw y) (hw x)

private lemma weight_step {n : ℕ} {w : Fin n → ℝ} (hw : ∀ x, 0 ≤ w x) (k : ℕ) :
    ((k:ℝ)+1) * subsetWeight w (k+1) ≤ (∑ x, w x) * subsetWeight w k := by
  rw [sum_mul]
  apply le_trans _ (sum_le_sum (fun x _ => erase_weight hw k x))
  apply le_of_eq
  simp only [sum_filter]
  rw [sum_comm]
  unfold subsetWeight
  rw [mul_sum]
  apply sum_congr rfl
  intro B hB
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    (mem_powersetCard.mp hB).2,Nat.cast_add,Nat.cast_one]

private lemma weight_bound {n r : ℕ} {w : Fin n → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hr : 0 < r) (hn : r ≤ n)
    (hc : (∑ x, w x) ≤ (1 + 1/(r:ℝ))*((n:ℝ)-r)) :
    subsetWeight w r ≤ Real.exp 1 * n.choose r := by
  let a : ℝ := 1 + 1/(r:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have aux (k : ℕ) (hk : k ≤ r) : subsetWeight w k ≤ a^k*n.choose k := by
    induction k with
    | zero => simp [subsetWeight,kneserVerts]
    | succ k ih =>
      have hkr : k ≤ r := by omega
      have hkn := hkr.trans hn
      have hi := ih hkr
      have hk' : (k:ℝ) ≤ r := by exact_mod_cast hkr
      have hsum : (∑ x, w x) ≤ a*((n:ℝ)-k) :=
        hc.trans (mul_le_mul_of_nonneg_left (by linarith) ha.le)
      have hj : ((n.choose (k+1):ℕ):ℝ) * (k+1:ℝ) = n.choose k * ((n:ℝ)-k) := by
        have := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
        simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_sub hkn] using this
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k+1)
      apply (weight_step hw k).trans
      have h0 : 0 ≤ subsetWeight w k := sum_nonneg fun _ _ => prod_nonneg fun x _ => hw x
      have h1 := sum_nonneg (s := univ) (fun x _ => hw x)
      apply (mul_le_mul hsum hi h0 (h1.trans hsum)).trans
      rw [pow_succ]
      linarith [congrArg (fun z : ℝ => a*a^k*z) hj]
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h : a ≤ Real.exp (1/(r:ℝ)) := by
    unfold a
    linarith [Real.add_one_le_exp (1/(r:ℝ))]
  have hp := pow_le_pow_left₀ ha.le h r
  rw [← Real.exp_nat_mul,mul_one_div_cancel hr'.ne'] at hp
  exact (aux r le_rfl).trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))

private lemma large_logs {x r : ℝ} (hx : 0 < x) (hr : 2 ≤ r) (hu : r ≤ Real.log x)
    (ht : 1000000 ≤ Real.log x) :
    100*(Real.log x)^4 ≤ Real.sqrt x ∧ 20*(Real.log x)^2 ≤ x ∧
    Real.log r ≤ Real.log x / 100 := by
  have hlo : 0 < Real.log x := by linarith
  have hh := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ Real.log x/2) 5
  rw [Real.exp_half,Real.exp_log hx] at hh
  norm_num [Nat.factorial] at hh
  have h4 : 100*(Real.log x)^4 ≤ Real.sqrt x := by
    linarith [show 0 ≤ Real.log x ^ 4 by positivity,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (Real.log x)^4)]
  have hsq := Real.sq_sqrt hx.le
  have hlo' : 1 ≤ Real.log x := by linarith
  have h2 := pow_le_pow_right₀ hlo' (by decide : 2 ≤ 4)
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hlo)
  rw [Real.log_sqrt hlo.le] at hs
  have hu' := Real.log_le_log (by linarith : 0 < r) hu
  have hk : 1000 ≤ Real.sqrt (Real.log x) := by
    have := Real.sqrt_nonneg (Real.log x)
    nlinarith [Real.sq_sqrt hlo.le]
  refine ⟨h4,?_,?_⟩
  · nlinarith [sq_nonneg (Real.sqrt x - 1)]
  · nlinarith [Real.sq_sqrt hlo.le]

private lemma binom_large {n r : ℕ} (hr : 2 ≤ r) (hn : 2*r ≤ n) :
    n - 1 ≤ bigN n r := by
  have aux (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ (n-1)/2) :
      n - 1 ≤ (n-1).choose k := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k h hk =>
      exact (hk (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  exact aux (r-1) (by omega) (by omega)

private lemma choose_ratio {n r : ℕ} (hr : 2 ≤ r) (hn : 2*r ≤ n) :
    ((n.choose r):ℝ) ≤ n*(bigN n r:ℝ) := by
  have he := Nat.add_one_mul_choose_eq (n-1) (r-1)
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at he
  have h : n.choose r ≤ n*bigN n r :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < r)).trans he.ge
  exact_mod_cast h

private lemma threshold_bounds {n r : ℕ} {ε : ℝ} (hε : 0 < ε) (he : ε < 1/2)
    (hr : 2 ≤ r) (hr' : (r:ℝ) ≤ Real.log n) (hn : 2 ≤ n) (ht : 1000000 ≤ Real.log n) :
    2*r ≤ n ∧ 0 < bigN n r ∧ 100*(Real.log n)^4 ≤ Real.sqrt n ∧
    (1+ε)*pcFun n r ≤ 1 ∧
    99/100*((r:ℝ)+1)*Real.log n ≤ (1+ε)*pcFun n r*bigN n r := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨h4,h2,hl⟩ := large_logs hn' hr2 hr' ht
  have hs : 2*r ≤ n := by
    have : 2*(r:ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hb := binom_large hr hs
  have hN : 0 < bigN n r := by omega
  have hN' : (0:ℝ) < bigN n r := by exact_mod_cast hN
  have hb' : (n:ℝ)-1 ≤ bigN n r := by
    have := Nat.cast_le (α := ℝ) |>.mpr hb
    rwa [Nat.cast_sub (by omega),Nat.cast_one] at this
  let a := ((r:ℝ)+1)*Real.log n - r*Real.log r
  have h0 : (0:ℝ) ≤ Real.log n := by linarith
  have h1 : 99/100*((r:ℝ)+1)*Real.log n ≤ a := by
    unfold a
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r)]
  have h3 : a ≤ 2*(Real.log n)^2 := by
    unfold a
    linarith [mul_nonneg (Nat.cast_nonneg r) (Real.log_nonneg (by linarith : (1:ℝ) ≤ r)),
      mul_le_mul_of_nonneg_right hr' h0,show Real.log n ≤ Real.log n ^ 2 by nlinarith]
  have ha : 0 ≤ a := le_trans (by positivity) h1
  have heq : pcFun n r = a / bigN n r := rfl
  refine ⟨hs,hN,h4,?_,?_⟩
  · rw [heq,← mul_div_assoc,div_le_iff₀ hN']
    linarith [mul_le_mul_of_nonneg_right he.le ha,show 1 ≤ Real.log n ^ 2 by nlinarith]
  · rw [heq,← mul_div_assoc,div_mul_cancel₀ _ hN'.ne']
    linarith [mul_nonneg hε.le ha]

private lemma sum_degrees (dbl : claim_16) {n r : ℕ} {A : Finset (Finset (Fin n))}
    (ha : A ⊆ kneserVerts n r) (hc : A.card = bigN n r) :
    (∑ x : Fin n, (starDeg A x:ℝ)) = (r:ℝ)*bigN n r := by
  have he := dbl n r A (fun B hB => (mem_powersetCard.mp (ha hB)).2)
  rw [hc] at he
  unfold starDeg
  exact_mod_cast he

private lemma dense_iff {n r : ℕ} {A : Finset (Finset (Fin n))} {x : Fin n}
    (hN : 0 < bigN n r) (ht : 1000000 ≤ Real.log n) :
    x ∈ DA n r A ↔ (bigN n r:ℝ) ≤ starDeg A x * Real.log n ^ 2 := by
  have h : 0 < Real.log n := by linarith
  have hn' : (0:ℝ) < bigN n r := by exact_mod_cast hN
  unfold DA
  rw [mem_filter, and_iff_right (mem_univ _)]
  change Real.log n ^ (-(2:ℝ)) ≤ _ ↔ _
  rw [Real.rpow_neg h.le,
    Real.rpow_two,← one_div,div_le_div_iff₀ (by positivity) hn',one_mul]

private lemma dense_size (dbl : claim_16) {n r : ℕ} {A : Finset (Finset (Fin n))}
    (ha : A ⊆ kneserVerts n r) (hc : A.card = bigN n r)
    (hN : 0 < bigN n r) (hr : (r:ℝ) ≤ Real.log n) (ht : 1000000 ≤ Real.log n) :
    ((DA n r A).card:ℝ) ≤ Real.log n ^ 3 := by
  let D := DA n r A
  have h1 : (∑ _x ∈ D, (bigN n r:ℝ)) ≤ ∑ x ∈ D, starDeg A x * Real.log n ^ 2 :=
    sum_le_sum fun x hx => (dense_iff hN ht).mp hx
  rw [sum_const,nsmul_eq_mul,← sum_mul] at h1
  have h2 : (∑ x ∈ D, (starDeg A x:ℝ)) ≤ ∑ x : Fin n, (starDeg A x:ℝ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  rw [sum_degrees dbl ha hc] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hN : (0:ℝ) < bigN n r)
  exact h1.trans ((mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans_eq (by ring))

private lemma star_energy (dbl : claim_16) {n r : ℕ} {A : Finset (Finset (Fin n))}
    (ha : A ⊆ kneserVerts n r) (hc : A.card = bigN n r) (hN : 0 < bigN n r)
    (hr : (r:ℝ) ≤ Real.log n) (ht : 1000000 ≤ Real.log n)
    (hd : ∀ x, (starDeg A x:ℝ) ≤ bigN n r / ((r:ℝ)+1)) :
    (∑ x : Fin n, (starDeg A x:ℝ)^2) ≤ (bigN n r:ℝ)^2/100 +
      ((bigN n r:ℝ)/(r+1))*(∑ x ∈ DA n r A, (starDeg A x:ℝ)) := by
  let D := DA n r A
  let N : ℝ := bigN n r
  have h0 : 0 < Real.log n := by linarith
  have h1 : (∑ x ∈ D, (starDeg A x:ℝ)^2) ≤ (N/(r+1))*(∑ x ∈ D, (starDeg A x:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hd x) (Nat.cast_nonneg _)
  have h2 : (∑ x ∈ univ \ D, (starDeg A x:ℝ)^2) ≤
      (N/Real.log n ^ 2)*(∑ x ∈ univ \ D, (starDeg A x:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    rw [sq]
    have hi := lt_of_not_ge (mt (dense_iff (x := x) (A := A) hN ht).mpr (mem_sdiff.mp hx).2)
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hi.le) (Nat.cast_nonneg _)
  have h3 : (∑ x ∈ univ \ D, (starDeg A x:ℝ)) ≤ ∑ x : Fin n, (starDeg A x:ℝ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  rw [sum_degrees dbl ha hc] at h3
  have hs : (r:ℝ) ≤ Real.log n ^ 2 / 100 := by nlinarith
  have h4 : N/Real.log n ^ 2 * ((r:ℝ)*N) ≤ N^2/100 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg N)]
  rw [← sum_sdiff (subset_univ D)]
  exact add_le_add (h2.trans ((mul_le_mul_of_nonneg_left h3
    (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans h4)) h1

private def innerEdges {n : ℕ} (A : Finset (Finset (Fin n))) :=
  (A.powersetCard 2).filter fun e => ∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ Disjoint s t

private lemma induced_count (pairs : claim_2) (dbl : claim_16)
    {n r : ℕ} {A : Finset (Finset (Fin n))} (ha : A ⊆ kneserVerts n r)
    (hc : A.card = bigN n r) (hr : 2 ≤ r) :
    (bigN n r:ℝ)^2 ≤ 2*(innerEdges A).card + ∑ x : Fin n, (starDeg A x:ℝ)^2 := by
  have hb : (A.card.choose 2:ℝ) ≤ (innerEdges A).card +
      ∑ x : Fin n, ((starDeg A x).choose 2:ℝ) := by
    unfold innerEdges starDeg
    exact_mod_cast pairs n r A ha
  rw [hc] at hb
  simp only [Nat.cast_choose_two,mul_sub,mul_one,← sq,← sum_div,sum_sub_distrib] at hb
  rw [sum_degrees dbl ha hc] at hb
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  linarith [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (bigN n r)),Nat.cast_nonneg (α := ℝ) (bigN n r)]

private lemma prob_algebra {p N s m r L : ℝ} (hN : 0 < N) (hr : 2 ≤ r)
    (hs : 0 ≤ s) (hm : 0 ≤ m) (hL : 0 ≤ L)
    (hb : N^2 ≤ 2*m + (N^2/100 + N/(r+1)*s)) (hp : 99/100*(r+1)*L ≤ p*N) :
    L*(7/5*N-s/2) ≤ p*m := by
  have hr' : 0 < r+1 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hb hr'.le
  have he : N/(r+1)*s*(r+1) = N*s := by field_simp
  have h2 : 99/100*3*N^2 ≤ 2*m*(r+1) + N*s := by
    linarith [mul_le_mul_of_nonneg_right hr (sq_nonneg N)]
  apply le_of_mul_le_mul_right _ hN
  linarith only [mul_le_mul_of_nonneg_left h2 hL,mul_le_mul_of_nonneg_right hp hm,
    mul_nonneg hL (mul_nonneg hN.le hs),mul_nonneg hL (sq_nonneg N)]

private lemma edge_risk (pairs : claim_2) (dbl : claim_16)
    {n r : ℕ} {A : Finset (Finset (Fin n))} (ha : A ⊆ kneserVerts n r)
    (hc : A.card = bigN n r) (hN : 0 < bigN n r) (hr : 2 ≤ r)
    (hr' : (r:ℝ) ≤ Real.log n) (ht : 1000000 ≤ Real.log n)
    (hd : ∀ x, (starDeg A x:ℝ) ≤ bigN n r / ((r:ℝ)+1)) {p : ℝ}
    (hp : 99/100*((r:ℝ)+1)*Real.log n ≤ p*bigN n r) (hu : p ≤ 1) :
    (1-p)^(innerEdges A).card ≤ Real.exp (Real.log n *
      ((∑ x ∈ DA n r A, (starDeg A x:ℝ))/2 - 7/5*bigN n r)) := by
  have hm := (induced_count pairs dbl ha hc hr).trans
    (add_le_add le_rfl (star_energy dbl ha hc hN hr' ht hd))
  have hq := prob_algebra (by exact_mod_cast hN : (0:ℝ) < bigN n r)
    (by exact_mod_cast hr : (2:ℝ) ≤ r) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by linarith : 0 ≤ Real.log n) hm hp
  have h1 : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr hu) h1 _).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith

-- Charge a factor sqrt(n) for each occurrence of a point in D and 1/n
-- per chosen r-set. This cancels the degree term in the probability bound.
private noncomputable def starPrice {n : ℕ} (D : Finset (Fin n)) (x : Fin n) : ℝ :=
  if x ∈ D then Real.sqrt n else 1

private noncomputable def setPrice {n : ℕ} (D B : Finset (Fin n)) :=
  Real.exp (Real.log n * (((B ∩ D).card:ℝ)/2 - 1))

private lemma price_scale {r L n d : ℝ} (hr : 2 ≤ r) (hu : r ≤ L)
    (ht : 1000000 ≤ L) (hn : 0 < n)
    (h4 : 100*L^4 ≤ Real.sqrt n) (hd : d ≤ L^3) :
    n + d*Real.sqrt n ≤ (1+1/r)*(n-r) := by
  have hr' : 0 < r := by linarith
  have hL : 1 ≤ L := by linarith
  have h2 := pow_le_pow_right₀ hL (by decide : 2 ≤ 4)
  have h0 := Real.sqrt_nonneg n
  have hh := Real.sq_sqrt hn.le
  have h1 : r*d ≤ L^4 := by
    linarith [mul_le_mul_of_nonneg_left hd hr'.le,
      mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ L^3)]
  have hk : r^2+r ≤ 2*L^4 := by nlinarith [pow_le_pow_left₀ hr'.le hu 2]
  have ht' : 100*(r*d*Real.sqrt n) ≤ n := by
    linarith [mul_le_mul_of_nonneg_right h1 h0,mul_le_mul_of_nonneg_right h4 h0]
  have hn' : Real.sqrt n ≤ n := by nlinarith
  field_simp
  linarith

private lemma starPrice_bound {n r : ℕ} {D : Finset (Fin n)} (hr : 2 ≤ r)
    (hu : (r:ℝ) ≤ Real.log n) (ht : 1000000 ≤ Real.log n) (hn : 0 < n)
    (h4 : 100*(Real.log n)^4 ≤ Real.sqrt n) (hd : (D.card : ℝ) ≤ Real.log n ^ 3) :
    (∑ x, starPrice D x) ≤ (1+1/(r:ℝ))*((n:ℝ)-r) := by
  have hq := price_scale (by exact_mod_cast hr : (2:ℝ) ≤ r) hu ht
    (by exact_mod_cast hn : (0:ℝ) < n) h4 hd
  apply le_trans _ hq
  have hh : (∑ x, starPrice D x) ≤
      ∑ x, ((1:ℝ) + if x ∈ D then Real.sqrt n else 0) := by
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ D <;> simp [starPrice,hx]
  simpa only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one] using hh

private lemma price_prod {n : ℕ} (hn : 0 < n) (D B : Finset (Fin n)) :
    setPrice D B = (∏ x ∈ B, starPrice D x) / n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (∏ x ∈ B, starPrice D x) = (Real.sqrt n)^(B ∩ D).card := by
    unfold starPrice
    rw [prod_ite (fun _ => Real.sqrt n) (fun _ => 1),prod_const_one,mul_one,
      prod_const,filter_mem_eq_inter]
  unfold setPrice
  rw [he,show Real.sqrt n = Real.exp (Real.log n / 2) by
    rw [Real.exp_half,Real.exp_log hn'],← Real.exp_nat_mul]
  nth_rw 3 [← Real.exp_log hn']
  rw [← Real.exp_sub]
  congr 1
  ring

private lemma setPrice_bound {n r : ℕ} {D : Finset (Fin n)} (hr : 2 ≤ r)
    (hu : (r:ℝ) ≤ Real.log n) (ht : 1000000 ≤ Real.log n) (hn : 2*r ≤ n)
    (h4 : 100*(Real.log n)^4 ≤ Real.sqrt n) (hd : (D.card : ℝ) ≤ Real.log n ^ 3) :
    (∑ B ∈ kneserVerts n r, setPrice D B) ≤ 3*bigN n r := by
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hw (x : Fin n) : 0 ≤ starPrice D x := by unfold starPrice; split <;> positivity
  have hb := weight_bound hw (by omega : 0 < r) (by omega)
    (starPrice_bound hr hu ht hn0 h4 hd)
  simp only [price_prod hn0,← sum_div]
  rw [div_le_iff₀ hn']
  have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  apply hb.trans
  linarith [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (n.choose r)),choose_ratio hr hn]

private lemma price_family {n : ℕ} (D : Finset (Fin n)) (A : Finset (Finset (Fin n))) :
    (∏ B ∈ A, setPrice D B) =
      Real.exp (Real.log n * ((∑ x ∈ D, (starDeg A x:ℝ))/2 - A.card)) := by
  have hsum : (∑ B ∈ A, ((B ∩ D).card:ℝ)) = ∑ x ∈ D, (starDeg A x:ℝ) := by
    have hh (B : Finset (Fin n)) :
        ((B ∩ D).card:ℝ) = ∑ x ∈ D, if x ∈ B then (1:ℝ) else 0 := by
      rw [sum_boole,filter_mem_eq_inter,inter_comm]
    simp only [hh]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_boole _ _
  unfold setPrice
  rw [← Real.exp_sum,← mul_sum,sum_sub_distrib,← sum_div,hsum,sum_const,nsmul_eq_mul,mul_one]

open scoped Classical

private lemma avoid_edges {n r : ℕ} {A : Finset (Finset (Fin n))}
    (ha : A ⊆ kneserVerts n r) (p : ℝ) :
    (∑ S ∈ (kneserEdges n r).powerset.filter (indepIn A),
      p^S.card * (1-p)^((kneserEdges n r).card - S.card)) = (1-p)^(innerEdges A).card := by
  let E := kneserEdges n r
  let I := innerEdges A
  have hi : I ⊆ E := by
    intro e he
    obtain ⟨h2,h⟩ := mem_filter.mp he
    obtain ⟨hA,hc⟩ := mem_powersetCard.mp h2
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hA.trans ha,hc⟩,h⟩
  have heq : E.powerset.filter (indepIn A) = (E \ I).powerset := by
    ext S
    rw [mem_filter,mem_powerset,mem_powerset]
    constructor
    · rintro ⟨hS,hi⟩ e he
      exact mem_sdiff.mpr ⟨hS he,fun h => hi e he (mem_powersetCard.mp (mem_filter.mp h).1).1⟩
    intro hS
    refine ⟨hS.trans sdiff_subset,?_⟩
    intro e he heA
    obtain ⟨hE,hI⟩ := mem_sdiff.mp (hS he)
    obtain ⟨h2,h⟩ := mem_filter.mp hE
    exact hI (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨heA,(mem_powersetCard.mp h2).2⟩,h⟩)
  have norm : (∑ S ∈ (E \ I).powerset, (∏ _e ∈ S, p) * ∏ _e ∈ (E \ I) \ S, (1-p)) = 1 := by
    rw [← prod_add (fun _ => p) (fun _ => 1-p)]
    simp
  rw [heq]
  calc
    _ = (∑ S ∈ (E \ I).powerset, (∏ _e ∈ S, p) * ∏ _e ∈ (E \ I) \ S, (1-p)) *
        (1-p)^I.card := by
      rw [sum_mul]
      apply sum_congr rfl
      intro S hs
      have h1 := card_sdiff_add_card_eq_card hi
      have h2 := card_sdiff_add_card_eq_card (mem_powerset.mp hs)
      have hc : E.card - S.card = ((E \ I) \ S).card + I.card := by omega
      rw [hc,pow_add,prod_const,prod_const,mul_assoc]
    _ = _ := by rw [norm,one_mul]

private def prescribed {n : ℕ} (r : ℕ) (ε : ℝ) (D : Finset (Fin n)) (d : Fin n → ℕ)
    (A : Finset (Finset (Fin n))) : Prop :=
  A.card = bigN n r ∧
  (∀ x : Fin n, (starDeg A x : ℝ) ≤ (1 - ε / 2) * (bigN n r : ℝ) / ((r : ℝ) + 1)) ∧
  DA n r A = D ∧ ∀ x ∈ D, starDeg A x = d x

private lemma expectation_formula (n r : ℕ) (p ε : ℝ) (D : Finset (Fin n)) (d : Fin n → ℕ) :
    expectedIndepCount n r p ε D d =
      ∑ A ∈ (kneserVerts n r).powerset.filter (prescribed r ε D d), (1-p)^(innerEdges A).card := by
  let E := kneserEdges n r
  let X := (kneserVerts n r).powerset
  let P := prescribed r ε D d
  let w := fun S : Finset (Finset (Finset (Fin n))) => p^S.card * (1-p)^(E.card-S.card)
  have h (S : Finset (Finset (Finset (Fin n)))) :
      w S * ((X.filter (fun A => indepIn A S ∧ P A)).card:ℝ) =
        ∑ A ∈ X.filter P, if indepIn A S then w S else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    have he : (X.filter P).filter (fun A => indepIn A S) =
        X.filter (fun A => indepIn A S ∧ P A) := by
      ext
      simp only [mem_filter]
      tauto
    rw [he]
  trans ∑ S ∈ E.powerset, w S * ((X.filter (fun A => indepIn A S ∧ P A)).card:ℝ)
  · unfold expectedIndepCount
    apply sum_congr rfl
    intro S _
    congr 3
    ext
    simp only [mem_filter,P,prescribed,X]
  simp only [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro A ha
  rw [← sum_filter]
  exact avoid_edges (mem_powerset.mp (mem_filter.mp ha).1) p

private lemma partition_sum {n r : ℕ} {D : Finset (Fin n)}
    (hb : (∑ B ∈ kneserVerts n r, setPrice D B) ≤ 3*bigN n r)
    {X : Finset (Finset (Finset (Fin n)))} (hx : X ⊆ (kneserVerts n r).powerset) :
    (∑ A ∈ X, ∏ B ∈ A, setPrice D B) ≤ Real.exp (3*bigN n r) := by
  have hp (B : Finset (Fin n)) : 0 ≤ setPrice D B := (Real.exp_pos _).le
  have hs : (∑ A ∈ (kneserVerts n r).powerset, ∏ B ∈ A, setPrice D B) =
      ∏ B ∈ kneserVerts n r, (setPrice D B + 1) := by
    rw [prod_add (setPrice D) (fun _ => 1)]
    simp
  apply (sum_le_sum_of_subset_of_nonneg hx (fun A _ _ => prod_nonneg fun B _ => hp B)).trans
  rw [hs]
  apply le_trans _ (Real.exp_le_exp.mpr hb)
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun B _ => add_nonneg (hp B) zero_le_one)
    (fun _ _ => Real.add_one_le_exp _)

private lemma final_rate {r n N δ : ℝ} (hr : 2 ≤ r) (hn : r ≤ n)
    (ht : 1000000 ≤ Real.log n) (hN : 0 ≤ N) (hδ : 0 < δ) :
    Real.exp (-(2/5)*N*Real.log n + 3*N) ≤ (r/n)^((3/10-δ)*N) := by
  have hr' : 0 < r := by linarith
  have hn' : 0 < n := hr'.trans_le hn
  rw [Real.rpow_def_of_pos (by positivity : 0 < r/n),Real.log_div hr'.ne' hn'.ne',Real.exp_le_exp]
  have hl := Real.log_le_log hr' hn
  have hl' := Real.log_nonneg (by linarith : 1 ≤ r)
  have hq : -(2/5)*Real.log n + 3 ≤ (Real.log r-Real.log n)*(3/10-δ) := by
    linarith [mul_nonneg (sub_nonneg.mpr hl) hδ.le]
  linarith [mul_le_mul_of_nonneg_right hq hN]

private lemma conditional_bound (pairs : claim_2) (dbl : claim_16)
    {n r : ℕ} {A : Finset (Finset (Fin n))} {ε δ : ℝ}
    (hε : 0 < ε) (he : ε < 1/2) (hδ : 0 < δ)
    (hr : 2 ≤ r) (hr' : (r:ℝ) ≤ Real.log n) (hn : 2 ≤ n) (ht : 1000000 ≤ Real.log n)
    (ha : A ⊆ kneserVerts n r) (hc : A.card = bigN n r) :
    expectedIndepCount n r ((1+ε)*pcFun n r) ε (DA n r A) (starDeg A) ≤
      ((r:ℝ)/n)^((3/10-δ)*bigN n r) := by
  obtain ⟨hs,hN,h4,hu,hp⟩ := threshold_bounds hε he hr hr' hn ht
  let D := DA n r A
  let X := (kneserVerts n r).powerset.filter (prescribed r ε D (starDeg A))
  let u := -(2/5)*(bigN n r:ℝ)*Real.log n
  have hd : (D.card:ℝ) ≤ Real.log n ^ 3 := dense_size dbl ha hc hN hr' ht
  have hb := setPrice_bound hr hr' ht hs h4 hd
  have hZ := partition_sum hb (show X ⊆ (kneserVerts n r).powerset from filter_subset _ _)
  have h (B : Finset (Finset (Fin n))) (hB : B ∈ X) :
      (1 - (1+ε)*pcFun n r)^(innerEdges B).card ≤ Real.exp u * ∏ C ∈ B, setPrice D C := by
    obtain ⟨hB,hb,hd,heq,_⟩ := mem_filter.mp hB
    have hd' (x : Fin n) : (starDeg B x:ℝ) ≤ bigN n r / ((r:ℝ)+1) := by
      apply (hd x).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) (bigN n r))]
    apply (edge_risk pairs dbl (mem_powerset.mp hB) hb hN hr hr' ht hd' hp hu).trans
    rw [price_family,← Real.exp_add,heq,hb]
    apply le_of_eq
    congr 1
    unfold u
    ring
  rw [expectation_formula]
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hZ (Real.exp_pos u).le).trans
  rw [← Real.exp_add]
  exact final_rate (by exact_mod_cast hr : (2:ℝ) ≤ r)
    (by exact_mod_cast (by omega : r ≤ n)) ht (Nat.cast_nonneg _) hδ

private lemma ekr_estimate (pairs : claim_2) (dbl : claim_16) : claim_17 := by
  intro ε hε he rseq hseq δ hδ
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hseq,ht.eventually (eventually_ge_atTop 1000000)] with n hs hn
  intro A ha hc _
  exact conditional_bound pairs dbl hε he hδ hs.1 hs.2.1 hs.2.2 hn ha hc

theorem prove_claim_17 : Audit.A3624.claim_17 :=
  ekr_estimate Audit.A3624.prove_claim_2 Audit.A3624.prove_claim_16

end Sub.S8347
