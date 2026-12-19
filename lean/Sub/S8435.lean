import Mathlib
import Audit.A2687

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8435

open Audit.A2687

open Finset

structure WeightOK (k : ℕ) (f : ℕ → ℝ) : Prop where
  one : f 1 = 1
  mul : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n) = f m*f n
  bounds : ∀ n : ℕ, 0 < n → 0 ≤ f n ∧ f n ≤ tauK k n

def upto (N : ℕ) := (Iic N).filter Nat.Prime

variable {p n k N i : ℕ} {f : ℕ → ℝ}

lemma tau_power (k i : ℕ) (hp : p.Prime) : tauK k (p^i) ≤ (i+1)^k := by
  let U := (range (i+1)).image (fun a => p^a)
  have hsub : ((Fintype.piFinset (fun _ : Fin k => Icc 1 (p^i))).filter
      (fun a => (∏ j : Fin k, a j) = p^i)) ⊆
      Fintype.piFinset (fun _ : Fin k => U) := by
    intro a ha
    apply Fintype.mem_piFinset.mpr
    intro j
    have hd : a j ∣ p^i := by
      rw [← (mem_filter.mp ha).2]
      exact dvd_prod_of_mem a (mem_univ j)
    obtain ⟨b,hb,he⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact mem_image.mpr ⟨b,mem_range.mpr (Nat.lt_succ_of_le hb),he.symm⟩
  apply (card_le_card hsub).trans
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  exact Nat.pow_le_pow_left (card_image_le.trans_eq (card_range _)) _

lemma wt_nn (h : WeightOK k f) (hn : 0 < n) : 0 ≤ f n := (h.bounds _ hn).1

lemma wt_power (h : WeightOK k f) (hp : p.Prime) (a : ℕ) :
    f (p^a) ≤ ((a:ℝ)+1)^k := by
  apply (h.bounds _ (pow_pos hp.pos _)).2.trans
  exact_mod_cast tau_power k a hp

lemma prime_of_up {p N : ℕ} (hp : p ∈ upto N) : p.Prime := (mem_filter.mp hp).2

lemma fact_le (p : ℕ) (hp : p.Prime) (n : ℕ) : n.factorization p ≤ n :=
  (Nat.le_mul_of_pos_left _ hp.pos).trans Nat.mul_factorization_le

lemma factored {n N : ℕ} (hn : n ∈ Icc 1 N) :
    ∏ p ∈ upto N, p ^ (n.factorization p) = n := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  have hsub : n.primeFactors ⊆ upto N := fun p hp =>
    mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_of_dvd h1 (Nat.dvd_of_mem_primeFactors hp)).trans h2),
      Nat.prime_of_mem_primeFactors hp⟩
  rw [← prod_subset hsub _]
  · exact (Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)).symm
  intro p _ hp
  have he : n.factorization p = 0 := by
    simpa [← Nat.support_factorization, Finsupp.mem_support_iff] using hp
  rw [he,pow_zero]

lemma value_factored (h : WeightOK k f) (hn : n ∈ Icc 1 N) :
    ∏ p ∈ upto N, f (p ^ (n.factorization p)) = f n := by
  have he (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
      ∏ p ∈ S, f (p ^ (n.factorization p)) = f (∏ p ∈ S, p ^ (n.factorization p)) := by
    induction S using Finset.induction with
    | empty => simp [h.one]
    | @insert p S hp ih =>
      have h1 := hs p (mem_insert_self _ _)
      have h2 : ∀ q ∈ S, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
      have hc : Nat.Coprime p (∏ q ∈ S, q^(n.factorization q)) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact ((Nat.coprime_primes h1 (h2 q hq)).mpr
          (fun he => hp (he.symm ▸ hq))).pow_right _
      rw [prod_insert hp,prod_insert hp,ih h2,h.mul _ _ (pow_pos h1.pos _)
        (prod_pos fun q hq => pow_pos (h2 q hq).pos _) (hc.pow_left _)]
  rw [he _ (fun _ hp => prime_of_up hp),factored hn]

noncomputable def polyWeight (k a : ℕ) : ℝ := (a+3:ℝ)^(k+1) * (1/2:ℝ)^a

lemma poly_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ i ∈ range N, polyWeight k i ≤ C := by
  have hh := summable_pow_mul_geometric_of_norm_lt_one (k+1)
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  have hs : Summable (polyWeight k) := by
    have ha := ((summable_nat_add_iff 3).mpr hh).mul_right 8
    refine ha.congr fun i => ?_
    unfold polyWeight
    push_cast
    rw [pow_add (1/2:ℝ)]
    ring
  exact ⟨(∑' i, polyWeight k i)+1,by
    have hh' : 0 ≤ ∑' i, polyWeight k i := tsum_nonneg fun _ => by unfold polyWeight; positivity
    positivity,fun N => (hs.sum_le_tsum _ (fun i _ => by unfold polyWeight; positivity)).trans
      (le_add_of_nonneg_right zero_le_one)⟩

noncomputable def localSum (f : ℕ → ℝ) (p N : ℕ) :=
  ∑ i ∈ range (N+2), f (p^i)/(p:ℝ)^i

lemma local_term (h : WeightOK k f) (hp : p.Prime) (i : ℕ) :
    f (p^(i+2))/(p:ℝ)^(i+2) ≤ polyWeight k i / (p:ℝ)^2 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ha : 0 < (p:ℝ) := by linarith
  have hb : f (p^(i+2)) ≤ ((i:ℝ)+3)^(k+1) := by
    apply (wt_power h hp _).trans
    push_cast
    rw [show (i:ℝ)+2+1=i+3 by ring]
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (Nat.le_succ _)
  rw [pow_add (p:ℝ),← div_div,polyWeight,one_div,inv_pow,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hp' _))

lemma local_bound (h : WeightOK k f) {D : ℝ}
    (hd : ∀ j, ∑ i ∈ range j, polyWeight k i ≤ D) (hp : p.Prime) (N : ℕ) :
    localSum f p N ≤ Real.exp (f p / p + D/(p:ℝ)^2) := by
  have hle := (sum_le_sum (s:=range N) (fun i _ => local_term h hp i))
  rw [← sum_div] at hle
  have h1 := hle.trans (div_le_div_of_nonneg_right (hd _) (sq_nonneg _))
  rw [localSum,sum_range_succ',sum_range_succ']
  simp only [Nat.zero_add,pow_zero,pow_one,h.one,div_one]
  apply le_trans _ (Real.add_one_le_exp _)
  change (∑ i ∈ range N, f (p^(i+2))/(p:ℝ)^(i+2)) + f p/p + 1 ≤ _
  linarith

lemma finite_product (h : WeightOK k f) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n/n) ≤ ∏ p ∈ upto N, localSum f p N := by
  let P := upto N
  let A := Icc 1 N
  let ix (n : ℕ) : (p : ℕ) → p ∈ P → ℕ := fun p _ => n.factorization p
  have hs : A.image ix ⊆ P.pi (fun _ => range (N+2)) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    refine mem_pi.mpr fun p hp => mem_range.mpr ?_
    have h1 := (fact_le _ (prime_of_up hp) n).trans (mem_Icc.mp hn).2
    exact h1.trans_lt (by omega)
  have hi : Set.InjOn ix ↑A := by
    intro n hn m hm he
    have h1 := factored hn
    have h2 := factored hm
    exact h1.symm.trans ((prod_congr rfl (fun p hp =>
      congrArg (fun i => p^i) (congrFun (congrFun he p) hp))).trans h2)
  unfold localSum
  rw [prod_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · rw [sum_image hi]
    apply le_of_eq
    refine sum_congr rfl fun n hn => ?_
    change f n/n = ∏ p ∈ P.attach, f (p.val^n.factorization p.val) /
      (p.val:ℝ)^n.factorization p.val
    rw [prod_attach P (fun p : ℕ => f (p^n.factorization p)/(p:ℝ)^n.factorization p)]
    unfold P
    rw [prod_div_distrib,value_factored h hn]
    congr 1
    exact_mod_cast (factored hn).symm
  · intro b _ _
    refine prod_nonneg fun p _ => div_nonneg (wt_nn h ?_) (by positivity)
    exact pow_pos (prime_of_up p.property).pos _

-- Assign the log contribution of p to the pair consisting of its exact
-- exponent minus one and the complementary part of n.
def exponentPair (p n : ℕ) := (n / p^(n.factorization p), n.factorization p - 1)

noncomputable def charge (k N : ℕ) (f : ℕ → ℝ) (p : ℕ) (w : ℕ × ℕ) :=
  if p ≤ N / (w.1*2^w.2) then
    f w.1 * ((w.2:ℝ)+3)^(k+1) * Real.log p else 0

lemma pair_identity (hp : p.Prime) (hn : 0 < n) (ha : 0 < n.factorization p) :
    p^((exponentPair p n).2+1) * (exponentPair p n).1 = n := by
  have hd : p^(n.factorization p) ∣ n :=
    (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  simp only [exponentPair,Nat.sub_add_cancel ha]
  exact Nat.mul_div_cancel' hd

lemma threshold_of_pair (hp : p.Prime) {m : ℕ} (hm : 0 < m) (i : ℕ)
    (hle : p^(i+1)*m ≤ N) : p ≤ N/(m*2^i) := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  apply le_trans _ hle
  rw [pow_succ']
  have h := Nat.mul_le_mul_right (p*m) (Nat.pow_le_pow_left hp.two_le i)
  nlinarith only [h]

lemma charge_le (h : WeightOK k f) (hp : p.Prime) (hn : n ∈ Icc 1 N)
    (ha : 0 < n.factorization p) :
    f n * ((n.factorization p:ℝ) * Real.log p) ≤ charge k N f p (exponentPair p n) := by
  obtain ⟨h0,hN⟩ := mem_Icc.mp hn
  let i := (exponentPair p n).2
  let m := (exponentPair p n).1
  have hi : i+1 = n.factorization p := Nat.sub_add_cancel ha
  have he : p^(i+1)*m=n := pair_identity hp h0 ha
  have hm : 0 < m := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,mul_zero] at he
    omega
  have hco : Nat.Coprime (p^(i+1)) m :=
    (Nat.coprime_ordCompl hp (by omega : n ≠ 0)).pow_left _
  have hf : f n = f (p^(i+1)) * f m := by rw [← he]; exact h.mul _ _ (pow_pos hp.pos _) hm hco
  rw [charge,ite_eq_left (threshold_of_pair hp hm i (he.trans_le hN)),hf,← hi]
  have ht : f (p^(i+1)) * (↑(i+1:ℕ):ℝ) ≤ ((i:ℝ)+3)^(k+1) := by
    rw [pow_succ ((i:ℝ)+3) k]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact (wt_power h hp (i+1)).trans (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k)
    push_cast
    linarith
  have hb := mul_le_mul_of_nonneg_left ht (wt_nn h hm)
  have hh := mul_le_mul_of_nonneg_right hb (Real.log_nonneg
    (show (1:ℝ) ≤ p by exact_mod_cast hp.one_lt.le))
  change _ ≤ f m * ((i:ℝ)+3)^(k+1) * Real.log p
  linarith only [hh]

lemma all_charges (h : WeightOK k f) (hp : p.Prime) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n * ((n.factorization p:ℝ)*Real.log p)) ≤
      ∑ m ∈ Icc 1 N, ∑ i ∈ range N, charge k N f p (m,i) := by
  let A := (Icc 1 N).filter fun n => 0 < n.factorization p
  have hx : A.image (exponentPair p) ⊆ (Icc 1 N) ×ˢ range N := by
    intro w hw
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hw
    obtain ⟨h0,ha⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp h0
    have he := pair_identity hp h1 ha
    have hm : 0 < (exponentPair p n).1 := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh,mul_zero] at he
      omega
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.div_le_self _ _).trans h2⟩,
      mem_range.mpr (by have ht := fact_le p hp n; change n.factorization p - 1 < N; omega)⟩
  have hi : Set.InjOn (exponentPair p) ↑A := by
    intro x hx y hy he
    have hv (n) (hn : n ∈ A) := pair_identity hp (mem_Icc.mp (mem_filter.mp hn).1).1
      (mem_filter.mp hn).2
    have hh := hv x hx
    rw [he] at hh
    exact hh.symm.trans (hv y hy)
  have hn (w) (hw : w ∈ (Icc 1 N) ×ˢ range N) (_ : w ∉ A.image (exponentPair p)) :
      0 ≤ charge k N f p w := by
    have h1 := (mem_Icc.mp (mem_product.mp hw).1).1
    have h2 := wt_nn h h1
    have h3 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
    unfold charge
    split_ifs <;> positivity
  rw [← Finset.sum_product]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hx hn)
  rw [sum_image hi]
  have hA : A ⊆ Icc 1 N := filter_subset _ _
  rw [← sum_subset hA]
  · exact sum_le_sum (fun n hn => charge_le h hp (mem_filter.mp hn).1 (mem_filter.mp hn).2)
  intro n hn hn'
  have hz : n.factorization p = 0 := Nat.eq_zero_of_not_pos
    (fun ha => hn' (mem_filter.mpr ⟨hn,ha⟩))
  simp [hz]

lemma charge_total (h : WeightOK k f) (N : ℕ) {m : ℕ} (hm : 0 < m) (i : ℕ) :
    (∑ p ∈ upto N, charge k N f p (m,i)) ≤
      Real.log 4 * N * (f m / m) * polyWeight k i := by
  have hn := wt_nn h hm
  let U := N/(m*2^i)
  have hs : (upto N).filter (fun p => p ≤ U) ⊆ upto U :=
    fun p hp => mem_filter.mpr ⟨mem_Iic.mpr (mem_filter.mp hp).2,
      prime_of_up (mem_filter.mp hp).1⟩
  have ht : (∑ p ∈ upto U, Real.log p) ≤ Real.log 4 * N / (m*2^i) := by
    apply (theta_le U).trans
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
    have he : (↑(N/(m*2^i)):ℝ) ≤ (N:ℝ)/(↑(m*2^i:ℕ):ℝ) := Nat.cast_div_le
    push_cast at he
    exact he
  have hu := (sum_le_sum_of_subset_of_nonneg hs (f:=fun p : ℕ => Real.log (p:ℝ))
    (fun p hp _ => Real.log_nonneg (by exact_mod_cast (prime_of_up hp).one_lt.le))).trans ht
  simp only [charge]
  rw [← sum_filter,← mul_sum]
  apply (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ f m * ((i:ℝ)+3)^(k+1) by positivity)).trans_eq
  unfold polyWeight
  rw [one_div,inv_pow]
  ring

lemma log_expansion (hn : n ∈ Icc 1 N) :
    Real.log n = ∑ p ∈ upto N, (n.factorization p : ℝ)*Real.log p := by
  conv => lhs; rw [← factored hn]
  rw [Nat.cast_prod,Real.log_prod]
  · simp [Real.log_pow]
  · intro p hp
    exact_mod_cast (pow_pos (prime_of_up hp).pos (n.factorization p)).ne'

lemma weighted_log (h : WeightOK k f) {D : ℝ} (hd : ∀ j, ∑ i ∈ range j, polyWeight k i ≤ D)
    (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n * Real.log n) ≤
      Real.log 4 * D * N * ∑ n ∈ Icc 1 N, f n / n := by
  have he : (∑ n ∈ Icc 1 N, f n * Real.log n) =
      ∑ p ∈ upto N, ∑ n ∈ Icc 1 N, f n*((n.factorization p:ℝ)*Real.log p) := by
    rw [sum_comm (s:=upto N)]
    exact sum_congr rfl fun n hn => by rw [log_expansion hn,mul_sum]
  rw [he]
  apply le_trans (sum_le_sum (fun p hp => all_charges h (prime_of_up hp) N))
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [sum_comm]
  have hm' : 0 < m := (mem_Icc.mp hm).1
  have hf := wt_nn h hm'
  have hl := Real.log_nonneg (show (1:ℝ)≤4 by norm_num)
  have hh := sum_le_sum (s:=range N) (fun i _ => charge_total h N hm' i)
  rw [← mul_sum] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (hd _)
    (by positivity : 0 ≤ Real.log 4 * N * (f m / m))).trans_eq (by ring))

lemma total_log (h : WeightOK k f) {D : ℝ} (hd : ∀ j, ∑ i ∈ range j, polyWeight k i ≤ D)
    (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, f n) * Real.log N ≤
      (Real.log 4*D+1)*N*∑ n ∈ Icc 1 N, f n/n := by
  have he (n) (hn : n ∈ Icc 1 N) :
      f n * Real.log N ≤ f n * Real.log n + N * (f n / n) := by
    have h1 : 0 < n := (mem_Icc.mp hn).1
    have h2 : 0 < (n:ℝ) := by positivity
    have h3 : 0 < (N:ℝ) := by positivity
    have hh := Real.log_le_sub_one_of_pos (div_pos h3 h2)
    rw [Real.log_div h3.ne' h2.ne'] at hh
    have h4 := mul_le_mul_of_nonneg_left hh (wt_nn h h1)
    rw [show N*(f n/n)=(N/(n:ℝ))*f n by ring]
    linarith [wt_nn h h1]
  rw [sum_mul]
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,← mul_sum]
  linarith only [weighted_log h hd N]

lemma exp_log_factor (p : ℕ) (hp : p.Prime) :
    Real.exp (1/p) ≤ (1-1/(p:ℝ))⁻¹ := by
  have h1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have h2 : 0 < 1-1/(p:ℝ) := by rw [sub_pos,div_lt_one (zero_lt_one.trans h1)]; exact h1
  have hv : 1-1/(p:ℝ) ≤ (Real.exp (1/(p:ℝ)))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1/(p:ℝ)))]
  have hh := (inv_le_inv₀ (inv_pos.mpr (Real.exp_pos _)) h2).mpr hv
  rwa [inv_inv] at hh

noncomputable def primeCost := ∑' i : ℕ, 1 / (i:ℝ)^2

lemma exp_adjust (h : WeightOK k f) {D : ℝ} (hd0 : 0 < D)
    (hd : ∀ j, ∑ i ∈ range j, polyWeight k i ≤ D)
    (N : ℕ) {C : ℝ}
    (hC : ∏ p ∈ upto N, (1 - 1/(p:ℝ))⁻¹ ≤ C * Real.log N) :
    (∑ n ∈ Icc 1 N, f n/n) ≤ Real.exp (D*primeCost) * (C*Real.log N) *
      Real.exp (∑ p ∈ upto N, (f p-1)/p) := by
  apply (finite_product h N).trans
  apply le_trans (prod_le_prod₀ (fun p hp => ?_)
    (fun p hp => local_bound h hd (prime_of_up hp) N))
  · have he : (∑ p ∈ upto N, Real.exp (f p / p + D/(p:ℝ)^2)) ≥ 0 :=
      sum_nonneg fun _ _ => (Real.exp_pos _).le
    have h1 : (∑ p ∈ upto N, D/(p:ℝ)^2) ≤ D*primeCost := by
      have ht := (Real.summable_one_div_nat_pow.mpr (show 1<2 by decide)).sum_le_tsum
        (upto N) (fun _ _ => by positivity)
      simpa [primeCost,mul_sum,div_eq_mul_inv] using mul_le_mul_of_nonneg_left ht hd0.le
    have h2 : Real.exp (∑ p ∈ upto N, 1/(p:ℝ)) ≤ C*Real.log N := by
      rw [Real.exp_sum]
      exact (prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        (fun p hp => exp_log_factor p (prime_of_up hp))).trans hC
    have h3 : (∑ p ∈ upto N, (f p-1)/p) =
        ∑ p ∈ upto N, f p/p - ∑ p ∈ upto N, 1/(p:ℝ) := by
      simp_rw [sub_div,sum_sub_distrib]
    rw [← Real.exp_sum,sum_add_distrib,h3]
    calc
      _ = Real.exp (∑ p ∈ upto N, D/(p:ℝ)^2) * Real.exp (∑ p ∈ upto N, 1/(p:ℝ)) *
          Real.exp ((∑ p ∈ upto N, f p/p) - ∑ p ∈ upto N, 1/(p:ℝ)) := by
            rw [← Real.exp_add,← Real.exp_add]
            congr 1
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr h1) h2
        (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
  refine sum_nonneg fun i _ => div_nonneg (wt_nn h ?_) (by positivity)
  exact pow_pos (prime_of_up hp).pos _

theorem prove_claim_11 : Audit.A2687.claim_11 := by
  intro k _
  obtain ⟨D,hd0,hd⟩ := poly_bound k
  obtain ⟨C,hC,hprod⟩ := prod_inv_one_sub_inv_prime_le
  have hl := Real.log_pos (show (1:ℝ)<4 by norm_num)
  let K := (Real.log 4*D+1)*Real.exp (D*primeCost)*C
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max 1 K,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro f h1 hm hh x hx
  let N := ⌊x⌋₊
  have h : WeightOK k f := ⟨h1,hm,hh⟩
  have he : xy 1 x = Icc 1 N := by simp [xy,N]
  have he' : (Icc 1 N).filter Nat.Prime = upto N := by
    ext p
    simp only [upto,mem_Icc,mem_filter,mem_Iic]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.one_lt.le,h.1⟩,h.2⟩⟩
  rw [he,he',abs_of_nonneg (sum_nonneg (fun n hn => wt_nn h (mem_Icc.mp hn).1))]
  rcases lt_or_ge N 2 with hlt|hN
  · have h0 : upto N = ∅ := eq_empty_of_forall_notMem fun p hp =>
      (not_le_of_gt hlt) ((prime_of_up hp).two_le.trans (mem_Iic.mp (mem_filter.mp hp).1))
    rw [h0,sum_empty,Real.exp_zero,mul_one]
    apply le_trans _ (le_mul_of_one_le_left hx (le_max_left _ _))
    have hnx : (N:ℝ) ≤ x := Nat.floor_le hx
    interval_cases N <;> simpa [h.one] using hnx
  have hv : (2:ℝ) ≤ N := by exact_mod_cast hN
  have ht := hprod N hv
  rw [Nat.floor_natCast] at ht
  have ha := total_log h hd N (by omega)
  have hb := exp_adjust h hd0 hd N ht
  let E := Real.exp (∑ p ∈ upto N, (f p-1)/p)
  have hs : 0 < E := Real.exp_pos _
  have hu : (∑ n ∈ Icc 1 N, f n) ≤ K*N*E := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (show (1:ℝ)<N by linarith))
    apply ha.trans
    apply (mul_le_mul_of_nonneg_left hb
      (show 0 ≤ (Real.log 4*D+1)*N by positivity)).trans_eq
    unfold K E
    ring
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_right _ _) (Nat.floor_le hx) (Nat.cast_nonneg _) (by positivity)) hs.le)

open MeasureTheory

-- The two radii add when testing for a possible overlap.
lemma necessary_for_overlap {ψ : ℕ → ℝ} {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hne : q ≠ r) {x : ℝ} (hx : x ∈ events ψ q ∩ events ψ r) :
    (Nat.gcd q r:ℝ) ≤ r*ψ q + q*ψ r := by
  obtain ⟨⟨_,a,_,_,ha,hx⟩,⟨_,b,_,_,hb,hy⟩⟩ := hx
  have hdiff : a*r ≠ b*q := by
    intro he
    apply hne
    have hd : q ∣ r := ha.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_left _ _)
    have hd' : r ∣ q := hb.symm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left _ _)
    exact Nat.dvd_antisymm hd hd'
  have hd1 : Nat.gcd q r ∣ a*r := dvd_mul_of_dvd_right (Nat.gcd_dvd_right q r) _
  have hd2 : Nat.gcd q r ∣ b*q := dvd_mul_of_dvd_right (Nat.gcd_dvd_left q r) _
  have h1 : (0:ℝ)<q := by positivity
  have h2 : (0:ℝ)<r := by positivity
  have hl := mul_le_mul_of_nonneg_right ((div_le_iff₀ h1).mp hx.1) h2.le
  have hu := mul_le_mul_of_nonneg_right ((le_div_iff₀ h1).mp hx.2) h2.le
  have hl' := mul_le_mul_of_nonneg_right ((div_le_iff₀ h2).mp hy.1) h1.le
  have hu' := mul_le_mul_of_nonneg_right ((le_div_iff₀ h2).mp hy.2) h1.le
  rcases lt_or_gt_of_ne hdiff with h|h
  · have ht := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hd2 hd1)
    have he : (Nat.gcd q r:ℝ) ≤ ↑(b*q-a*r:ℕ) := by exact_mod_cast ht
    push_cast [Nat.cast_sub h.le] at he
    linarith
  · have ht := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hd1 hd2)
    have he : (Nat.gcd q r:ℝ) ≤ ↑(a*r-b*q:ℕ) := by exact_mod_cast ht
    push_cast [Nat.cast_sub h.le] at he
    linarith

lemma overlap_positive {X : Set ℝ} (hX : X ⊆ Set.Icc 0 1)
    (hs : Set.Icc (3/8:ℝ) (5/12) ⊆ X) : 0 < volume.real X := by
  have hn : volume X ≠ ⊤ := ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hX)
  apply lt_of_lt_of_le _ (measureReal_mono hs hn)
  rw [Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

-- In the printed maximum cutoff, the indicator vanishes even though
-- the intersection contains a whole interval of length 1/24.
theorem refute_claim_6 : ¬ Audit.A2687.claim_6 := by
  rintro ⟨C,_,h⟩
  let ψ (_ : ℕ) : ℝ := 1/4
  have hψ : smallFunction ψ := fun _ _ => by unfold ψ; constructor <;> norm_num
  have hu (q : ℕ) : events ψ q ⊆ Set.Icc 0 1 := fun _ hx => hx.1
  have hs : Set.Icc (3/8:ℝ) (5/12) ⊆ events ψ 2 ∩ events ψ 3 := by
    rintro x ⟨hx,hy⟩
    have hX : x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    exact ⟨⟨hX,1,by decide,by decide,by decide,
      by norm_num [ψ,Set.mem_Icc]; constructor <;> linarith⟩,
      ⟨hX,1,by decide,by decide,by decide,
        by norm_num [ψ,Set.mem_Icc]; constructor <;> linarith⟩⟩
  have h2 := overlap_positive (hu 2) (hs.trans Set.inter_subset_left)
  have h3 := overlap_positive (hu 3) (hs.trans Set.inter_subset_right)
  have hi := overlap_positive (Set.inter_subset_left.trans (hu 2)) hs
  have hv := h ψ hψ 2 3 (by decide) (by decide) (by decide)
  have hbad : ¬ ((Nat.gcd 2 3:ℝ) ≤ Mqr ψ 2 3) := by norm_num [Mqr,ψ,Nat.gcd]
  rw [ite_eq_right hbad,mul_zero,zero_mul] at hv
  exact (abs_pos.mpr (div_pos hi (mul_pos h2 h3)).ne').not_ge hv

open Finset GCDGraph

noncomputable def logPrime (n : ℕ) : ℝ :=
  ∑ p ∈ (Iic n).filter Nat.Prime, Real.log p / p

lemma logGap {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.log n + 2 - logPrime n ∧ Real.log n + 2 - logPrime n ≤ 5 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := sum_log_prime_div_le _ h
  have h2 := sum_log_prime_div_ge _ h
  rw [Nat.floor_natCast] at h1 h2
  unfold logPrime
  constructor <;> linarith

-- Keep the discrepancy at the endpoint in summation by parts.
lemma prime_interval {M N : ℕ} (hm : 2 ≤ M) (hle : M ≤ N) :
    (∑ p ∈ (Ioc M N).filter Nat.Prime, (1:ℝ)/p) ≤
      Real.log (Real.log N / Real.log M) + 5/Real.log M := by
  have hl (n : ℕ) (h : M ≤ n) : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have haux (n : ℕ) (h : M ≤ n) :
      (∑ p ∈ (Ioc M n).filter Nat.Prime, (1:ℝ)/p) +
          (Real.log n + 2 - logPrime n)/Real.log n ≤
      Real.log (Real.log n) - Real.log (Real.log M) + 5/Real.log M := by
    induction n,h using Nat.le_induction with
    | base =>
      rw [Ioc_self,filter_empty,sum_empty,zero_add,sub_self,zero_add]
      exact div_le_div_of_nonneg_right (logGap (by omega)).2 (hl M le_rfl).le
    | succ n h ih =>
      have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1 := hl n h
      have h2 := hl (n+1) (by omega)
      have h3 : Real.log n ≤ Real.log (↑(n+1:ℕ):ℝ) :=
        Real.log_le_log hn (by exact_mod_cast Nat.le_succ n)
      have hr := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
      rw [Real.log_div h2.ne' h1.ne',inv_div] at hr
      have hp := div_le_div_of_nonneg_left (logGap (n:=n) (by omega)).1 h1 h3
      have he : (∑ p ∈ (Ioc M (n+1)).filter Nat.Prime, (1:ℝ)/p) +
            (Real.log (↑(n+1:ℕ):ℝ) + 2 - logPrime (n+1))/Real.log (↑(n+1:ℕ):ℝ) =
          (∑ p ∈ (Ioc M n).filter Nat.Prime, (1:ℝ)/p) +
            (Real.log n+2-logPrime n)/Real.log (↑(n+1:ℕ):ℝ) +
            (1 - Real.log n/Real.log (↑(n+1:ℕ):ℝ)) := by
        unfold logPrime
        rw [sum_primes_Ioc_succ _ h,sum_primes_succ]
        split_ifs <;> field_simp <;> ring
      rw [he]
      linarith only [ih,hr,hp]
  rw [Real.log_div (hl N hle).ne' (hl M le_rfl).ne']
  exact le_trans (le_add_of_nonneg_right
    (div_nonneg (logGap (n:=N) (by omega)).1 (hl N hle).le)) (haux N hle)

lemma prime_window (t : ℝ) (ht : 300 ≤ t) :
    (∑ p ∈ (Ioc ⌊t-1⌋₊ ⌊t^(50:ℕ)⌋₊).filter Nat.Prime, (1:ℝ)/p) ≤ 49/10 := by
  let M := ⌊t-1⌋₊
  let N := ⌊t^(50:ℕ)⌋₊
  have hm : 299 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hmn : M ≤ N := Nat.floor_le_floor
    ((sub_le_self _ zero_le_one).trans (le_self_pow₀ (by linarith) (by norm_num)))
  have hx : (299:ℝ) ≤ M := by exact_mod_cast hm
  have hM : (0:ℝ)<M := by linarith
  have hN : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hlog : 11/2 ≤ Real.log M := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2^8)
      (show (2:ℝ)^8 ≤ M by linarith)
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith [Real.log_two_gt_d9]
  have hl : 0 < Real.log M := by linarith
  have ht0 : 0 < t := by linarith
  have htM : t - 1 < M+1 := Nat.lt_floor_add_one _
  have hb := Real.log_le_sub_one_of_pos (div_pos ht0 hM)
  rw [Real.log_div ht0.ne' hM.ne',div_sub_one hM.ne'] at hb
  have hb' : Real.log t - Real.log M ≤ 1/100 := by
    apply hb.trans
    rw [div_le_iff₀ hM]
    linarith
  have hu : Real.log N ≤ 50*Real.log t := by
    have hh := Real.log_le_log (zero_lt_one.trans hN)
      (Nat.floor_le (by positivity : 0 ≤ t^(50:ℕ)))
    rw [Real.log_pow] at hh
    exact_mod_cast hh
  have hr : Real.log N/Real.log M ≤ 51 := (div_le_iff₀ hl).mpr (by linarith)
  have hh := Real.log_le_log (div_pos (Real.log_pos hN) hl) hr
  apply (prime_interval (M:=M) (N:=N) (by omega) hmn).trans
  linarith [alt84_log51,div_le_div_of_nonneg_left (show (0:ℝ)≤5 by norm_num)
    (show (0:ℝ)<11/2 by norm_num) hlog]

noncomputable def highR (G : GCDGraph) (t : ℝ) :=
  G.R.filter fun p : ℕ => t^(50:ℕ) ≤ (p:ℝ)

noncomputable def chargeR (G : GCDGraph) (t : ℝ) (e : ℕ × ℕ) :=
  ∑ p ∈ highR G t, if p ∣ coprimePart e.1 e.2 then (1:ℝ)/p else 0

lemma chargeR_nn (G : GCDGraph) (t : ℝ) (e : ℕ × ℕ) : 0 ≤ chargeR G t e := by
  refine sum_nonneg fun p _ => ?_
  split_ifs <;> positivity

lemma charge_weight (G : GCDGraph) (t : ℝ) (ht : 300 ≤ t)
    (hδ : 0 < G.density) (hflat : G.Rflat = ∅) (hd : (10/t)^(50:ℕ) ≤ G.density) :
    (∑ e ∈ G.E, G.μ e.1 * G.μ e.2 * chargeR G t e) ≤ esum G.μ G.E/1000 := by
  classical
  let P := highR G t
  let W := wsum G.μ G.V * wsum G.μ G.W
  have hw : 0 < W := mul_pos (G.wsum_V_pos_of_density_pos hδ) (G.wsum_W_pos_of_density_pos hδ)
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hn := one_le_pow₀ ht1 (n:=50)
  have hh : ∀ p ∈ P, G.IsSharp p := by
    intro p hp
    exact not_not.mp ((filter_eq_empty_iff.mp hflat) (mem_filter.mp hp).1)
  have he (p : ℕ) (hp : p ∈ P) :
      (∑ e ∈ G.E, G.μ e.1*G.μ e.2*(if p ∣ coprimePart e.1 e.2 then (1:ℝ)/p else 0)) ≤
      (2*K40*W)*((p:ℝ)^2)⁻¹ := by
    have hpr := G.prime_of_mem_R (mem_filter.mp hp).1
    have hv := G.alt84_sharp_bound p hpr (hh p hp)
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    calc
      _ = esum G.μ (G.E.filter (fun e => p ∣ coprimePart e.1 e.2)) * (1/(p:ℝ)) := by
        simp only [esum,sum_filter,sum_mul,mul_ite,ite_mul,zero_mul,mul_zero]
      _ ≤ (2*(K40/p)*W) * (1/(p:ℝ)) := mul_le_mul_of_nonneg_right hv (by positivity)
      _ = _ := by ring
  unfold chargeR
  simp_rw [mul_sum]
  rw [sum_comm]
  apply (sum_le_sum he).trans
  rw [← mul_sum]
  have h1 := alt84_inv_sq P (t^50) hn (fun p hp => (mem_filter.mp hp).2)
  have hK : 0 < K40 := by unfold K40; positivity
  apply (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*K40*W by positivity)).trans
  have h2 : 10^50 / t^50 * W ≤ esum G.μ G.E := by
    rw [div_pow] at hd
    exact (le_div_iff₀ hw).mp hd
  calc
    _ = 4*10^40 * (W / t^50) := by unfold K40; ring
    _ ≤ 10^47 * (W/t^50) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 10^50 / t^50 * W / 1000 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h2 (by norm_num)

lemma retained (G : GCDGraph) (t : ℝ) (ht : 300 ≤ t)
    (hδ : 0 < G.density) (hflat : G.Rflat = ∅) (hd : (10/t)^(50:ℕ) ≤ G.density) :
    99/100 * esum G.μ G.E ≤ esum G.μ (G.E.filter (fun e => chargeR G t e ≤ 1/10)) := by
  let W (e : ℕ × ℕ) := G.μ e.1*G.μ e.2
  have he (e : ℕ × ℕ) (_ : e ∈ G.E) :
      W e ≤ (if chargeR G t e ≤ 1/10 then W e else 0) + 10*(W e*chargeR G t e) := by
    have h : 0 ≤ W e := mul_nonneg (G.μ_nonneg _) (G.μ_nonneg _)
    split_ifs with hx
    · linarith [mul_nonneg h (chargeR_nn G t e)]
    linarith [mul_le_mul_of_nonneg_left (not_le.mp hx).le h]
  have hh := sum_le_sum he
  rw [sum_add_distrib,← mul_sum,← sum_filter] at hh
  have h := charge_weight G t ht hδ hflat hd
  unfold W at hh
  unfold esum at h ⊢
  linarith

lemma remaining (G : GCDGraph) (t : ℝ) (ht : 300 ≤ t) (e : ℕ × ℕ)
    (hL : 10 ≤ Lsum t e.1 e.2) (hr : chargeR G t e ≤ 1/10) :
    5 ≤ ∑ p ∈ (coprimePart e.1 e.2).primeFactors.filter
      (fun p : ℕ => t ≤ (p : ℝ) ∧ p ∉ G.R), (1:ℝ)/p := by
  let m := coprimePart e.1 e.2
  let A := m.primeFactors.filter (fun p : ℕ => t ≤ (p:ℝ))
  let X := m.primeFactors.filter (fun p : ℕ => t ≤ (p:ℝ) ∧ p ∉ G.R)
  let Y := (Ioc ⌊t-1⌋₊ ⌊t^(50:ℕ)⌋₊).filter Nat.Prime
  let Z := (highR G t).filter (fun p => p ∣ m)
  have hs : A ⊆ X ∪ (Y ∪ Z) := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    by_cases h3 : p ∈ G.R
    · apply mem_union_right
      rcases lt_or_ge (p:ℝ) (t^50) with h4|h4
      · refine mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,Nat.le_floor h4.le⟩,
          Nat.prime_of_mem_primeFactors h1⟩)
        rw [Nat.floor_lt (by linarith)]
        linarith
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h3,h4⟩,
        Nat.dvd_of_mem_primeFactors h1⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨h1,h2,h3⟩)
  let f (p : ℕ) := 1/(p:ℝ)
  have hf (p) : 0 ≤ f p := by unfold f; positivity
  have hh := (sum_le_sum_of_subset_of_nonneg hs (f:=f) (fun p _ _ => hf p)).trans
    ((alt84_sum_union_le X (Y∪Z) f hf).trans
      (add_le_add le_rfl (alt84_sum_union_le Y Z f hf)))
  have hA : 10 ≤ ∑ p ∈ A, f p := hL
  have hY : ∑ p ∈ Y, f p ≤ 49/10 := prime_window t ht
  have hZ : ∑ p ∈ Z, f p ≤ 1/10 := by unfold Z; rw [sum_filter]; exact hr
  change 5 ≤ ∑ p ∈ X, f p
  linarith

theorem prove_claim_16 : Audit.A2687.claim_16 := by
  intro G U t _ ht hδ hflat hd he
  let E := G.E.filter (fun e => chargeR G t e ≤ 1/10)
  have hE : E ⊆ G.E := filter_subset _ _
  let H := G.induce G.V G.W E (Subset.refl _) (Subset.refl _) hE (hE.trans G.E_sub)
  have hx : 0 < esum G.μ G.E := G.density_pos_iff.mp hδ
  have hq := (qPos U G).mpr hδ
  have h1 : 99/100 ≤ esum G.μ E / esum G.μ G.E :=
    (le_div_iff₀ hx).mpr (retained G t ht hδ hflat hd)
  have h2 : 1/2 ≤ (esum G.μ E / esum G.μ G.E)^10 :=
    le_trans (by norm_num : (1:ℝ)/2 ≤ (99/100)^10) (pow_le_pow_left₀ (by norm_num) h1 _)
  have h3 : H.density = (esum G.μ E / esum G.μ G.E)*G.density := by
    change esum G.μ E / (wsum G.μ G.V * wsum G.μ G.W) = _ * (_ / _)
    rw [← mul_div_assoc,div_mul_cancel₀ _ hx.ne']
  have h4 : qFull U H = (esum G.μ E / esum G.μ G.E)^10 * qFull U G := by
    unfold qFull GCDGraph.quality
    rw [h3,mul_pow]
    simp only [mul_assoc]
    rfl
  refine ⟨H,⟨rfl,Subset.refl _,Subset.refl _,hE,Subset.refl _,fun _ _ => ⟨rfl,rfl⟩⟩,
    rfl,rfl,rfl,half_pos hq,?_,?_⟩
  · rw [h4]
    exact (show qFull U G / 2 = 1/2 * qFull U G by ring).trans_le
      (mul_le_mul_of_nonneg_right h2 hq.le)
  intro e h
  obtain ⟨h5,h6⟩ := mem_filter.mp (show e ∈ E from h)
  exact remaining G t ht e (he e h5) h6

end Sub.S8435
