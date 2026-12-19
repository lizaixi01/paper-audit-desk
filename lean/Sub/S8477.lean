import Mathlib
import Audit.A2546

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8477

open Audit.A2546

open Finset

-- We need prime powers in intervals shorter than the interval in Bertrand's theorem.
-- Work entirely with the integer lcm, so that powers count with the right multiplicity.
lemma lcm_step {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (hh : n ≤ 2*k) :
    n.lcmUpto ∣ k.lcmUpto * n.choose k := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero hk))]
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero hk),
    Finsupp.add_apply,Nat.factorization_lcmUpto _ hp,Nat.factorization_lcmUpto _ hp,
    Nat.factorization_choose hp hk (Nat.lt_add_one _)]
  have hs : Ico (p.log k+1) (p.log n+1) ⊆
      (Ico 1 (p.log n+1)).filter (fun i => p^i ≤ k % p^i + (n-k) % p^i) := by
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    have h1 := Nat.lt_pow_of_log_lt hp.one_lt (by omega : p.log k < i)
    have h2 := Nat.pow_le_of_le_log hn.ne' (by omega : i ≤ p.log n)
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hr⟩,?_⟩
    rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt (by omega : n-k < p^i)]
    omega
  have hc := card_le_card hs
  rw [Nat.card_Ico] at hc
  omega

lemma lcm_upper (n : ℕ) : n.lcmUpto ≤ 2^(2*n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ 1
    · interval_cases n <;> simp [Nat.lcmUpto]
    let k := (n+1)/2
    have hp : k < n := by unfold k; omega
    have hl : n ≤ 2*k := by unfold k; omega
    have h0 : n.choose k ≤ 2^(n-1) := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using Nat.choose_succ_le_two_pow (n-1) k
    calc
      _ ≤ k.lcmUpto * n.choose k := Nat.le_of_dvd
        (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos hp.le)) (lcm_step (by omega) hp.le hl)
      _ ≤ 2^(2*k) * 2^(n-1) := Nat.mul_le_mul (ih k hp) h0
      _ ≤ _ := by rw [← pow_add]; gcongr; unfold k; omega

lemma lcm_gap {a b : ℕ} (h : a.lcmUpto < b.lcmUpto) :
    ∃ k, IsPrimePow k ∧ a < k ∧ k ≤ b := by
  have hn : ¬ b.lcmUpto ∣ a.lcmUpto := fun e => h.not_ge (Nat.le_of_dvd (Nat.lcmUpto_pos _) e)
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _) (Nat.lcmUpto_ne_zero _)] at hn
  push Not at hn
  obtain ⟨p,hp,he⟩ := hn
  rw [Nat.factorization_lcmUpto _ hp,Nat.factorization_lcmUpto _ hp] at he
  have hb : b ≠ 0 := by rintro rfl; simp at he
  refine ⟨p^(p.log b),?_,Nat.lt_pow_of_log_lt hp.one_lt he,Nat.pow_le_of_le_log hb le_rfl⟩
  exact (isPrimePow_nat_iff _).mpr ⟨p,p.log b,hp,by omega,rfl⟩

-- The step function x + floor(x/30) - floor(x/2) - floor(x/3) - floor(x/5)
-- only takes the values zero and one on integers, and is one on 1 through 5.
lemma floor_bounds (x : ℕ) :
    x + x/30 ≤ x/2 + x/3 + x/5 + 1 ∧
    x/2 + x/3 + x/5 ≤ x + x/30 := by
  have small : ∀ i : Fin 30, i.val ≤ i.val/2+i.val/3+i.val/5+1 ∧
      i.val/2+i.val/3+i.val/5 ≤ i.val := by decide
  have hr := small ⟨x%30,Nat.mod_lt _ (by decide)⟩
  change x%30 ≤ x%30/2+x%30/3+x%30/5+1 ∧ x%30/2+x%30/3+x%30/5 ≤ x%30 at hr
  have split (a b : ℕ) (ha : 0 < a) (hab : a*b=30) :
      x/a=x%30/a+b*(x/30) := by
    calc
      _ = (x%30+a*(b*(x/30)))/a := by rw [← mul_assoc,hab,Nat.mod_add_div]
      _ = _ := Nat.add_mul_div_left _ _ ha
  rw [split 2 15 (by decide) (by decide),split 3 10 (by decide) (by decide),
    split 5 6 (by decide) (by decide)]
  omega

lemma floor_ratio (n t : ℕ) (ht : t ≤ 30*n) :
    30*n/t + n/t ≤ 15*n/t + 10*n/t + 6*n/t + 1 ∧
    15*n/t + 10*n/t + 6*n/t + 1 ≤ 30*n/t + n/t + (if t ≤ 5*n then 1 else 0) := by
  have hd (a b : ℕ) (ha : 0 < a) (hab : a*b=30) : 30*n/t/a=b*n/t := by
    rw [Nat.div_div_eq_div_mul,mul_comm t,← hab,mul_assoc,Nat.mul_div_mul_left _ _ ha]
  have h := floor_bounds (30*n/t)
  rw [hd 2 15 (by decide) (by decide),hd 3 10 (by decide) (by decide),
    hd 5 6 (by decide) (by decide),hd 30 1 (by decide) (by decide),one_mul] at h
  refine ⟨h.1,?_⟩
  split
  · omega
  rename_i h5
  have h1 : 1 ≤ 30*n/t := (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr (by omega)
  have h2 : 30*n/t < 6 := (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mpr (by omega)
  have h3 := hd 2 15 (by decide) (by decide)
  have h4 := hd 3 10 (by decide) (by decide)
  have h6 := hd 5 6 (by decide) (by decide)
  rw [Nat.div_eq_of_lt (by omega : n < t)]
  generalize 30*n/t = x at h1 h2 h3 h4 h6 ⊢
  interval_cases x <;> omega

def tNum (n : ℕ) := (30*n).factorial * n.factorial
def tDen (n : ℕ) := (15*n).factorial * (10*n).factorial * (6*n).factorial

lemma tNum_pos (n : ℕ) : 0 < tNum n := by unfold tNum; positivity
lemma tDen_pos (n : ℕ) : 0 < tDen n := by unfold tDen; positivity

lemma t_valuation {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    (tNum n).factorization p ≤ (tDen n).factorization p + p.log (30*n) ∧
    (tDen n).factorization p + p.log (30*n) ≤
      (tNum n).factorization p + p.log (5*n) := by
  let b := p.log (30*n)+1
  let S := Ico 1 b
  have leg (a) (ha : a ≤ 30*n) :
      a.factorial.factorization p = ∑ i ∈ S, a / p^i :=
    Nat.factorization_factorial hp (Nat.lt_add_one_of_le (Nat.log_mono_right ha))
  have hnum : (tNum n).factorization p = ∑ i ∈ S, (30*n/(p^i) + n/(p^i)) := by
    unfold tNum
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply,leg _ le_rfl,leg _ (by omega),sum_add_distrib]
  have hden : (tDen n).factorization p =
      ∑ i ∈ S, (15*n/(p^i) + 10*n/(p^i) + 6*n/(p^i)) := by
    unfold tDen
    rw [Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply,Finsupp.add_apply,leg _ (by omega),leg _ (by omega),
      leg _ (by omega),sum_add_distrib,sum_add_distrib]
  have h30 : (∑ _i ∈ S, (1:ℕ)) = p.log (30*n) := by simp [S,b]
  have h5 : (∑ i ∈ S, if p^i ≤ 5*n then 1 else 0) = p.log (5*n) := by
    have he : S.filter (fun i => p^i ≤ 5*n) = Ico 1 (p.log (5*n)+1) := by
      ext i
      simp only [S,b,mem_filter,mem_Ico]
      constructor
      · rintro ⟨⟨hi,_⟩,he⟩
        exact ⟨hi,Nat.lt_add_one_of_le (Nat.le_log_of_pow_le hp.one_lt he)⟩
      rintro ⟨hi,he⟩
      have hmono := Nat.log_mono_right (b:=p) (by omega : 5*n ≤ 30*n)
      exact ⟨⟨hi,by omega⟩,Nat.pow_le_of_le_log (by omega) (by omega)⟩
    rw [sum_boole,he,Nat.card_Ico]
    simp
  have hh (i) (hi : i ∈ S) := floor_ratio n (p^i) (Nat.pow_le_of_le_log (by omega)
    (Nat.le_of_lt_succ (mem_Ico.mp hi).2))
  constructor
  · have h := sum_le_sum (s:=S) (fun i hi => (hh i hi).1)
    rw [sum_add_distrib (f:=fun i => 15*n/p^i + 10*n/p^i + 6*n/p^i),h30] at h
    rw [hnum,hden]
    exact h
  have h := sum_le_sum (s:=S) (fun i hi => (hh i hi).2)
  rw [sum_add_distrib,sum_add_distrib (f:=fun i => 30*n/p^i + n/p^i),h30,h5] at h
  rw [hnum,hden]
  exact h

lemma t_bounds {n : ℕ} (hn : 0 < n) :
    tNum n ≤ tDen n * (30*n).lcmUpto ∧
    tDen n * (30*n).lcmUpto ≤ tNum n * (5*n).lcmUpto := by
  have h1 := (tNum_pos n).ne'
  have h2 := (tDen_pos n).ne'
  have h3 := Nat.mul_pos (tDen_pos n) (Nat.lcmUpto_pos (30*n))
  have h4 := Nat.mul_pos (tNum_pos n) (Nat.lcmUpto_pos (5*n))
  constructor
  · apply Nat.le_of_dvd h3
    rw [← Nat.factorization_prime_le_iff_dvd h1 h3.ne']
    intro p hp
    rw [Nat.factorization_mul h2 (Nat.lcmUpto_ne_zero _),Finsupp.add_apply,
      Nat.factorization_lcmUpto _ hp]
    exact (t_valuation hn hp).1
  apply Nat.le_of_dvd h4
  rw [← Nat.factorization_prime_le_iff_dvd h3.ne' h4.ne']
  intro p hp
  rw [Nat.factorization_mul h2 (Nat.lcmUpto_ne_zero _),
    Nat.factorization_mul h1 (Nat.lcmUpto_ne_zero _),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_lcmUpto _ hp,Nat.factorization_lcmUpto _ hp]
  exact (t_valuation hn hp).2

-- Pair the three denominator products, in increasing order of j/a,
-- with the numerator product in increasing order of i/30.
def MatchBlock (n i a b c : ℕ) : Prop :=
  i.factorial * ((15*n+1).ascFactorial a * (10*n+1).ascFactorial b * (6*n+1).ascFactorial c) ≤
    (a.factorial*b.factorial*c.factorial) * (30*n+1).ascFactorial i

lemma match15 {n i a b c : ℕ} (he : MatchBlock n i a b c)
    (h : (i+1)*15 ≤ (a+1)*30) :
    MatchBlock n (i+1) (a+1) b c := by
  have hh : (i+1) * (15*n+1+a) ≤ (a+1)*(30*n+1+i) := by
    nlinarith only [Nat.mul_le_mul_right n h]
  unfold MatchBlock at *
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.ascFactorial_succ,Nat.ascFactorial_succ]
  convert Nat.mul_le_mul he hh using 1 <;> ac_rfl

lemma match10 {n i a b c : ℕ} (he : MatchBlock n i a b c)
    (h : (i+1)*10 ≤ (b+1)*30) :
    MatchBlock n (i+1) a (b+1) c := by
  have hh : (i+1) * (10*n+1+b) ≤ (b+1)*(30*n+1+i) := by
    nlinarith only [Nat.mul_le_mul_right n h]
  unfold MatchBlock at *
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.ascFactorial_succ,Nat.ascFactorial_succ]
  convert Nat.mul_le_mul he hh using 1 <;> ac_rfl

lemma match6 {n i a b c : ℕ} (he : MatchBlock n i a b c)
    (h : (i+1)*6 ≤ (c+1)*30) :
    MatchBlock n (i+1) a b (c+1) := by
  have hh : (i+1) * (6*n+1+c) ≤ (c+1)*(30*n+1+i) := by
    nlinarith only [Nat.mul_le_mul_right n h]
  unfold MatchBlock at *
  rw [Nat.factorial_succ,Nat.factorial_succ,Nat.ascFactorial_succ,Nat.ascFactorial_succ]
  convert Nat.mul_le_mul he hh using 1 <;> ac_rfl

lemma matchLast {n i a b c : ℕ} (he : MatchBlock n i a b c)
    (h : c+1=6) :
    i.factorial * ((15*n+1).ascFactorial a * (10*n+1).ascFactorial b *
      (6*n+1).ascFactorial (c+1)) ≤
      (a.factorial*b.factorial*(c+1).factorial) * ((30*n+1).ascFactorial i * (n+1)) := by
  have hh : 6*n+1+c = (c+1)*(n+1) := by rw [mul_add,h]; omega
  unfold MatchBlock at he
  rw [Nat.factorial_succ,Nat.ascFactorial_succ,hh]
  convert Nat.mul_le_mul_right ((c+1)*(n+1)) he using 1 <;> ac_rfl

def blockProd (a n : ℕ) := (a*n+1).ascFactorial a

lemma block_lower (n : ℕ) :
    2^36 * (blockProd 15 n * blockProd 10 n * blockProd 6 n) ≤ blockProd 30 n * (n+1) := by
  have h0 : MatchBlock n 0 0 0 0 := by simp [MatchBlock]
  have h1 := match15 h0 (by decide)
  have h2 := match10 h1 (by decide)
  have h3 := match15 h2 (by decide)
  have h4 := match6 h3 (by decide)
  have h5 := match15 h4 (by decide)
  have h6 := match10 h5 (by decide)
  have h7 := match15 h6 (by decide)
  have h8 := match10 h7 (by decide)
  have h9 := match15 h8 (by decide)
  have h10 := match6 h9 (by decide)
  have h11 := match15 h10 (by decide)
  have h12 := match10 h11 (by decide)
  have h13 := match15 h12 (by decide)
  have h14 := match10 h13 (by decide)
  have h15 := match6 h14 (by decide)
  have h16 := match15 h15 (by decide)
  have h17 := match15 h16 (by decide)
  have h18 := match10 h17 (by decide)
  have h19 := match15 h18 (by decide)
  have h20 := match6 h19 (by decide)
  have h21 := match10 h20 (by decide)
  have h22 := match15 h21 (by decide)
  have h23 := match15 h22 (by decide)
  have h24 := match10 h23 (by decide)
  have h25 := match6 h24 (by decide)
  have h26 := match15 h25 (by decide)
  have h27 := match10 h26 (by decide)
  have h28 := match15 h27 (by decide)
  have h29 := match15 h28 (by decide)
  have h30 := match10 h29 (by decide)
  change MatchBlock n 30 15 10 5 at h30
  have h : (30:ℕ).factorial * (blockProd 15 n * blockProd 10 n * blockProd 6 n) ≤
      ((15:ℕ).factorial * (10:ℕ).factorial * (6:ℕ).factorial) * (blockProd 30 n * (n+1)) := by
    exact matchLast h30 (by decide)
  have he : ((15:ℕ).factorial * (10:ℕ).factorial * (6:ℕ).factorial) * 2^36 ≤
      (30:ℕ).factorial := by decide
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (15:ℕ).factorial * (10:ℕ).factorial * (6:ℕ).factorial)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ he).trans h

lemma block_rec (a n : ℕ) :
    (a*(n+1)).factorial = (a*n).factorial * blockProd a n := by
  rw [Nat.mul_succ,← Nat.factorial_mul_ascFactorial]
  rfl

lemma pair_num (a b c d : ℕ) : a*b*(c*d)=a*d*(b*c) := by ac_rfl

lemma pair_den (a b c d e f : ℕ) : a*b*(c*d)*(e*f)=a*c*e*(b*d*f) := by ac_rfl

lemma pair_step {a b c d e f g h : ℕ} (h1 : a*(b*c) ≤ d*e) (h2 : f*g ≤ h) :
    a*f*(b*g*c) ≤ d*(e*h) := by
  convert Nat.mul_le_mul h1 h2 using 1 <;> ac_rfl

lemma tNum_succ (n : ℕ) : tNum (n+1) = tNum n * (blockProd 30 n * (n+1)) := by
  unfold tNum
  rw [block_rec,Nat.factorial_succ]
  exact pair_num _ _ _ _

lemma tDen_succ (n : ℕ) :
    tDen (n+1) = tDen n * (blockProd 15 n * blockProd 10 n * blockProd 6 n) := by
  unfold tDen
  rw [block_rec,block_rec,block_rec]
  exact pair_den _ _ _ _ _ _

lemma t_grows (m s : ℕ) : 2^(36*s) * (tDen (m+s)*tNum m) ≤ tDen m * tNum (m+s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ,pow_add,Nat.add_succ,tDen_succ,tNum_succ]
    exact pair_step ih (block_lower (m+s))

lemma power_between {m n : ℕ} (hm : 0 < m) (hr : 46*m < 36*n) :
    ∃ k, IsPrimePow k ∧ 30*m < k ∧ k ≤ 30*n := by
  apply lcm_gap
  by_contra! h
  have hg := t_grows m (n-m)
  rw [Nat.add_sub_of_le (by omega : m ≤ n)] at hg
  have hu := (t_bounds (by omega : 0 < n)).1
  have hl := (t_bounds hm).2
  have hp : (5*m).lcmUpto < 2^(36*(n-m)) :=
    (lcm_upper _).trans_lt (pow_lt_pow_right₀ (by decide) (by omega))
  have hh : tDen m * tNum n < 2^(36*(n-m)) * (tDen n*tNum m) := by
    calc
      _ ≤ tDen m * (tDen n * (30*m).lcmUpto) :=
        Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_left _ h))
      _ = tDen n * (tDen m * (30*m).lcmUpto) := by ac_rfl
      _ ≤ tDen n * (tNum m * (5*m).lcmUpto) := Nat.mul_le_mul_left _ hl
      _ = (5*m).lcmUpto * (tDen n*tNum m) := by ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_right hp (Nat.mul_pos (tDen_pos n) (tNum_pos m))
  exact hh.not_ge hg

lemma choose_power_large (d : ℕ) (hd : 10000 ≤ d) :
    ∃ k, IsPrimePow k ∧ 6*k ≤ d ∧ d ≤ 8*k := by
  let m := (d+239)/240
  let n := d/180
  have hm : 0 < m := by unfold m; omega
  have hr : 46*m < 36*n := by unfold n m; omega
  obtain ⟨k,hk,hl,hu⟩ := power_between hm hr
  exact ⟨k,hk,by unfold n at hu; omega,by unfold m at hl; omega⟩

lemma choose_power (d : ℕ) (hd : 12 ≤ d) :
    ∃ k, IsPrimePow k ∧ 6*k ≤ d ∧ d ≤ 8*k + 1 := by
  by_cases large : 10000 ≤ d
  · obtain ⟨k,hk,hl,hu⟩ := choose_power_large d large
    exact ⟨k,hk,hl,by omega⟩
  by_cases upper : d ≤ 17
  · refine ⟨2,(by norm_num : Nat.Prime 2).isPrimePow,by omega,by omega⟩
  have low : 18 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 25
  · refine ⟨3,(by norm_num : Nat.Prime 3).isPrimePow,by omega,by omega⟩
  have low : 26 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 33
  · refine ⟨4,(isPrimePow_nat_iff _).mpr ⟨2,2,by decide,by decide,by decide⟩,by omega,by omega⟩
  have low : 34 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 41
  · refine ⟨5,(by norm_num : Nat.Prime 5).isPrimePow,by omega,by omega⟩
  have low : 42 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 57
  · refine ⟨7,(by norm_num : Nat.Prime 7).isPrimePow,by omega,by omega⟩
  have low : 58 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 73
  · refine ⟨9,(isPrimePow_nat_iff _).mpr ⟨3,2,by decide,by decide,by decide⟩,by omega,by omega⟩
  have low : 74 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 89
  · refine ⟨11,(by norm_num : Nat.Prime 11).isPrimePow,by omega,by omega⟩
  have low : 90 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 105
  · refine ⟨13,(by norm_num : Nat.Prime 13).isPrimePow,by omega,by omega⟩
  have low : 106 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 137
  · refine ⟨17,(by norm_num : Nat.Prime 17).isPrimePow,by omega,by omega⟩
  have low : 138 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 153
  · refine ⟨19,(by norm_num : Nat.Prime 19).isPrimePow,by omega,by omega⟩
  have low : 154 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 201
  · refine ⟨25,(isPrimePow_nat_iff _).mpr ⟨5,2,by decide,by decide,by decide⟩,by omega,by omega⟩
  have low : 202 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 257
  · refine ⟨32,(isPrimePow_nat_iff _).mpr ⟨2,5,by decide,by decide,by decide⟩,by omega,by omega⟩
  have low : 258 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 329
  · refine ⟨41,(by norm_num : Nat.Prime 41).isPrimePow,by omega,by omega⟩
  have low : 330 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 425
  · refine ⟨53,(by norm_num : Nat.Prime 53).isPrimePow,by omega,by omega⟩
  have low : 426 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 537
  · refine ⟨67,(by norm_num : Nat.Prime 67).isPrimePow,by omega,by omega⟩
  have low : 538 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 713
  · refine ⟨89,(by norm_num : Nat.Prime 89).isPrimePow,by omega,by omega⟩
  have low : 714 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 905
  · refine ⟨113,(by norm_num : Nat.Prime 113).isPrimePow,by omega,by omega⟩
  have low : 906 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 1193
  · refine ⟨149,(by norm_num : Nat.Prime 149).isPrimePow,by omega,by omega⟩
  have low : 1194 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 1577
  · refine ⟨197,(by norm_num : Nat.Prime 197).isPrimePow,by omega,by omega⟩
  have low : 1578 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 2057
  · refine ⟨257,(by norm_num : Nat.Prime 257).isPrimePow,by omega,by omega⟩
  have low : 2058 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 2697
  · refine ⟨337,(by norm_num : Nat.Prime 337).isPrimePow,by omega,by omega⟩
  have low : 2698 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 3593
  · refine ⟨449,(by norm_num : Nat.Prime 449).isPrimePow,by omega,by omega⟩
  have low : 3594 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 4745
  · refine ⟨593,(by norm_num : Nat.Prime 593).isPrimePow,by omega,by omega⟩
  have low : 4746 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 6297
  · refine ⟨787,(by norm_num : Nat.Prime 787).isPrimePow,by omega,by omega⟩
  have low : 6298 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 8393
  · refine ⟨1049,(by norm_num : Nat.Prime 1049).isPrimePow,by omega,by omega⟩
  have low : 8394 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  by_cases upper : d ≤ 11049
  · refine ⟨1381,(by norm_num : Nat.Prime 1381).isPrimePow,by omega,by omega⟩
  have low : 11050 ≤ d := Nat.lt_of_not_ge upper
  clear upper
  omega

-- Cross-multiplied comparison of two binomial coefficients.
def Good (d k : ℕ) : Prop :=
  6^d * (2*k-1).factorial * (d+1-2*k).factorial ≤
    5^d * (k-1).factorial * (d+1-k).factorial

lemma jump_mul {A B C D E F G H I J K : ℕ} (k : ℕ)
    (h : A*B*C ≤ D*E*F) (g : G*(2*H)*I ≤ J*K) :
    A*G*(H*(2*k*B))*(C*I) ≤ D*J*(k*E)*(F*K) := by
  convert Nat.mul_le_mul_left k (Nat.mul_le_mul h g) using 1 <;> ac_rfl

lemma good_step {d k a : ℕ} (h : Good d k) (hk : 0 < k) (hd : 2*k ≤ d) (ha : 2 ≤ a)
    (g : 6^a * (2*(2*k+1)) * (d+1-2*k+1).ascFactorial (a-2) ≤
      5^a * (d+1-k+1).ascFactorial (a-1)) : Good (d+a) (k+1) := by
  have fac (x : ℕ) (hx : 0 < x) : x.factorial = x*(x-1).factorial := by
    cases x with
    | zero => omega
    | succ x => exact Nat.factorial_succ _
  have f : (2*(k+1)-1).factorial = (2*k+1)*(2*k*(2*k-1).factorial) := by
    rw [show 2*(k+1)-1 = 2*k+1 by omega,Nat.factorial_succ,fac (2*k) (by omega)]
  unfold Good
  rw [pow_add,pow_add,f,show k+1-1=k by omega,fac k hk,
    show d+a+1-2*(k+1)=d+1-2*k+(a-2) by omega,
    show d+a+1-(k+1)=d+1-k+(a-1) by omega,
    ← Nat.factorial_mul_ascFactorial,← Nat.factorial_mul_ascFactorial]
  exact jump_mul k h g

lemma good_left (k : ℕ) (hk : 0 < k) : Good (6*k) k := by
  induction k,hk using Nat.le_induction with
  | base => unfold Good; decide
  | succ k hk ih =>
    rw [Nat.mul_succ]
    refine good_step ih hk (by omega) (by decide) ?_
    rw [show 6*k+1-2*k+1 = 4*k+2 by omega,show 6*k+1-k+1 = 5*k+2 by omega]
    norm_num [Nat.ascFactorial]
    ring_nf
    gcongr <;> norm_num

lemma good_right (k : ℕ) (hk : 0 < k) : Good (8*k+1) k := by
  induction k,hk using Nat.le_induction with
  | base => unfold Good; decide
  | succ k hk ih =>
    rw [show 8*(k+1)+1=8*k+1+8 by omega]
    refine good_step ih hk (by omega) (by decide) ?_
    rw [show 8*k+1+1-2*k+1 = 6*k+3 by omega,show 8*k+1+1-k+1 = 7*k+3 by omega]
    norm_num [Nat.ascFactorial]
    ring_nf
    gcongr <;> norm_num

lemma good_succ {d k : ℕ} (hd : 2*k ≤ d) :
    Good (d+1) k ↔
    (6^d * (2*k-1).factorial * (d+1-2*k).factorial) * (6*(d+1-2*k+1)) ≤
    (5^d * (k-1).factorial * (d+1-k).factorial) * (5*(d+1-k+1)) := by
  unfold Good
  rw [pow_succ,pow_succ,show d+1+1-2*k=d+1-2*k+1 by omega,
    show d+1+1-k=d+1-k+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  apply iff_of_eq
  congr 1 <;> ac_rfl

-- The normalized ratio increases up to its peak, then decreases.
lemma good_range {d k : ℕ} (hk : 0 < k) (hl : 6*k ≤ d) (hu : d ≤ 8*k+1) : Good d k := by
  by_cases h : d+1 ≤ 7*k
  · induction d,hl using Nat.le_induction with
    | base => exact good_left k hk
    | succ d hd ih =>
      rw [good_succ (by omega)]
      exact Nat.mul_le_mul (ih (by omega) (by omega)) (by omega)
  induction hu using Nat.decreasingInduction with
  | self => exact good_right k hk
  | of_succ d hd ih =>
    have h' := (good_succ (by omega : 2*k ≤ d)).mp (ih (by omega) (by omega))
    unfold Good
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 5*(d+1-k+1))
    exact (Nat.mul_le_mul_left _ (by omega : 5*(d+1-k+1) ≤ 6*(d+1-2*k+1))).trans h'

lemma swap_bound {x y A B C D M N z : ℕ} (h : x*A*B ≤ y*C*D)
    (ha : M*A*B=z) (hb : N*C*D=z) (hz : 0 < z) : x*N ≤ y*M := by
  apply Nat.le_of_mul_le_mul_right _ hz
  calc
    _ = x*A*B*(M*N) := by rw [← ha]; ac_rfl
    _ ≤ y*C*D*(M*N) := Nat.mul_le_mul_right _ h
    _ = _ := by rw [← hb]; ac_rfl

lemma binomial_ratio {d k : ℕ} (hk : 0 < k) (hl : 6*k ≤ d) (hu : d ≤ 8*k+1) :
    6^d * d.choose (k-1) ≤ 5^d * d.choose (2*k-1) := by
  refine swap_bound (good_range hk hl hu) ?_ ?_ (Nat.factorial_pos d)
  · rw [show d+1-2*k=d-(2*k-1) by omega]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [show d+1-k=d-(k-1) by omega]
  exact Nat.choose_mul_factorial_mul_factorial (by omega)

-- Indicator vectors of the (k-1)-subsets have diagonal Gram matrix
-- over the prime field unless there is an intersection of size k-1.
lemma binary_bound {d k : ℕ} (hk : IsPrimePow k) (K : Finset Block)
    (hK : Fam d (2*k-1) K)
    (ha : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≠ k-1) :
    K.card ≤ Nat.choose d (k-1) := by
  classical
  obtain ⟨p,a,hp,_,he⟩ := (isPrimePow_nat_iff k).mp hk
  let : Fact p.Prime := ⟨hp⟩
  have hpos := hk.pos
  let J := (range d).powersetCard (k-1)
  let members (A : ↥K) := A.val.powersetCard (k-1)
  let v (A : ↥K) (T : ↥J) : ZMod p := if T.val ∈ members A then 1 else 0
  have hg (i j : ↥K) : (∑ x, v i x * v j x) = if i = j then 1 else 0 := by
    obtain ⟨si,ci⟩ := hK i i.property
    obtain ⟨_,cj⟩ := hK j j.property
    have hs : members i ⊆ J := powersetCard_mono si
    unfold v
    rw [incGram J _ _ hs]
    unfold members
    rw [← powersetCard_inter,card_powersetCard]
    have h := lucasStep (p:=p) a ((i.val ∩ j.val).card + 1) (Nat.succ_pos _)
    rw [he,Nat.add_sub_cancel] at h
    rw [h]
    by_cases hij : i = j
    · subst j
      rw [inter_self,ci,show 2*k-1+1=2*k by omega]
      simp
    have hne : i.val ≠ j.val := fun e => hij (Subtype.ext e)
    have hl : (i.val ∩ j.val).card + 1 < 2*k := by
      by_contra! h
      have e : i.val ∩ j.val = i.val := eq_of_subset_of_card_le inter_subset_left (by omega)
      have f : i.val ∩ j.val = j.val := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (e.symm.trans f)
    have hn : ¬ k ∣ (i.val ∩ j.val).card + 1 := by
      intro hm
      have hh := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero _) hm hl
      exact ha i i.property j j.property hne (by omega)
    simp [hn,hij]
  have bound : Fintype.card ↥K ≤ Fintype.card ↥J := by
    apply gramCard v
    intro c h j
    have w := h j
    simpa only [hg,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using w
  simpa only [J,Fintype.card_coe,card_powersetCard,card_range] using bound

noncomputable def word (X : Block) (i : ℕ) : ℝ := if i ∈ X then 1 else 0

noncomputable def wordPoint (d k : ℕ) (A : Block) : E d :=
  WithLp.toLp 2 (fun i => word A i.val / Real.sqrt (2*k))

lemma wordSum {d : ℕ} {A : Block} (h : A ⊆ range d) :
    ∑ i : Fin d, word A i.val = (A.card:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range]
  unfold word
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr h]

lemma word_dist {d k : ℕ} (hk : 0 < k) {A B : Block} (ha : A ⊆ range d)
    (hb : B ⊆ range d) (a : A.card=2*k-1) (b : B.card=2*k-1)
    (he : (A ∩ B).card=k-1) : dist (wordPoint d k A) (wordPoint d k B) = 1 := by
  have id (i : ℕ) : (word A i-word B i)^2 =
      word A i+word B i-2*word (A∩B) i := by
    by_cases h : i ∈ A <;> by_cases g : i ∈ B <;> norm_num [word,h,g]
  have hp : (0:ℝ) < 2*k := by positivity
  have hm (i : Fin d) :
      dist (wordPoint d k A i) (wordPoint d k B i)^2 =
        (word A i.val+word B i.val-2*word (A∩B) i.val)/(2*k) := by
    change dist (word A i.val/Real.sqrt (2*k)) (word B i.val/Real.sqrt (2*k))^2 = _
    rw [Real.dist_eq,sq_abs,← sub_div,div_pow,id,Real.sq_sqrt hp.le]
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [EuclideanSpace.dist_sq_eq]
  simp_rw [hm]
  rw [← sum_div,sum_sub_distrib,sum_add_distrib,← mul_sum,wordSum ha,wordSum hb,
    wordSum (inter_subset_left.trans ha),a,b,he,Nat.cast_sub (by omega : 1 ≤ 2*k),
    Nat.cast_sub hk]
  push_cast
  field_simp
  ring

lemma proper_bound {d k q : ℕ} (hk : IsPrimePow k) (f : E d → Fin q)
    (proper : ∀ x y, dist x y = 1 → f x ≠ f y) :
    d.choose (2*k-1) ≤ q * d.choose (k-1) := by
  let S := (range d).powersetCard (2*k-1)
  let g (A : Block) := f (wordPoint d k A)
  have cap (i : Fin q) (_ : i ∈ univ) :
      (S.filter (fun A => g A=i)).card ≤ d.choose (k-1) := by
    refine binary_bound hk _ (fun A h => mem_powersetCard.mp (mem_filter.mp h).1) ?_
    intro A ha B hb _ he
    obtain ⟨ha,h1⟩ := mem_filter.mp ha
    obtain ⟨hb,h2⟩ := mem_filter.mp hb
    obtain ⟨sa,a⟩ := mem_powersetCard.mp ha
    obtain ⟨sb,b⟩ := mem_powersetCard.mp hb
    exact proper _ _ (word_dist hk.pos sa sb a b he) (h1.trans h2.symm)
  have h := sum_le_sum cap
  have hm := sum_fiberwise S g (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hm
  rw [hm,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  simpa only [S,card_powersetCard,card_range] using h

theorem prove_claim_7 : Audit.A2546.claim_7 := by
  intro d hd q f proper
  by_cases large : 12 ≤ d
  · obtain ⟨k,hk,hl,hu⟩ := choose_power d large
    have h := (binomial_ratio hk.pos hl hu).trans (Nat.mul_le_mul_left (5^d)
      (proper_bound hk f proper))
    rw [← mul_assoc] at h
    have hn := Nat.le_of_mul_le_mul_right h (Nat.choose_pos (by omega))
    rw [show (1.2:ℝ) = 6/5 by norm_num,div_pow,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hn
  obtain ⟨u,he⟩ := simplex hd
  have hi : Function.Injective (f ∘ u) := by
    intro x y h
    by_contra ne
    exact proper _ _ (he x y ne) h
  have hq : d+1 ≤ q := by simpa using Fintype.card_le_of_injective _ hi
  have hs : (1.2:ℝ)^d ≤ ((d+1:ℕ):ℝ) := by interval_cases d <;> norm_num
  exact hs.trans (by exact_mod_cast hq)

end Sub.S8477
