import Mathlib
import Audit.A2601

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8424

open Audit.A2601

open Finset Filter Topology

abbrev Pr := Nat.Primes
abbrev PS := Finset Pr

noncomputable def f1 (p : Pr) : ℝ := 1 / ((p.val:ℝ)-1)
noncomputable def f2 (p : Pr) := 2*f1 p + f1 p^2
noncomputable def mainC := zetaR 2 * zetaR 3 / zetaR 6
noncomputable def meanP (f : Pr → ℝ) (S : PS) := ∏ p ∈ S, (1+f p / p.val)

lemma zeta_series {k : ℕ} (h : 1 < k) : zetaR k = ∑' n : ℕ, ((n:ℝ)^k)⁻¹ := by
  rw [(Real.summable_nat_pow_inv.mpr h).tsum_eq_zero_add]
  simp [zetaR,zero_pow (show k ≠ 0 by omega)]

lemma zeta_ge {k : ℕ} (h : 1 < k) : 1 ≤ zetaR k := by
  rw [zeta_series h]
  simpa using (Real.summable_nat_pow_inv.mpr h).le_tsum 1 (fun _ _ => by positivity)

lemma zeta_prod {k : ℕ} (h : 1 < k) :
    Tendsto (fun S : PS => ∏ p ∈ S, (1 - ((p.val:ℝ)^k)⁻¹)⁻¹) atTop (𝓝 (zetaR k)) := by
  let f : ℕ →*₀ ℝ :=
    { toFun n := ((n:ℝ)^k)⁻¹
      map_zero' := by simp [zero_pow (show k ≠ 0 by omega)]
      map_one' := by simp
      map_mul' := fun _ _ => by simp [mul_pow,mul_comm] }
  have hs : Summable (fun n => ‖f n‖) := by
    simpa [f,Real.norm_eq_abs,abs_of_nonneg] using Real.summable_nat_pow_inv.mpr h
  rw [zeta_series h]
  have hm := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f:=f) hs
  change Tendsto (fun S : PS => ∏ p ∈ S, (1 - f p.val)⁻¹) atTop (𝓝 (∑' n, f n)) at hm
  exact hm

lemma main_pos : 0 < mainC := div_pos (mul_pos (zero_lt_one.trans_le (zeta_ge (by decide)))
  (zero_lt_one.trans_le (zeta_ge (by decide)))) (zero_lt_one.trans_le (zeta_ge (by decide)))

lemma two_le (p : Pr) : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le

lemma product_id (p : Pr) :
    1 + f1 p / p.val =
      ((1-((p.val:ℝ)^2)⁻¹)⁻¹ * (1-((p.val:ℝ)^3)⁻¹)⁻¹) / (1-((p.val:ℝ)^6)⁻¹)⁻¹ := by
  let x : ℝ := p.val
  have h : 1 < x := by unfold x; linarith [two_le p]
  have h2 : 1 < x^2 := one_lt_pow₀ h (by decide)
  have h3 : 1 < x^3 := one_lt_pow₀ h (by decide)
  change 1 + 1/(x-1)/x = ((1-(x^2)⁻¹)⁻¹*(1-(x^3)⁻¹)⁻¹)/(1-(x^6)⁻¹)⁻¹
  have hx := sub_pos.mpr h
  have hp := sub_pos.mpr h2
  have hq := sub_pos.mpr h3
  simp only [← one_div]
  field_simp
  ring

lemma mean_limit : Tendsto (meanP f1) atTop (𝓝 mainC) := by
  have h6 : zetaR 6 ≠ 0 := (zero_lt_one.trans_le (zeta_ge (by decide))).ne'
  have h := ((zeta_prod (k:=2) (by decide)).mul (zeta_prod (k:=3) (by decide))).div
    (zeta_prod (k:=6) (by decide)) h6
  unfold meanP mainC
  simp only [product_id,prod_div_distrib,prod_mul_distrib]
  exact h

lemma f_pos (p : Pr) : 0 < f1 p :=
  one_div_pos.mpr (by linarith [two_le p])

lemma f2_pos (p : Pr) : 0 < f2 p := by
  have := f_pos p
  unfold f2
  positivity

lemma second_limit : ∃ D : ℝ, Tendsto (meanP f2) atTop (𝓝 D) := by
  have hb (p : Pr) : f2 p / p.val ≤ 8 * ((p.val:ℝ)^2)⁻¹ := by
    let x : ℝ := p.val
    have hx : 2 ≤ x := two_le _
    have h : 0 < x := by linarith
    have h1 : 0 < x-1 := by linarith
    change (2*(1/(x-1))+(1/(x-1))^2)/x ≤ 8 * (x^2)⁻¹
    field_simp
    nlinarith [sq_nonneg (x-2)]
  have hs := (Real.summable_nat_pow_inv.mpr (show 1<2 by decide)).subtype Nat.Prime
  have hh := Summable.of_nonneg_of_le (fun p => div_nonneg (f2_pos p).le (Nat.cast_nonneg _))
    hb (hs.mul_left 8)
  exact ⟨_,(Real.multipliable_one_add_of_summable hh).hasProd⟩

def primorial (S : PS) := ∏ p ∈ S, p.val

lemma prim_pos (S : PS) : 0 < primorial S := prod_pos (fun p _ => p.property.pos)

lemma prim_dvd {S T : PS} (h : S ⊆ T) : primorial S ∣ primorial T :=
  prod_dvd_prod_of_subset _ _ _ h

lemma p_dvd {p : Pr} {S : PS} (hp : p ∈ S) : p.val ∣ primorial S :=
  dvd_prod_of_mem _ hp

lemma prim_iff (S : PS) (n : ℕ) : primorial S ∣ n ↔ ∀ p ∈ S, p.val ∣ n := by
  refine ⟨fun h _ hp => (p_dvd hp).trans h,?_⟩
  induction S using Finset.induction with
  | empty => simp [primorial]
  | @insert p S hp ih =>
    intro h
    change (∏ q ∈ insert p S, q.val) ∣ n
    rw [prod_insert hp]
    have hc : Nat.Coprime p.val (primorial S) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact Nat.coprime_primes p.property q.property |>.mpr
        (fun he => hp (Subtype.ext he ▸ hq))
    exact hc.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self _ _))
      (ih (fun q hq => h q (mem_insert_of_mem hq)))

noncomputable def factors (f : Pr → ℝ) (S : PS) (n : ℕ) :=
  ∏ p ∈ S, (1 + if p.val ∣ n then f p else 0)

lemma expand_prod (f : Pr → ℝ) (S : PS) (n : ℕ) :
    factors f S n = ∑ D ∈ S.powerset,
      if primorial D ∣ n then ∏ p ∈ D, f p else 0 := by
  rw [factors,prod_one_add]
  refine sum_congr rfl fun D _ => ?_
  simp only [prod_ite_zero,prim_iff]

lemma expand_mean (f : Pr → ℝ) (S : PS) :
    meanP f S = ∑ D ∈ S.powerset, (∏ p ∈ D, f p) / primorial D := by
  rw [meanP,prod_one_add]
  simp only [primorial,Nat.cast_prod,prod_div_distrib]

lemma mult_sum (f : ℕ → ℝ) (N d : ℕ) (hd : 0 < d) :
    (∑ n ∈ Icc 1 N with d ∣ n, f n) = ∑ k ∈ range (N/d), f (d*(k+1)) := by
  symm
  refine sum_bij (fun k _ => d*(k+1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.succ_pos _),
      (Nat.mul_comm _ _).trans_le ((Nat.le_div_iff_mul_le hd).mp (mem_range.mp hi))⟩,
      dvd_mul_right _ _⟩
  · intro i _ j _ he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd he)
  · intro n hn
    obtain ⟨hi,⟨j,rfl⟩⟩ := mem_filter.mp hn
    cases j with
    | zero => simp at hi
    | succ j =>
      exact ⟨j,mem_range.mpr ((Nat.le_div_iff_mul_le hd).mpr
        ((Nat.mul_comm _ _).trans_le (mem_Icc.mp hi).2)),rfl⟩

lemma sum_factors (S : PS) :
    (∑ i ∈ Icc 1 (primorial S), factors f1 S i) = primorial S * meanP f1 S := by
  simp_rw [expand_prod]
  rw [sum_comm,expand_mean,mul_sum]
  refine sum_congr rfl fun D hD => ?_
  have hd := prim_pos D
  have ht := prim_dvd (mem_powerset.mp hD)
  rw [← sum_filter,mult_sum _ _ _ hd,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_div_charZero ht]
  ring

noncomputable def kernel (B : ℝ) (n : ℕ) : ℝ := (B / (B+n))^2

lemma kernel_sum {B : ℝ} (hB : 0 < B) (N d : ℕ) (hd : 0 < d) :
    (∑ n ∈ Icc 1 N with d ∣ n, kernel B n) ≤ B / d := by
  let a (i : ℕ) := B^2 / ((d:ℝ)*(B+d*i))
  have hstep (i : ℕ) : kernel B (d*(i+1)) ≤ a i - a (i+1) := by
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    unfold kernel a
    push_cast
    have hm : 0 < B+d*(i:ℝ) := by positivity
    have hn : 0 < B+d*((i:ℝ)+1) := by positivity
    field_simp
    nlinarith [mul_pos hd' (sq_pos_of_pos hB)]
  rw [mult_sum _ _ _ hd]
  apply (sum_le_sum (s:=range (N/d)) (fun i _ => hstep i)).trans
  rw [sum_range_sub']
  apply (sub_le_self _ (by unfold a; positivity)).trans
  exact le_of_eq (by unfold a; push_cast; field_simp; ring)

lemma tail_bound {B : ℝ} (hB : 0 < B) (N : ℕ) {S T : PS} (hst : S ⊆ T) :
    (∑ n ∈ Icc 1 N, (factors f2 T n - factors f2 S n) * kernel B n) ≤
      B*(meanP f2 T - meanP f2 S) := by
  have hp : S.powerset ⊆ T.powerset := powerset_mono.mpr hst
  simp_rw [expand_prod,← sum_sdiff_eq_sub hp,sum_mul]
  rw [sum_comm,expand_mean,expand_mean,← sum_sdiff_eq_sub hp,mul_sum]
  refine sum_le_sum fun D _ => ?_
  have h : 0 ≤ ∏ p ∈ D, f2 p := prod_nonneg fun p _ => (f2_pos p).le
  have he := mul_le_mul_of_nonneg_left (kernel_sum hB N _ (prim_pos D)) h
  rw [sum_filter,mul_sum] at he
  simp only [ite_mul,zero_mul]
  simp only [mul_ite,mul_zero] at he
  exact he.trans_eq (by ring)

variable {S T : PS} {n : ℕ} {B δ : ℝ}

lemma factors_ge (S : PS) (n : ℕ) : 1 ≤ factors f1 S n := by
  unfold factors
  refine one_le_prod₀ ?_
  intro p _
  split_ifs <;> linarith [f_pos p]

lemma factors_mono (h : S ⊆ T) (n : ℕ) : factors f1 S n ≤ factors f1 T n := by
  refine prod_le_prod_of_subset_of_one_le₀ h ?_ ?_
  · intro p _
    split_ifs <;> linarith [f_pos p]
  intro p _ _
  split_ifs <;> linarith [f_pos p]

lemma factors_sq (S : PS) (n : ℕ) : factors f2 S n = factors f1 S n ^ 2 := by
  rw [factors,factors,← prod_pow]
  refine prod_congr rfl fun p _ => ?_
  unfold f2
  split_ifs <;> ring

def covers (S : PS) (n : ℕ) : Prop := ∀ p : Pr, p.val ∣ n → p ∈ S

lemma covers_totient (hn : 0 < n) (hc : covers S n) :
    (n.totient:ℝ) * factors f1 S n = n := by
  have hφ := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at hφ
  have he : (∏ p ∈ n.primeFactors, (1-(p:ℝ)⁻¹)) =
      ∏ p ∈ S, if p.val ∣ n then (1-(p.val:ℝ)⁻¹) else 1 := by
    rw [← prod_filter]
    symm
    refine prod_bij (fun p _ => p.val) ?_ ?_ ?_ (fun p _ => rfl)
    · intro p hp
      exact Nat.mem_primeFactors.mpr ⟨p.property,(mem_filter.mp hp).2,hn.ne'⟩
    · intro p _ q _ hp
      exact Subtype.ext hp
    · intro p hp
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact ⟨⟨p,hp⟩,mem_filter.mpr ⟨hc _ hd,hd⟩,rfl⟩
  rw [hφ,he,mul_assoc,factors,← prod_mul_distrib,prod_eq_one,mul_one]
  intro p _
  split_ifs
  · have h : 1 < (p.val:ℝ) := by linarith [two_le p]
    have hj := sub_pos.mpr h
    unfold f1
    field_simp
    ring
  simp

lemma factors_le (S : PS) (hn : 0 < n) :
    (n.totient:ℝ) * factors f1 S n ≤ n := by
  let T := S ∪ (range (n+1)).subtype Nat.Prime
  have hc : covers T n := by
    intro p hp
    exact mem_union_right _ (mem_subtype.mpr (mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_dvd hn hp))))
  exact (mul_le_mul_of_nonneg_left (factors_mono (subset_union_left (s₂:=(range (n+1)).subtype Nat.Prime)) n)
    (Nat.cast_nonneg n.totient)).trans_eq (covers_totient hn hc)

lemma factors_period (S : PS) (n k : ℕ) :
    factors f1 S (n + primorial S*k) = factors f1 S n := by
  refine prod_congr rfl fun p hp => ?_
  have hd := dvd_mul_of_dvd_left (p_dvd hp) k
  simp only [← Nat.dvd_add_iff_left hd]

-- At a finite prime cutoff the multiplicative weight is periodic.
-- Round down or up separately in each residue class.
noncomputable def runLimit (S : PS) (B : ℝ) (i : ℕ) :=
  B * factors f1 S i / primorial S

noncomputable def runs (S : PS) (B : ℝ) (extra i : ℕ) :=
  (range (⌊runLimit S B i⌋₊ + extra)).image fun k => i+primorial S*k

noncomputable def approxSet (S : PS) (B : ℝ) (extra : ℕ) :=
  (Icc 1 (primorial S)).biUnion (runs S B extra)

lemma count_runs (S : PS) (B : ℝ) (a : ℕ) :
    ((approxSet S B a).card:ℝ) =
      ∑ i ∈ Icc 1 (primorial S), ((⌊runLimit S B i⌋₊:ℝ)+a) := by
  have hp := prim_pos S
  have hd : (↑(Icc 1 (primorial S)) : Set ℕ).PairwiseDisjoint (runs S B a) := by
    intro i hi j hj hij
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨u,_,hu⟩ := mem_image.mp hk
    obtain ⟨v,_,hv⟩ := mem_image.mp hk'
    rcases lt_trichotomy u v with h|h|h
    · have := Nat.mul_le_mul_left (primorial S) h
      rw [Nat.mul_succ] at this
      omega
    · exact hij (by rw [h] at hu; omega)
    · have := Nat.mul_le_mul_left (primorial S) h
      rw [Nat.mul_succ] at this
      omega
  rw [approxSet,card_biUnion hd,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [runs,card_image_of_injective,card_range,Nat.cast_add]
  intro u v he
  exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel he)

lemma run_sum (S : PS) (B : ℝ) :
    ∑ i ∈ Icc 1 (primorial S), runLimit S B i = B*meanP f1 S := by
  have hp : (0:ℝ)<primorial S := by exact_mod_cast prim_pos S
  unfold runLimit
  rw [← sum_div,← mul_sum,sum_factors]
  field_simp

lemma lower_run (S : PS) (hB : 0 < B) :
    B*meanP f1 S - primorial S ≤ ((psiFinset B).card:ℝ) := by
  have hp : (0:ℝ)<primorial S := by exact_mod_cast prim_pos S
  have hsub : approxSet S B 0 ⊆ psiFinset B := by
    intro n hn
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi'
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    have hn' : 0 < i+primorial S*k := by omega
    have h1 := factors_le S hn'
    rw [factors_period] at h1
    have hf : (0:ℝ) < factors f1 S i := zero_lt_one.trans_le (factors_ge S i)
    have hk' : ((k:ℝ)+1) ≤ runLimit S B i := by
      have hr : k+1 ≤ ⌊runLimit S B i⌋₊ := mem_range.mp hk
      exact (show (k:ℝ)+1 ≤ ⌊runLimit S B i⌋₊ by exact_mod_cast hr).trans
        (Nat.floor_le (by unfold runLimit; positivity))
    have hbound := (le_div_iff₀ hp).mp hk'
    apply mem_psiFinset.mpr
    change (↑(i+primorial S*k).totient : ℝ) ≤ B
    apply le_of_mul_le_mul_right _ hf
    have hc : (i:ℝ) ≤ primorial S := by exact_mod_cast hi2
    push_cast at h1
    linarith
  apply le_trans _ (Nat.cast_le.mpr (card_le_card hsub))
  rw [count_runs,← run_sum]
  have hle := sum_le_sum (s:=Icc 1 (primorial S))
    (fun i _ => (Nat.lt_floor_add_one (runLimit S B i)).le)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc] at hle
  simpa using sub_le_iff_le_add.mpr (by simpa using hle :
    (∑ i ∈ Icc 1 (primorial S), runLimit S B i) ≤
    (∑ i ∈ Icc 1 (primorial S), (⌊runLimit S B i⌋₊:ℝ)) + primorial S)

lemma run_upper (S : PS) (hB : 0 < B) :
    ((approxSet S B 1).card:ℝ) ≤ B*meanP f1 S + primorial S := by
  rw [count_runs,sum_add_distrib,← run_sum,sum_const,nsmul_eq_mul,Nat.cast_one,mul_one,
    Nat.card_Icc,Nat.add_sub_cancel]
  refine add_le_add (sum_le_sum fun i _ => Nat.floor_le ?_) le_rfl
  have hx := (zero_lt_one.trans_le (factors_ge S i))
  unfold runLimit
  positivity

lemma run_contains (hn : 0 < n) (h : (n:ℝ) ≤ B*factors f1 S n) :
    n ∈ approxSet S B 1 := by
  let d := primorial S
  have hd : 0 < d := prim_pos S
  let i := (n-1)%d + 1
  let k := (n-1)/d
  have h1 : 1 ≤ i := Nat.succ_pos _
  have h2 : i ≤ d := Nat.mod_lt _ hd
  have he : i+primorial S*k = n := by
    have hh := Nat.mod_add_div (n-1) d
    change ((n-1)%d+1)+d*((n-1)/d)=n
    omega
  refine mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨h1,h2⟩,mem_image.mpr ⟨k,?_,he⟩⟩
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  rw [runLimit,le_div_iff₀ (by exact_mod_cast prim_pos S : (0:ℝ) < primorial S)]
  rw [← he,factors_period] at h
  push_cast at h
  linarith [Nat.cast_nonneg (α:=ℝ) i]

-- The decreasing kernel controls all exceptional denominators in one sum.
lemma exception_cost (hB : 0 < B) (hd : 0 < δ) (hd' : δ ≤ 1)
    {a u v : ℝ} (ha : 0 ≤ a) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h1 : a ≤ B*u) (h2 : (1+δ)*B*v < a) :
    δ/8 ≤ (u^2-v^2)*(B/(B+a))^2 := by
  have hpos := zero_lt_one.trans_le hu
  have h0 : 0 ≤ v := zero_le_one.trans hv
  have h3 : (1+δ)*v < u := by apply lt_of_mul_lt_mul_left _ hB.le; linarith
  have h4 : δ*u ≤ 2*(u-v) := by
    have h5 := mul_lt_mul_of_pos_left h3 (show 0 < 2-δ by linarith)
    have h6 := mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hd')) h0
    linarith
  have h7 : δ/2*u^2 ≤ u^2-v^2 := by
    have h8 := mul_nonneg h0 (show 0 ≤ u-v by nlinarith)
    linarith [mul_le_mul_of_nonneg_right h4 hpos.le]
  have hk : 1/2 ≤ u*(B/(B+a)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hu hB.le]
  calc
    _ = δ/2*(1/2)^2 := by ring
    _ ≤ δ/2*(u*(B/(B+a)))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hk _) (by positivity)
    _ = δ/2*u^2*(B/(B+a))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h7 (sq_nonneg _)

lemma upper_run (S : PS) (hB : 0 < B) (hd : 0 < δ) (hd' : δ ≤ 1)
    {η : ℝ} (ht : ∀ T : PS, S ⊆ T → meanP f2 T - meanP f2 S ≤ η) :
    ((psiFinset B).card:ℝ) ≤ (1+δ)*B*meanP f1 S + primorial S + 1 + B*η*8/δ := by
  let P := approxSet S ((1+δ)*B) 1
  let A := psiFinset B \ insert 0 P
  let N := psiBound B
  let T := S ∪ (range (N+1)).subtype Nat.Prime
  have hst : S ⊆ T := subset_union_left
  have hsub : A ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hm,hn'⟩ := mem_sdiff.mp hn
    have hi : n < N := mem_range.mp (mem_filter.mp hm).1
    have hz : n ≠ 0 := fun he => hn' (mem_insert.mpr (Or.inl he))
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz,hi.le⟩
  have hcost (n) (hn : n ∈ A) :
      δ/8 ≤ (factors f2 T n - factors f2 S n)*kernel B n := by
    obtain ⟨hm,hn'⟩ := mem_sdiff.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hsub hn)
    have hc : covers T n := fun p hp => mem_union_right _ (mem_subtype.mpr (mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_of_dvd h1 hp).trans h2))))
    have hφ : (n.totient:ℝ) ≤ B := (mem_filter.mp hm).2
    have h3 := factors_ge T n
    rw [factors_sq,factors_sq,kernel]
    apply exception_cost hB hd hd' (Nat.cast_nonneg _) h3 (factors_ge _ _)
    · exact (covers_totient h1 hc).ge.trans (mul_le_mul_of_nonneg_right hφ
        (zero_le_one.trans h3))
    exact lt_of_not_ge fun hh => hn' (mem_insert_of_mem (run_contains h1 hh))
  have hnn (n : ℕ) (_ : n ∈ Icc 1 N) (_ : n ∉ A) :
      0 ≤ (factors f2 T n - factors f2 S n)*kernel B n := by
    rw [factors_sq,factors_sq]
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (zero_le_one.trans (factors_ge S n))
      (factors_mono hst n) _)) (sq_nonneg _)
  have hh := (sum_le_sum hcost).trans ((sum_le_sum_of_subset_of_nonneg hsub hnn).trans
    ((tail_bound hB N hst).trans (mul_le_mul_of_nonneg_left (ht T hst) hB.le)))
  rw [sum_const,nsmul_eq_mul] at hh
  have ha : (A.card:ℝ) ≤ B*η*8/δ := by rw [le_div_iff₀ hd]; linarith
  have hb : (P.card:ℝ) ≤ (1+δ)*B*meanP f1 S + primorial S := run_upper S (by positivity)
  have hcount : (psiFinset B).card ≤ P.card + 1 + A.card := by
    have hs : psiFinset B ⊆ insert 0 P ∪ A := by
      intro n hn
      by_cases hp : n ∈ insert 0 P
      · exact mem_union_left _ hp
      exact mem_union_right _ (mem_sdiff.mpr ⟨hn,hp⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_insert_le _ _) le_rfl))
  exact (Nat.cast_le.mpr hcount : ((psiFinset B).card:ℝ) ≤ _).trans
    (by push_cast; linarith)

lemma psi_card (B : ℝ) : Nat.card (psiSet B) = (psiFinset B).card := by
  have h : psiSet B = ↑(psiFinset B) := Set.ext fun _ => mem_psiFinset.symm
  rw [Nat.card_coe_set_eq,h,Set.ncard_coe_finset]

lemma psi_asymptotic : Tendsto (fun B : ℝ => ((psiFinset B).card:ℝ)/B) atTop (𝓝 mainC) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hC := main_pos
  let δ := min 1 (ε/(8*mainC))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := min_le_left _ _
  have hdc := (le_div_iff₀ (by positivity : 0 < 8*mainC)).mp
    (show δ ≤ ε/(8*mainC) from min_le_right _ _)
  let η := δ*ε/64
  obtain ⟨D,hD⟩ := second_limit
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨S,hS⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp mean_limit _ (show 0<ε/8 by positivity)).and
     (Metric.tendsto_nhds.mp hD _ (show 0<η/2 by positivity)))
  have ht (T : PS) (h : S ⊆ T) : meanP f2 T - meanP f2 S ≤ η := by
    have h1 := (hS T h).2
    have h2 := (hS S le_rfl).2
    rw [Real.dist_eq,abs_lt] at h1 h2
    linarith
  have h1 := (hS S le_rfl).1
  rw [Real.dist_eq,abs_lt] at h1
  have h2 : (1+δ)*meanP f1 S ≤ mainC+3*ε/8 := by
    linarith [mul_le_mul_of_nonneg_left h1.2.le hd.le,
      mul_le_mul_of_nonneg_right hd' hε.le]
  filter_upwards [eventually_gt_atTop (8*((primorial S:ℝ)+1)/ε)] with B hB
  have hb : 0 < B := lt_trans (by positivity) hB
  have hsmall := (div_lt_iff₀ hε).mp hB
  have hu := upper_run S hb hd hd' ht
  have hl := lower_run S hb
  rw [show B*η*8/δ=B*ε/8 by unfold η; field_simp; ring] at hu
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hb]
    linarith [mul_lt_mul_of_pos_left h1.1 hb,mul_pos hb hε]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_left h2 hb.le,mul_pos hb hε]

theorem prove_claim_2 : Audit.A2601.claim_2 := by
  simp only [claim_2,psi_card]
  exact psi_asymptotic

noncomputable def countPsi (k : ℕ) : ℝ := (psiFinset k).card
noncomputable def accumulated (m : ℕ) := ∑ k ∈ range m, countPsi k

lemma count_limit : Tendsto (fun k : ℕ => countPsi k/k) atTop (𝓝 mainC) :=
  psi_asymptotic.comp tendsto_natCast_atTop_atTop

lemma uniform_error {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, |countPsi m-mainC*m| ≤ ε*m+K := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp count_limit _ hε).and (eventually_gt_atTop 0))
  let K := ∑ m ∈ range N, |countPsi m-mainC*m|
  have hk : 0 ≤ K := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K,hk,fun m => ?_⟩
  rcases lt_or_ge m N with h|h
  · exact (single_le_sum (f:=fun i => |countPsi i-mainC*i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr h)).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨hx,hm⟩ := hN m h
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [Real.dist_eq,abs_lt] at hx
  rw [abs_le]
  constructor <;> linarith [(lt_div_iff₀ hp).mp (lt_sub_iff_add_lt.mp hx.1),
    (div_lt_iff₀ hp).mp (sub_lt_iff_lt_add.mp hx.2)]

lemma index_sum (m : ℕ) : 2 * (∑ k ∈ range m, (k:ℝ)) = m*((m:ℝ)-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

lemma accumulated_limit :
    Tendsto (fun m : ℕ => accumulated m / (m:ℝ)^2) atTop (𝓝 (mainC/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK,he⟩ := uniform_error hε
  have hc := main_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((2*K+mainC)/ε))] with m hm
  have hp : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have ht := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hm) hp
  have h1 := (abs_sum_le_sum_abs (fun k => countPsi k-mainC*k) (range m)).trans
    (sum_le_sum (fun i _ => he i))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,
    nsmul_eq_mul,card_range,abs_le] at h1
  have hj := index_sum m
  unfold accumulated
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ (sq_pos_of_pos hp),div_lt_iff₀ (sq_pos_of_pos hp)]
  constructor <;> linarith only [h1,ht,congrArg (fun x => ε*x) hj,
    congrArg (fun x => mainC*x) hj,mul_pos hp hε,mul_pos hp hc]

-- Summation by layers applies equally to a complete sublevel set and
-- to an arbitrary set of distinct positive integers.
lemma layer_count (A : Finset ℕ) (m : ℕ) :
    (∑ n ∈ A, min m n.totient) + (∑ k ∈ range m, (A ∩ psiFinset k).card) = m*A.card := by
  have ha (n : ℕ) : min m n.totient =
      ∑ k ∈ range m, if k<n.totient then 1 else 0 := by
    rw [← card_filter,show (range m).filter (· < n.totient) = range (min m n.totient) by
      ext i; simp [lt_min_iff],card_range]
  have hb (k : ℕ) : A ∩ psiFinset k = A.filter (fun n => ¬ k<n.totient) := by
    ext n
    simp only [mem_inter,mem_psiFinset,psiSet,Set.mem_ofPred_eq,mem_filter,not_lt,Nat.cast_le]
  simp_rw [ha,hb]
  rw [sum_comm,← sum_add_distrib]
  have hc (k : ℕ) : (∑ n ∈ A, if k<n.totient then 1 else 0) +
      (A.filter fun n => ¬ k<n.totient).card = A.card := by
    rw [← card_filter,card_filter_add_card_filter_not]
  simp only [hc,sum_const,card_range,smul_eq_mul]

lemma sum_phi (m : ℕ) :
    (∑ n ∈ psiFinset m, (n.totient:ℝ)) = m*countPsi m-accumulated m := by
  have he := layer_count (psiFinset m) m
  have h1 (n) (hn : n ∈ psiFinset m) : min m n.totient = n.totient := by
    exact min_eq_right (Nat.cast_le (α:=ℝ) |>.mp (mem_psiFinset.mp hn))
  have h2 (k) (hk : k ∈ range m) : psiFinset m ∩ psiFinset k = psiFinset k := by
    apply inter_eq_right.mpr
    intro n hn
    exact mem_psiFinset.mpr ((show (n.totient:ℝ) ≤ k from mem_psiFinset.mp hn).trans
      (Nat.cast_le.mpr (mem_range.mp hk).le))
  rw [sum_congr rfl h1,sum_congr rfl (fun k hk => congrArg Finset.card (h2 k hk))] at he
  unfold accumulated countPsi
  apply eq_sub_iff_add_eq.mpr
  exact_mod_cast he

lemma zeta_cap {k : ℕ} (hk : 1 < k) (R : ℝ → ℝ)
    (hR : ∀ x : ℝ, 8 ≤ x → 0 ≤ R x)
    (hb : ∑ n ∈ range 9, ((n:ℝ)^k)⁻¹ + R 8 ≤ B)
    (hs : ∀ x : ℝ, 8 ≤ x → ((x+1)^k)⁻¹ + R (x+1) ≤ R x) :
    zetaR k ≤ B := by
  rw [zeta_series hk]
  apply le_of_tendsto (Real.summable_nat_pow_inv.mpr hk).hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 9] with m hm
  have hh : (∑ n ∈ range m, ((n:ℝ)^k)⁻¹) + R (m-1) ≤ B := by
    induction m,hm using Nat.le_induction with
    | base => norm_num at hb ⊢; exact hb
    | succ m hm ih =>
      rw [sum_range_succ]
      push_cast
      have h9 : (9:ℝ) ≤ m := by exact_mod_cast hm
      have h := hs (m-1) (by linarith)
      rw [sub_add_cancel] at h
      rw [add_sub_cancel_right]
      linarith
  have hh' : (9:ℝ) ≤ m := by exact_mod_cast hm
  exact (le_add_of_nonneg_right (hR _ (by linarith))).trans hh

lemma main_lt_two : mainC < 2 := by
  have h2 : zetaR 2 ≤ 1.653 := by
    apply zeta_cap (by decide) (fun x => 1/x) (fun x hx => by positivity)
    · norm_num [sum_range_succ]
    intro x hx
    have h : 0 < x := by linarith
    field_simp
    linarith
  have h3 : zetaR 3 ≤ 1.203 := by
    apply zeta_cap (by decide) (fun x => 1/(2*x^2)) (fun x hx => by positivity)
    · norm_num [sum_range_succ]
    intro x hx
    have h : 0 < x := by linarith
    field_simp
    nlinarith
  have h6 := zeta_ge (k:=6) (by decide)
  rw [mainC,div_lt_iff₀ (zero_lt_one.trans_le h6)]
  linarith [mul_le_mul h2 h3 (zero_le_one.trans (zeta_ge (k:=3) (by decide))) (by norm_num)]

lemma fraction_card (B : ℝ) :
    (Nat.card (fSet B):ℝ) ≤ ∑ n ∈ psiFinset B, (n.totient:ℝ) := by
  let R (b : ℕ) := ((Ico 1 (1+b)).filter (fun a => b.Coprime a)).image
    (fun a : ℕ => (a:ℚ)/b)
  have hs : fSet B ⊆ ↑((psiFinset B).biUnion R) := by
    rintro x ⟨b,a,hb,ha,hc,hd,rfl⟩
    exact mem_biUnion.mpr ⟨b,mem_psiFinset.mpr hb,mem_image.mpr
      ⟨a,mem_filter.mpr ⟨mem_Ico.mpr ⟨ha,by omega⟩,hd.symm⟩,rfl⟩⟩
  rw [Nat.card_coe_set_eq,← Nat.cast_sum]
  apply Nat.cast_le.mpr
  refine (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  apply card_biUnion_le.trans
  refine sum_le_sum fun b _ => ?_
  exact card_image_le.trans_eq (Nat.filter_coprime_Ico_eq_totient b 1)

lemma phi_limit :
    Tendsto (fun m : ℕ => (∑ n ∈ psiFinset m, (n.totient:ℝ))/(m:ℝ)^2)
      atTop (𝓝 (mainC/2)) := by
  have hh := count_limit.sub accumulated_limit
  rw [show mainC-mainC/2=mainC/2 by ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [sum_phi]
  field_simp

theorem prove_claim_4 : Audit.A2601.claim_4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (phi_limit.eventually_lt_const
    (show mainC/2 < 1 by linarith [main_lt_two]))
  refine ⟨(N:ℝ)+1,fun B hB => ?_⟩
  have h0 : (1:ℝ) ≤ B := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have h1 : 0 < ⌊B⌋₊ := Nat.floor_pos.mpr h0
  have h2 : N ≤ ⌊B⌋₊ := Nat.le_floor (by linarith)
  have he : psiFinset B = psiFinset ⌊B⌋₊ := by
    ext n
    simp only [mem_psiFinset,psiSet,Set.mem_ofPred_eq,Nat.cast_le]
    exact (Nat.le_floor_iff (zero_le_one.trans h0)).symm
  apply (fraction_card B).trans
  rw [he]
  have hu := (div_lt_iff₀ (show 0 < (⌊B⌋₊:ℝ)^2 by positivity)).mp (hN _ h2)
  rw [one_mul] at hu
  exact hu.le.trans (pow_le_pow_left₀ (by positivity) (Nat.floor_le (zero_le_one.trans h0)) _)

lemma rank_bound (A : Finset ℕ) (m : ℕ) :
    (m:ℝ)*A.card - accumulated m ≤ ∑ n ∈ A, (n.totient:ℝ) := by
  have h1 : m*A.card ≤ (∑ n ∈ A, n.totient) +
      ∑ k ∈ range m, (psiFinset k).card := by
    rw [← layer_count A m]
    exact Nat.add_le_add (sum_le_sum fun n _ => min_le_right _ _)
      (sum_le_sum fun k _ => card_le_card inter_subset_right)
  rw [sub_le_iff_le_add]
  unfold accumulated countPsi
  exact_mod_cast h1

noncomputable def level (x : ℝ) := ⌊mainC⁻¹ * x⌋₊

lemma rank_limit :
    Tendsto (fun x : ℝ => ((level x:ℝ)*x-accumulated (level x))/x^2)
      atTop (𝓝 (1/2*mainC⁻¹)) := by
  have hc := main_pos
  have hlt : Tendsto level atTop atTop := tendsto_nat_floor_atTop.comp
    (tendsto_id.const_mul_atTop (inv_pos.mpr hc))
  have hv : Tendsto (fun x => (level x:ℝ) / x) atTop (𝓝 mainC⁻¹) :=
    tendsto_nat_floor_mul_div_atTop (inv_pos.mpr hc).le
  have he := hv.sub ((accumulated_limit.comp hlt).mul (hv.pow 2))
  rw [show mainC⁻¹-mainC/2*(mainC⁻¹)^2=1/2*mainC⁻¹ by field_simp; ring] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0,hlt.eventually (eventually_gt_atTop 0)] with x hx hn
  simp only [Function.comp_apply]
  field_simp

lemma log_scale (hd : 0 < δ) :
    Tendsto (fun x : ℝ => Real.log (δ*x) / Real.log x) atTop (𝓝 1) := by
  have h := (Real.tendsto_log_atTop.const_div_atTop (Real.log δ)).add
    (tendsto_const_nhds (x:=(1:ℝ)))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [Real.log_mul hd.ne' (zero_lt_one.trans hx).ne',add_div,div_self (Real.log_pos hx).ne']

lemma eventual_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ ε/2*x ∧
      (1/2*mainC⁻¹-ε)*(x^2*Real.log x) ≤
        ((level x:ℝ)*x-accumulated (level x) - x*(ε/2*x))*Real.log (ε/2*x) := by
  have he' : 0 < ε/2 := by positivity
  have h := (rank_limit.sub (tendsto_const_nhds (x:=ε/2))).mul (log_scale he')
  rw [mul_one] at h
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_id.const_mul_atTop he').eventually (eventually_ge_atTop 1),
    h.eventually_const_lt (show 1/2*mainC⁻¹-ε < 1/2*mainC⁻¹-ε/2 by linarith)] with x hx h1 h2
  refine ⟨h1,?_⟩
  have hp := Real.log_pos hx
  have hx0 := zero_lt_one.trans hx
  have hh := mul_le_mul_of_nonneg_right h2.le (show 0 ≤ x^2*Real.log x by positivity)
  apply hh.trans_eq
  field_simp

lemma weighted_bound (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a) (m : ℕ) (hB : 1 ≤ B) :
    ((m:ℝ)*A.card-accumulated m-A.card*B)*Real.log B ≤
      ∑ n ∈ A, (n.totient:ℝ)*Real.log n := by
  have hl := Real.log_nonneg hB
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub (rank_bound A m) le_rfl) hl)
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib,sum_mul]
  refine sum_le_sum fun n hn => ?_
  have h : (1:ℝ) ≤ n := by exact_mod_cast hA n hn
  have ht : (n.totient:ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  rcases le_total B n with h1|h1
  · exact (mul_le_mul_of_nonneg_right (sub_le_self _ (zero_le_one.trans hB)) hl).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hB) h1) (Nat.cast_nonneg _))
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht.trans h1)) hl).trans
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h))

theorem prove_claim_6 : Audit.A2601.claim_6 := by
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually (eventual_lower he))
  refine ⟨N,fun D b hD hb hp => ?_⟩
  obtain ⟨h1,h2⟩ := hN D hD
  let A := univ.image b
  have hA : ∀ n ∈ A, 1 ≤ n := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact hp i
  have h3 := weighted_bound A hA (level D) h1
  rw [show A.card=D by rw [show A=univ.image b from rfl,card_image_of_injective _ hb,
    card_univ,Fintype.card_fin]] at h3
  have h4 := h2.trans h3
  have hn (i : Fin D) : (0:ℝ) < b i := by exact_mod_cast hp i
  have hx : 0 < ∏ i, (b i : ℝ)^(b i).totient := prod_pos fun i _ => pow_pos (hn i) _
  apply (Real.log_le_log_iff (Real.exp_pos _) hx).mp
  rw [Real.log_exp,Real.log_prod (fun i _ => (pow_pos (hn i) _).ne')]
  simp_rw [Real.log_pow]
  unfold A at h4
  rw [sum_image hb.injOn] at h4
  rw [mainC,inv_div] at h4
  exact h4

end Sub.S8424
