import Audit.A1638

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6403

/-
  Proof of Audit.A1638.claim_1 (arXiv:1911.08458 Theorem 1.1, Lai-Yu 2020):
  Lower bound (c_0 - eps) * sqrt(s / log s) for the number of irrational odd zeta values up to s.
-/

/- Part 1: Real zeta values, Euler product for C_phi = Z(2) Z(3) / Z(6), and numeric bounds -/

noncomputable def zetaVal (k : ℕ) : ℝ :=
  ∑' m : ℕ, (((m : ℝ) + 1) ^ k)⁻¹

noncomputable def cPhi : ℝ :=
  zetaVal 2 * zetaVal 3 / zetaVal 6

lemma summable_inv_pow_nat (k : ℕ) (hk : 2 ≤ k) :
    Summable (fun n : ℕ => ((n : ℝ) ^ k)⁻¹) := by
  have hk' : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  simpa [Real.rpow_natCast] using Real.summable_nat_rpow_inv.mpr hk'

lemma zetaVal_eq_tsum_nat (k : ℕ) (hk : 2 ≤ k) :
    zetaVal k = ∑' n : ℕ, ((n : ℝ) ^ k)⁻¹ := by
  unfold zetaVal
  have hsum := summable_inv_pow_nat k hk
  rw [hsum.tsum_eq_zero_add]
  have h0 : ((0 : ℝ) ^ k)⁻¹ = 0 := by
    rw [zero_pow (by omega), inv_zero]
  simp [h0]

lemma zetaVal_pos (k : ℕ) (hk : 2 ≤ k) : 0 < zetaVal k := by
  unfold zetaVal
  have hsum : Summable (fun m : ℕ => (((m : ℝ) + 1) ^ k)⁻¹) := by
    have := (summable_inv_pow_nat k hk).comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ] using this
  have h0 : (0 : ℝ) < (((0 : ℕ) : ℝ) + 1) ^ k := by positivity
  calc (0 : ℝ) < ((((0 : ℕ) : ℝ) + 1) ^ k)⁻¹ := inv_pos.mpr h0
    _ ≤ ∑' m : ℕ, (((m : ℝ) + 1) ^ k)⁻¹ :=
        hsum.le_tsum 0 (fun m _ => by positivity)

lemma zetaVal_ge_one (k : ℕ) (hk : 2 ≤ k) : 1 ≤ zetaVal k := by
  unfold zetaVal
  have hsum : Summable (fun m : ℕ => (((m : ℝ) + 1) ^ k)⁻¹) := by
    have := (summable_inv_pow_nat k hk).comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ] using this
  calc (1 : ℝ) = ((((0 : ℕ) : ℝ) + 1) ^ k)⁻¹ := by simp
    _ ≤ ∑' m : ℕ, (((m : ℝ) + 1) ^ k)⁻¹ :=
        hsum.le_tsum 0 (fun m _ => by positivity)

lemma finset_one_le_prod_real {α : Type*} {s : Finset α} {f : α → ℝ}
    (h1 : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hfa : 1 ≤ f a := h1 a (Finset.mem_insert_self a t)
    have hft : 1 ≤ ∏ x ∈ t, f x := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

lemma finset_prod_le_of_subset_one_le {α : Type*} [DecidableEq α] {s t : Finset α}
    (hsub : s ⊆ t) {f : α → ℝ} (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ t \ s, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hsub]
  have hge : 1 ≤ ∏ x ∈ t \ s, f x := finset_one_le_prod_real h1
  have hnn : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg h0
  nlinarith

lemma nat_prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {α : Type*} (s : Finset α) (f : α → ℕ)
    (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih h2
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

lemma finsupp_sum_apply_nat {α : Type*} (s : Finset α) (g : α → ℕ →₀ ℕ) (p : ℕ) :
    (∑ x ∈ s, g x) p = ∑ x ∈ s, g x p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

lemma nat_prod_primeFactors_pow (n : ℕ) (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at h

lemma finset_prod_le_prod_nonneg {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ x ∈ t, f x := Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hgt := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hga hgt hft (le_trans hfa hga)

lemma finset_prod_rpow {α : Type*} (s : Finset α) (f : α → ℝ) (r : ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∏ x ∈ s, f x) ^ r = ∏ x ∈ s, (f x) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))),
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

lemma nat_coprime_mod_left (a b : ℕ) : Nat.Coprime (a % b) b ↔ Nat.Coprime a b := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm a b, Nat.gcd_rec b a]

lemma tendsto_finset_prod_real {α : Type*} (s : Finset α) (f : α → ℕ → ℝ) (g : α → ℝ)
    (h : ∀ x ∈ s, Filter.Tendsto (f x) Filter.atTop (nhds (g x))) :
    Filter.Tendsto (fun n => ∏ x ∈ s, f x n) Filter.atTop (nhds (∏ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a t)).mul (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma tendsto_eulerProd_zetaVal (k : ℕ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - ((p : ℝ) ^ k)⁻¹)⁻¹)
      Filter.atTop (nhds (zetaVal k)) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => ((n : ℝ) ^ k)⁻¹
      map_zero' := by simp [zero_pow (by omega : k ≠ 0)]
      map_one' := by simp
      map_mul' := fun a b => by simp only [Nat.cast_mul, mul_pow, mul_inv_rev, mul_comm] }
  have hsum : Summable (fun n : ℕ => ‖f n‖) := by
    refine (summable_inv_pow_nat k hk).congr (fun n => ?_)
    change ((n : ℝ) ^ k)⁻¹ = ‖((n : ℝ) ^ k)⁻¹‖
    exact (Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg n) k))).symm
  have h := EulerProduct.eulerProduct_completely_multiplicative hsum
  have hf_eq : (∑' n : ℕ, f n) = zetaVal k := (zetaVal_eq_tsum_nat k hk).symm
  rw [hf_eq] at h
  exact h

lemma eulerFactor_cPhi (p : ℕ) (hp : p.Prime) :
    (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ * (1 - ((p : ℝ) ^ 3)⁻¹)⁻¹ / (1 - ((p : ℝ) ^ 6)⁻¹)⁻¹ =
      1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp2_ge : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hp3_ge : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
  have hp6_ge : (64 : ℝ) ≤ (p : ℝ) ^ 6 := by
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ (p : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hp2 6
  have h12 : 1 - ((p : ℝ) ^ 2)⁻¹ = ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 := by field_simp [hp0]
  have h13 : 1 - ((p : ℝ) ^ 3)⁻¹ = ((p : ℝ) ^ 3 - 1) / (p : ℝ) ^ 3 := by field_simp [hp0]
  have h16 : 1 - ((p : ℝ) ^ 6)⁻¹ = ((p : ℝ) ^ 6 - 1) / (p : ℝ) ^ 6 := by field_simp [hp0]
  rw [h12, h13, h16]
  field_simp [hp0, hpm1, show (p : ℝ) ^ 2 - 1 ≠ 0 by linarith,
    show (p : ℝ) ^ 3 - 1 ≠ 0 by linarith, show (p : ℝ) ^ 6 - 1 ≠ 0 by linarith]
  ring

lemma tendsto_eulerProd_cPhi :
    Filter.Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))))
      Filter.atTop (nhds cPhi) := by
  have h2 := tendsto_eulerProd_zetaVal 2 (by decide)
  have h3 := tendsto_eulerProd_zetaVal 3 (by decide)
  have h6 := tendsto_eulerProd_zetaVal 6 (by decide)
  have hcomb := (h2.mul h3).div h6 (ne_of_gt (zetaVal_pos 6 (by decide)))
  refine hcomb.congr (fun N => ?_)
  dsimp only [Pi.div_apply, Pi.mul_apply]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  exact eulerFactor_cPhi p (Nat.prime_of_mem_primesBelow hp)

lemma eulerProd_cPhi_mono :
    Monotone (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
  intro a b hab
  have hsub : Nat.primesBelow a ⊆ Nat.primesBelow b := by
    intro p hp
    exact Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le (Nat.mem_primesBelow.mp hp).1 hab,
      (Nat.mem_primesBelow.mp hp).2⟩
  refine finset_prod_le_of_subset_one_le hsub (fun p hp => ?_) (fun p hp => ?_)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    have : (0 : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    linarith
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1).two_le
    have : (0 : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    linarith

lemma eulerProd_cPhi_le (N : ℕ) :
    ∏ p ∈ Nat.primesBelow N, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ cPhi :=
  ge_of_tendsto tendsto_eulerProd_cPhi
    (Filter.eventually_atTop.mpr ⟨N, fun _ hM => eulerProd_cPhi_mono hM⟩)

lemma cPhi_pos : 0 < cPhi := by
  unfold cPhi
  exact div_pos (mul_pos (zetaVal_pos 2 (by decide)) (zetaVal_pos 3 (by decide)))
    (zetaVal_pos 6 (by decide))

lemma zetaVal_two_lt : zetaVal 2 < 165 / 100 := by
  unfold zetaVal
  have hsum : Summable (fun m : ℕ => (((m : ℝ) + 1) ^ 2)⁻¹) := by
    have := (summable_inv_pow_nat 2 (by decide)).comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ] using this
  have htail_has : HasSum (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 10) - 1 / ((m : ℝ) + 11)) (1 / 10) := by
    have htele : ∀ N : ℕ, (∑ m ∈ Finset.range N, ((1 : ℝ) / ((m : ℝ) + 10) - 1 / ((m : ℝ) + 11))) =
        1 / 10 - 1 / ((N : ℝ) + 10) := by
      intro N
      induction N with
      | zero => norm_num
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have htend : Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N,
        ((1 : ℝ) / ((m : ℝ) + 10) - 1 / ((m : ℝ) + 11))) Filter.atTop (nhds (1 / 10 : ℝ)) := by
      simp_rw [htele]
      have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 10)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 9)).congr (fun N => by
          simp only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat]; ring_nf)
      simpa using tendsto_const_nhds.sub h0
    exact (hasSum_iff_tendsto_nat_of_nonneg (fun m => by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)) _).mpr htend
  rw [← hsum.sum_add_tsum_nat_add 10]
  have hsum10 : ∑ i ∈ Finset.range 10, (((i : ℝ) + 1) ^ 2)⁻¹ =
      1 + 1 / 4 + 1 / 9 + 1 / 16 + 1 / 25 + 1 / 36 + 1 / 49 + 1 / 64 + 1 / 81 + 1 / 100 := by
    simp [Finset.sum_range_succ]; norm_num
  have htail_le : (∑' m : ℕ, ((((m + 10 : ℕ) : ℝ) + 1) ^ 2)⁻¹) ≤ 1 / 10 := by
    rw [← htail_has.tsum_eq]
    refine Summable.tsum_le_tsum (fun m => ?_)
      ((summable_nat_add_iff 10).mpr hsum) htail_has.summable
    have hm10 : (0 : ℝ) < (m : ℝ) + 10 := by positivity
    have hm11 : (0 : ℝ) < (m : ℝ) + 11 := by positivity
    have heq : (1 : ℝ) / ((m : ℝ) + 10) - 1 / ((m : ℝ) + 11) = 1 / (((m : ℝ) + 10) * ((m : ℝ) + 11)) := by
      field_simp [ne_of_gt hm10, ne_of_gt hm11]; ring
    rw [heq, Nat.cast_add, Nat.cast_ofNat, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  rw [hsum10]
  linarith

lemma zetaVal_three_lt : zetaVal 3 < 121 / 100 := by
  unfold zetaVal
  have hsum : Summable (fun m : ℕ => (((m : ℝ) + 1) ^ 3)⁻¹) := by
    have := (summable_inv_pow_nat 3 (by decide)).comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ] using this
  have htail_has : HasSum (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 8) - 1 / ((m : ℝ) + 9)) (1 / 8) := by
    have htele : ∀ N : ℕ, (∑ m ∈ Finset.range N, ((1 : ℝ) / ((m : ℝ) + 8) - 1 / ((m : ℝ) + 9))) =
        1 / 8 - 1 / ((N : ℝ) + 8) := by
      intro N
      induction N with
      | zero => norm_num
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have htend : Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N,
        ((1 : ℝ) / ((m : ℝ) + 8) - 1 / ((m : ℝ) + 9))) Filter.atTop (nhds (1 / 8 : ℝ)) := by
      simp_rw [htele]
      have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 8)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 7)).congr (fun N => by
          simp only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat]; ring_nf)
      simpa using tendsto_const_nhds.sub h0
    exact (hasSum_iff_tendsto_nat_of_nonneg (fun m => by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)) _).mpr htend
  rw [← hsum.sum_add_tsum_nat_add 8]
  have hsum8 : ∑ i ∈ Finset.range 8, (((i : ℝ) + 1) ^ 3)⁻¹ =
      1 + 1 / 8 + 1 / 27 + 1 / 64 + 1 / 125 + 1 / 216 + 1 / 343 + 1 / 512 := by
    simp [Finset.sum_range_succ]; norm_num
  have htail_le : (∑' m : ℕ, ((((m + 8 : ℕ) : ℝ) + 1) ^ 3)⁻¹) ≤ (1 / 9) * (1 / 8) := by
    rw [← htail_has.tsum_eq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun m => ?_)
      ((summable_nat_add_iff 8).mpr hsum) (htail_has.summable.mul_left (1 / 9))
    have hm8 : (0 : ℝ) < (m : ℝ) + 8 := by positivity
    have hm9 : (0 : ℝ) < (m : ℝ) + 9 := by positivity
    have heq : (1 / 9 : ℝ) * (1 / ((m : ℝ) + 8) - 1 / ((m : ℝ) + 9)) =
        1 / (9 * ((m : ℝ) + 8) * ((m : ℝ) + 9)) := by
      field_simp [ne_of_gt hm8, ne_of_gt hm9]; ring
    rw [heq, Nat.cast_add, Nat.cast_ofNat, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hsq : 9 * ((m : ℝ) + 8) ≤ ((m : ℝ) + 9) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt hm9)
    linarith [show ((m : ℝ) + 9) ^ 2 * ((m : ℝ) + 9) = ((m : ℝ) + 9) ^ 3 by ring]
  rw [hsum8]
  linarith

lemma cPhi_lt_two : cPhi < 2 := by
  unfold cPhi
  have h2 := zetaVal_two_lt
  have h3 := zetaVal_three_lt
  have h6 := zetaVal_ge_one 6 (by decide)
  have h2p := zetaVal_pos 2 (by decide)
  have h3p := zetaVal_pos 3 (by decide)
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/- Part 2: Elementary inverse totient asymptotics |psiPos B| / B -> cPhi -/

lemma totient_sq_ge_half (b : ℕ) (hb : 1 ≤ b) : b ≤ 2 * (Nat.totient b) ^ 2 := by
  induction b using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; decide
    have hn2 : 2 ≤ n := by omega
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    let k := n.factorization p
    have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpdvd
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    let m := n / p ^ k
    have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
    have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
    have hcop : Nat.Coprime (p ^ k) m := by
      refine Nat.Coprime.pow_left k ?_
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have h1 : p ^ (k + 1) ∣ n := by
        rw [hnm, pow_succ]
        exact mul_dvd_mul_left (p ^ k) hpm
      have h2 := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
      omega
    have hm_lt : m < n := by
      have hpk2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      nlinarith
    have hphi_mul : Nat.totient n = Nat.totient (p ^ k) * Nat.totient m := by
      rw [hnm, Nat.totient_mul hcop]
    have hphi_pk : Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1) := by
      rw [Nat.totient_prime_pow hp (by omega)]
    by_cases hp2 : p = 2
    · have hm_odd : ¬ (2 ∣ m) := by
        intro h2m
        have := hcop.gcd_eq_one
        have hdvd2 : 2 ∣ Nat.gcd (p ^ k) m := Nat.dvd_gcd (by rw [hp2]; exact dvd_pow_self 2 (by omega)) h2m
        rw [this] at hdvd2; omega
      -- Actually any odd m satisfies m <= (phi m)^2!
      have hodd_sq : ∀ x : ℕ, 1 ≤ x → ¬ (2 ∣ x) → x ≤ (Nat.totient x) ^ 2 := by
        intro x
        induction x using Nat.strongRecOn with
        | ind y ihy =>
          intro hy hodd
          by_cases hy1 : y = 1
          · subst hy1; decide
          let q := y.minFac
          have hq : q.Prime := Nat.minFac_prime (by omega)
          have hqdvd : q ∣ y := Nat.minFac_dvd y
          have hq3 : 3 ≤ q := by
            have := hq.two_le
            by_contra hlt
            have hq2 : q = 2 := by omega
            rw [hq2] at hqdvd; exact hodd hqdvd
          let e := y.factorization q
          have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hq (by omega) hqdvd
          have hqe_dvd : q ^ e ∣ y := Nat.ordProj_dvd y q
          let r := y / q ^ e
          have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (by omega) hqe_dvd) (pow_pos hq.pos e)
          have hyr : y = q ^ e * r := (Nat.mul_div_cancel' hqe_dvd).symm
          have hcopr : Nat.Coprime (q ^ e) r := by
            refine Nat.Coprime.pow_left e ?_
            rw [hq.coprime_iff_not_dvd]
            intro hqr
            have h1 : q ^ (e + 1) ∣ y := by
              rw [hyr, pow_succ]; exact mul_dvd_mul_left (q ^ e) hqr
            have h2 := (hq.pow_dvd_iff_le_factorization (by omega)).mp h1
            omega
          have hr_lt : r < y := by
            have hqe3 : 3 ≤ q ^ e := le_trans hq3 (Nat.le_self_pow (by omega) q)
            nlinarith
          have hr_odd : ¬ (2 ∣ r) := fun h2r => hodd (dvd_trans h2r (by rw [hyr]; exact dvd_mul_left r _))
          have hihr := ihy r hr_lt hr_pos hr_odd
          have hqe_le : q ^ e ≤ (Nat.totient (q ^ e)) ^ 2 := by
            rw [Nat.totient_prime_pow hq (by omega), mul_pow]
            have hq_sq : q ≤ (q - 1) ^ 2 := by
              obtain ⟨t, ht⟩ : ∃ t, q = t + 3 := ⟨q - 3, by omega⟩
              have hsub : q - 1 = t + 2 := by omega
              rw [hsub, ht]; nlinarith
            have hpow : q ^ e = q ^ (e - 1) * q := by
              rw [← pow_succ, Nat.sub_add_cancel he]
            have hpow2 : q ^ (e - 1) ≤ (q ^ (e - 1)) ^ 2 := Nat.le_self_pow (by decide) _
            rw [hpow]
            exact Nat.mul_le_mul hpow2 hq_sq
          rw [hyr, Nat.totient_mul hcopr, mul_pow]
          exact Nat.mul_le_mul hqe_le hihr
      have hm_sq := hodd_sq m hm_pos hm_odd
      have h2k_le : 2 ^ k ≤ 2 * (Nat.totient (2 ^ k)) ^ 2 := by
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
        simp only [Nat.reduceSub, mul_one]
        have h1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
        have h2 : 2 ^ (k - 1) ≤ (2 ^ (k - 1)) ^ 2 := Nat.le_self_pow (by decide) _
        omega
      rw [hnm, hp2, Nat.totient_mul (hp2 ▸ hcop), mul_pow, ← mul_assoc]
      exact Nat.mul_le_mul h2k_le hm_sq
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hpk_le : p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 := by
        rw [hphi_pk, mul_pow]
        have hp_sq : p ≤ (p - 1) ^ 2 := by
          obtain ⟨t, ht⟩ : ∃ t, p = t + 3 := ⟨p - 3, by omega⟩
          have hsub : p - 1 = t + 2 := by omega
          rw [hsub, ht]; nlinarith
        have hpow : p ^ k = p ^ (k - 1) * p := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        have hpow2 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := Nat.le_self_pow (by decide) _
        rw [hpow]
        exact Nat.mul_le_mul hpow2 hp_sq
      have hihm := ih m hm_lt hm_pos
      rw [hnm, Nat.totient_mul hcop, mul_pow]
      calc p ^ k * m ≤ (Nat.totient (p ^ k)) ^ 2 * (2 * (Nat.totient m) ^ 2) := Nat.mul_le_mul hpk_le hihm
        _ = 2 * ((Nat.totient (p ^ k)) ^ 2 * (Nat.totient m) ^ 2) := by ring

noncomputable def psiPos (B : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (2 * (⌊B⌋₊ + 1) ^ 2)).filter fun b => (Nat.totient b : ℝ) ≤ B

lemma mem_psiPos_iff {B : ℝ} (_hB : 0 ≤ B) {b : ℕ} :
    b ∈ psiPos B ↔ 1 ≤ b ∧ (Nat.totient b : ℝ) ≤ B := by
  unfold psiPos
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro ⟨⟨hb1, _⟩, hphi⟩; exact ⟨hb1, hphi⟩
  · intro ⟨hb1, hphi⟩
    refine ⟨⟨hb1, ?_⟩, hphi⟩
    have hphi_nat : Nat.totient b ≤ ⌊B⌋₊ := Nat.le_floor hphi
    have hsq := totient_sq_ge_half b hb1
    nlinarith

lemma card_coprime_Icc (P : ℕ) (hP : 1 ≤ P) (X : ℕ) :
    (X / P) * Nat.totient P ≤ ((Finset.Icc 1 X).filter fun v => Nat.Coprime v P).card ∧
    ((Finset.Icc 1 X).filter fun v => Nat.Coprime v P).card ≤ (X / P + 1) * Nat.totient P := by
  have hblock : ∀ q : ℕ, ((Finset.Icc (q * P + 1) ((q + 1) * P)).filter fun v => Nat.Coprime v P).card =
      Nat.totient P := by
    intro q
    have hbij : ((Finset.Icc (q * P + 1) ((q + 1) * P)).filter fun v => Nat.Coprime v P).card =
        ((Finset.range P).filter fun r => Nat.Coprime r P).card := by
      refine Finset.card_bij (fun v _ => v % P) ?_ ?_ ?_
      · intro v hv
        have hcop := (Finset.mem_filter.mp hv).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt v hP), ?_⟩
        exact (nat_coprime_mod_left v P).mpr hcop
      · intro v1 hv1 v2 hv2 hmod
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hv1).1
        have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hv2).1
        have hd1 : v1 / P = q ∨ v1 = (q + 1) * P := by
          by_cases heq : v1 = (q + 1) * P
          · exact Or.inr heq
          · left
            have hlt : v1 < (q + 1) * P := by omega
            have hle : q * P ≤ v1 := by omega
            have h1' : q ≤ v1 / P := (Nat.le_div_iff_mul_le hP).mpr hle
            have h2' : v1 / P < q + 1 := (Nat.div_lt_iff_lt_mul hP).mpr hlt
            omega
        have hd2 : v2 / P = q ∨ v2 = (q + 1) * P := by
          by_cases heq : v2 = (q + 1) * P
          · exact Or.inr heq
          · left
            have hlt : v2 < (q + 1) * P := by omega
            have hle : q * P ≤ v2 := by omega
            have h1' : q ≤ v2 / P := (Nat.le_div_iff_mul_le hP).mpr hle
            have h2' : v2 / P < q + 1 := (Nat.div_lt_iff_lt_mul hP).mpr hlt
            omega
        rcases hd1 with hq1 | heq1 <;> rcases hd2 with hq2 | heq2
        · have e1 := Nat.div_add_mod v1 P
          have e2 := Nat.div_add_mod v2 P
          rw [hq1] at e1; rw [hq2] at e2; omega
        · rw [heq2, Nat.mul_mod_left] at hmod
          have hdiv1 := Nat.div_add_mod v1 P
          rw [hq1, hmod, add_zero, mul_comm] at hdiv1
          omega
        · rw [heq1, Nat.mul_mod_left] at hmod
          have hdiv2 := Nat.div_add_mod v2 P
          rw [hq2, ← hmod, add_zero, mul_comm] at hdiv2
          omega
        · rw [heq1, heq2]
      · intro r hr
        have hrlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hrcop := (Finset.mem_filter.mp hr).2
        by_cases hr0 : r = 0
        · subst hr0
          refine ⟨(q + 1) * P, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, le_rfl⟩, ?_⟩,
            Nat.mul_mod_left (q + 1) P⟩
          have hP1 : P = 1 := by simpa using hrcop
          rw [hP1]; simp
        · refine ⟨q * P + r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, ?_⟩, ?_⟩
          · rw [← nat_coprime_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
            exact hrcop
          · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
    rw [hbij, Nat.totient_eq_card_coprime]
    congr 1; ext r; simp [Nat.coprime_comm]
  have hsum_blocks : ∀ m : ℕ, ((Finset.Icc 1 (m * P)).filter fun v => Nat.Coprime v P).card =
      m * Nat.totient P := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hdisj : Disjoint (Finset.Icc 1 (k * P)) (Finset.Icc (k * P + 1) ((k + 1) * P)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have := (Finset.mem_Icc.mp h1).2
        have := (Finset.mem_Icc.mp h2).1
        omega
      have hunion : Finset.Icc 1 ((k + 1) * P) =
          Finset.Icc 1 (k * P) ∪ Finset.Icc (k * P + 1) ((k + 1) * P) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_union]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hv : v ≤ k * P
          · exact Or.inl ⟨h1, hv⟩
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, le_trans h2 (by nlinarith)⟩
          · exact ⟨by omega, h2⟩
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ih, hblock k, Nat.add_mul, one_mul]
  constructor
  · rw [← hsum_blocks (X / P)]
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    intro v hv
    have := Finset.mem_Icc.mp hv
    exact Finset.mem_Icc.mpr ⟨this.1, le_trans this.2 (Nat.div_mul_le_self X P)⟩
  · rw [← hsum_blocks (X / P + 1)]
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    intro v hv
    have := Finset.mem_Icc.mp hv
    have hle : X ≤ (X / P + 1) * P := by
      have := Nat.lt_div_mul_add (a := X) hP
      nlinarith
    exact Finset.mem_Icc.mpr ⟨this.1, le_trans this.2 hle⟩

def primorialBelow (Y : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesBelow Y, p

lemma primorialBelow_pos (Y : ℕ) : 1 ≤ primorialBelow Y :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primesBelow hp).one_le

lemma totient_primorialBelow_div (Y : ℕ) :
    (Nat.totient (primorialBelow Y) : ℝ) / (primorialBelow Y : ℝ) =
      ∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ))⁻¹) := by
  unfold primorialBelow
  have htot : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hpr
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_p : a.Prime := hpr a (Finset.mem_insert_self a s)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        rw [ha_p.coprime_iff_not_dvd]
        intro hdvd
        obtain ⟨p, hp, hap⟩ := nat_prime_dvd_finset_prod ha_p s id hdvd
        have hp' := hpr p (Finset.mem_insert_of_mem hp)
        have : a = p := (Nat.prime_dvd_prime_iff_eq ha_p hp').mp hap
        exact ha (this ▸ hp)
      rw [Nat.totient_mul hcop, Nat.totient_prime ha_p, ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))]
  rw [htot _ (fun p hp => Nat.prime_of_mem_primesBelow hp)]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primesBelow hp).one_le
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).ne_zero
  rw [Nat.cast_sub hp1, Nat.cast_one]
  field_simp [hp0]

lemma coprime_primorialBelow_iff {Y v : ℕ} (hv : 1 ≤ v) :
    Nat.Coprime v (primorialBelow Y) ↔ ∀ p ∈ v.primeFactors, Y ≤ p := by
  unfold primorialBelow
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    by_contra hlt
    push Not at hlt
    have hmem : p ∈ Nat.primesBelow Y := Nat.mem_primesBelow.mpr ⟨hlt, hprime⟩
    have hcop := h p hmem
    have : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl
    exact hprime.not_dvd_one this
  · intro h p hp
    have hprime := Nat.prime_of_mem_primesBelow hp
    have hlt := (Nat.mem_primesBelow.mp hp).1
    rw [Nat.coprime_comm, hprime.coprime_iff_not_dvd]
    intro hdvd
    have hmem : p ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hdvd, by omega⟩
    have := h p hmem
    omega

lemma smooth_rough_factorization (Y b : ℕ) (hb : 1 ≤ b) :
    ∃ (u v : ℕ), 1 ≤ u ∧ 1 ≤ v ∧ b = u * v ∧
      (∀ p ∈ u.primeFactors, p < Y) ∧ (∀ p ∈ v.primeFactors, Y ≤ p) ∧ Nat.Coprime u v := by
  let u := ∏ p ∈ b.primeFactors.filter (· < Y), p ^ (b.factorization p)
  let v := ∏ p ∈ b.primeFactors.filter (fun p => ¬ p < Y), p ^ (b.factorization p)
  have hu_pos : 1 ≤ u := Finset.one_le_prod fun _ hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hv_pos : 1 ≤ v := Finset.one_le_prod fun _ hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hmul : u * v = b := by
    dsimp only [u, v]
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact nat_prod_primeFactors_pow b (by omega)
  have hu_pf : ∀ p ∈ u.primeFactors, p < Y := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hqp⟩ := nat_prime_dvd_finset_prod hprime _ _ hdvd
    have hq_mem := Finset.mem_filter.mp hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hqp' : p ∣ q := hprime.dvd_of_dvd_pow hqp
    have : p = q := (Nat.prime_dvd_prime_iff_eq hprime hq_prime).mp hqp'
    exact this ▸ hq_mem.2
  have hv_pf : ∀ p ∈ v.primeFactors, Y ≤ p := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hqp⟩ := nat_prime_dvd_finset_prod hprime _ _ hdvd
    have hq_mem := Finset.mem_filter.mp hq
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hqp' : p ∣ q := hprime.dvd_of_dvd_pow hqp
    have : p = q := (Nat.prime_dvd_prime_iff_eq hprime hq_prime).mp hqp'
    have hnot := hq_mem.2
    omega
  have hcop : Nat.Coprime u v := by
    refine Nat.coprime_of_dvd (fun p hp hpu hpv => ?_)
    have h1 := hu_pf p (Nat.mem_primeFactors.mpr ⟨hp, hpu, by omega⟩)
    have h2 := hv_pf p (Nat.mem_primeFactors.mpr ⟨hp, hpv, by omega⟩)
    omega
  exact ⟨u, v, hu_pos, hv_pos, hmul.symm, hu_pf, hv_pf, hcop⟩

def smoothBox (Y E : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Nat.primesBelow Y → Fin E)).image
    (fun e => ∏ p : Nat.primesBelow Y, (p.val) ^ (e p).val)

lemma smoothBox_inj (Y E : ℕ) :
    Function.Injective (fun e : Nat.primesBelow Y → Fin E =>
      ∏ p : Nat.primesBelow Y, (p.val) ^ (e p).val) := by
  intro e1 e2 h
  funext ⟨p, hp⟩
  have hprime := Nat.prime_of_mem_primesBelow hp
  have hf := congrArg (fun n => n.factorization p) h
  have hval : ∀ e : Nat.primesBelow Y → Fin E,
      (∏ q : Nat.primesBelow Y, q.val ^ (e q).val).factorization p = (e ⟨p, hp⟩).val := by
    intro e
    rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (Nat.prime_of_mem_primesBelow q.2).ne_zero),
      finsupp_sum_apply_nat]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨p, hp⟩]
    · rw [hprime.factorization_self, mul_one]
    · intro q _ hne
      have hq := Nat.prime_of_mem_primesBelow q.2
      have hne' : q.val ≠ p := fun heq => hne (Subtype.ext heq)
      rw [hq.factorization, Finsupp.single_eq_of_ne hne'.symm, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hval e1, hval e2] at hf
  exact Fin.ext hf

lemma smoothBox_pos {Y E u : ℕ} (hu : u ∈ smoothBox Y E) : 1 ≤ u := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hu
  exact Finset.one_le_prod fun p _ => pow_pos (Nat.prime_of_mem_primesBelow p.2).pos _

lemma smoothBox_primeFactors {Y E u : ℕ} (hu : u ∈ smoothBox Y E) :
    ∀ p ∈ u.primeFactors, p < Y := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hu
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, _, hqp⟩ := nat_prime_dvd_finset_prod hprime _ _ hdvd
  have hq := Nat.prime_of_mem_primesBelow q.2
  have : p = q.val := (Nat.prime_dvd_prime_iff_eq hprime hq).mp (hprime.dvd_of_dvd_pow hqp)
  rw [this]
  exact (Nat.mem_primesBelow.mp q.2).1

lemma sum_inv_totient_smoothBox (Y E : ℕ) (hE : 1 ≤ E) :
    (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹) =
      ∏ p ∈ Nat.primesBelow Y, (1 + ∑ e ∈ Finset.range (E - 1),
        (((p : ℝ) ^ e * ((p : ℝ) - 1))⁻¹)) := by
  unfold smoothBox
  rw [Finset.sum_image (fun a _ b _ h => smoothBox_inj Y E h)]
  have hphi_prod : ∀ e : Nat.primesBelow Y → Fin E,
      ((Nat.totient (∏ p : Nat.primesBelow Y, p.val ^ (e p).val) : ℝ))⁻¹ =
        ∏ p : Nat.primesBelow Y, ((Nat.totient (p.val ^ (e p).val) : ℝ))⁻¹ := by
    intro e
    have hcop : ∀ p q : Nat.primesBelow Y, p ≠ q →
        Nat.Coprime (p.val ^ (e p).val) (q.val ^ (e q).val) := by
      intro p q hne
      refine (Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ ?_))
      exact (Nat.coprime_primes (Nat.prime_of_mem_primesBelow p.2)
        (Nat.prime_of_mem_primesBelow q.2)).mpr (fun h => hne (Subtype.ext h))
    have htot : Nat.totient (∏ p : Nat.primesBelow Y, p.val ^ (e p).val) =
        ∏ p : Nat.primesBelow Y, Nat.totient (p.val ^ (e p).val) := by
      have hgen : ∀ S : Finset (Nat.primesBelow Y),
          Nat.totient (∏ p ∈ S, p.val ^ (e p).val) = ∏ p ∈ S, Nat.totient (p.val ^ (e p).val) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hc : Nat.Coprime (a.val ^ (e a).val) (∏ p ∈ s, p.val ^ (e p).val) :=
            Nat.coprime_prod_right_iff.mpr (fun q hq => hcop a q (fun h => ha (h ▸ hq)))
          rw [Nat.totient_mul hc, ih]
      exact hgen Finset.univ
    rw [htot, Nat.cast_prod, Finset.prod_inv_distrib]
  simp_rw [hphi_prod]
  rw [← Fintype.prod_sum (fun (p : Nat.primesBelow Y) (x : Fin E) => ((Nat.totient (p.val ^ x.val) : ℝ))⁻¹)]
  rw [Finset.prod_coe_sort (Nat.primesBelow Y) (fun p => ∑ x : Fin E, ((Nat.totient (p ^ x.val) : ℝ))⁻¹)]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hprime := Nat.prime_of_mem_primesBelow hp
  have hsum_fin : (∑ x : Fin E, ((Nat.totient (p ^ x.val) : ℝ))⁻¹) =
      ∑ k ∈ Finset.range E, ((Nat.totient (p ^ k) : ℝ))⁻¹ :=
    Fin.sum_univ_eq_sum_range (fun k => ((Nat.totient (p ^ k) : ℝ))⁻¹) E
  rw [hsum_fin]
  obtain ⟨m, rfl⟩ : ∃ m, E = m + 1 := ⟨E - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.totient_one, Nat.cast_one, inv_one, add_comm, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Nat.totient_prime_pow hprime (Nat.succ_pos k), Nat.succ_sub_one]
  push_cast
  rw [Nat.cast_sub hprime.one_le, Nat.cast_one]

lemma geom_prime_sum_le (p m : ℕ) (hp : p.Prime) :
    (1 : ℝ) + ∑ e ∈ Finset.range m, (((p : ℝ) ^ e * ((p : ℝ) - 1))⁻¹) ≤
      1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hrew : (∑ e ∈ Finset.range m, (((p : ℝ) ^ e * ((p : ℝ) - 1))⁻¹)) =
      ((p : ℝ) - 1)⁻¹ * ∑ e ∈ Finset.range m, ((p : ℝ)⁻¹) ^ e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [mul_inv_rev, inv_pow]
  rw [hrew, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith)))]
  have hsub_neg : (p : ℝ)⁻¹ - 1 = -((p : ℝ) - 1) / (p : ℝ) := by
    field_simp [ne_of_gt hp0]; ring
  have hnum : ((p : ℝ)⁻¹) ^ m - 1 ≤ 0 := by
    have : ((p : ℝ)⁻¹) ^ m ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    linarith
  have hfrac : (((p : ℝ)⁻¹) ^ m - 1) / ((p : ℝ)⁻¹ - 1) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [hsub_neg]
    have hnonneg : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ m := by positivity
    have : (((p : ℝ)⁻¹) ^ m - 1) / (-((p : ℝ) - 1) / (p : ℝ)) =
        (1 - ((p : ℝ)⁻¹) ^ m) * ((p : ℝ) / ((p : ℝ) - 1)) := by
      field_simp [ne_of_gt hp0, ne_of_gt hpm1]; ring
    rw [this]
    have h1 : 1 - ((p : ℝ)⁻¹) ^ m ≤ 1 := by linarith
    calc (1 - ((p : ℝ)⁻¹) ^ m) * ((p : ℝ) / ((p : ℝ) - 1))
        ≤ 1 * ((p : ℝ) / ((p : ℝ) - 1)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (p : ℝ) / ((p : ℝ) - 1) := one_mul _
  have hmul := mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (le_of_lt hpm1))
  have hsq : ((p : ℝ) - 1)⁻¹ * ((p : ℝ) / ((p : ℝ) - 1)) = (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
    field_simp [ne_of_gt hpm1]
  linarith

lemma geom_prime_sum_tendsto (p : ℕ) (hp : p.Prime) :
    Filter.Tendsto (fun E : ℕ => (1 : ℝ) + ∑ e ∈ Finset.range (E - 1),
        (((p : ℝ) ^ e * ((p : ℝ) - 1))⁻¹))
      Filter.atTop (nhds (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlim_pow : Filter.Tendsto (fun E : ℕ => ((p : ℝ)⁻¹) ^ (E - 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).comp
      (Filter.tendsto_sub_atTop_nat 1)
  have htarget : Filter.Tendsto (fun E : ℕ => (1 : ℝ) + ((p : ℝ) - 1)⁻¹ *
      ((1 - ((p : ℝ)⁻¹) ^ (E - 1)) * ((p : ℝ) / ((p : ℝ) - 1))))
      Filter.atTop (nhds (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_pow).mul_const ((p : ℝ) / ((p : ℝ) - 1))
    have h2 : Filter.Tendsto (fun E : ℕ => (1 : ℝ) + ((p : ℝ) - 1)⁻¹ *
        ((1 - ((p : ℝ)⁻¹) ^ (E - 1)) * ((p : ℝ) / ((p : ℝ) - 1))))
        Filter.atTop (nhds ((1 : ℝ) + ((p : ℝ) - 1)⁻¹ * ((1 - 0) * ((p : ℝ) / ((p : ℝ) - 1))))) :=
      tendsto_const_nhds.add (h1.const_mul ((p : ℝ) - 1)⁻¹)
    have hlim_eq : (1 : ℝ) + ((p : ℝ) - 1)⁻¹ * ((1 - 0) * ((p : ℝ) / ((p : ℝ) - 1))) =
        1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
      field_simp [ne_of_gt hpm1]; ring
    rwa [hlim_eq] at h2
  refine htarget.congr (fun E => ?_)
  congr 1
  have hrew : (∑ e ∈ Finset.range (E - 1), (((p : ℝ) ^ e * ((p : ℝ) - 1))⁻¹)) =
      ((p : ℝ) - 1)⁻¹ * ∑ e ∈ Finset.range (E - 1), ((p : ℝ)⁻¹) ^ e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [mul_inv_rev, inv_pow]
  rw [hrew, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith)))]
  congr 1
  have hsub_neg : (p : ℝ)⁻¹ - 1 = -((p : ℝ) - 1) / (p : ℝ) := by
    field_simp [ne_of_gt hp0]; ring
  rw [hsub_neg]
  field_simp [ne_of_gt hp0, ne_of_gt hpm1]
  ring

lemma prime_smooth_factor_mul (p : ℕ) (hp : p.Prime) :
    (1 - ((p : ℝ))⁻¹) * (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) =
      1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hp0, hpm1]
  ring

lemma prod_prime_ratio_le_two_sqrt (Y : ℕ) :
    (∏ p ∈ Nat.primesBelow Y, ((p : ℝ) / ((p : ℝ) - 1))) ≤ 2 * Real.sqrt ((Y : ℝ) + 1) := by
  have hodd : ∀ m : ℕ, (∏ k ∈ Finset.Icc 1 m, ((2 * (k : ℝ) + 1) / (2 * (k : ℝ)))) ^ 2 ≤
      2 * (m : ℝ) + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega), mul_pow]
      push_cast
      have hn : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
      have hstep : ((2 * ((n : ℝ) + 1) + 1) / (2 * ((n : ℝ) + 1))) ^ 2 ≤
          (2 * ((n : ℝ) + 1) + 1) / (2 * (n : ℝ) + 1) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (∏ k ∈ Finset.Icc 1 n, (2 * (k : ℝ) + 1) / (2 * (k : ℝ))) ^ 2 *
              ((2 * ((n : ℝ) + 1) + 1) / (2 * ((n : ℝ) + 1))) ^ 2
          ≤ (2 * (n : ℝ) + 1) * ((2 * ((n : ℝ) + 1) + 1) / (2 * (n : ℝ) + 1)) :=
            mul_le_mul ih hstep (by positivity) (by positivity)
        _ = 2 * ((n : ℝ) + 1) + 1 := by
            field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity]
  have hsub : (Nat.primesBelow Y).erase 2 ⊆
      (Finset.Icc 1 (Y / 2)).image (fun k => 2 * k + 1) := by
    intro p hp
    have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpmem := Nat.mem_primesBelow.mp (Finset.mem_erase.mp hp).2
    have hodd_p : Odd p := hpmem.2.odd_of_ne_two hne2
    obtain ⟨k, hk⟩ := hodd_p
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hk.symm⟩
    · have := hpmem.2.two_le; omega
    · have := hpmem.1; omega
  have hprod_odd : (∏ p ∈ (Nat.primesBelow Y).erase 2, ((p : ℝ) / ((p : ℝ) - 1))) ≤
      ∏ k ∈ Finset.Icc 1 (Y / 2), ((2 * (k : ℝ) + 1) / (2 * (k : ℝ))) := by
    calc (∏ p ∈ (Nat.primesBelow Y).erase 2, ((p : ℝ) / ((p : ℝ) - 1)))
        ≤ ∏ p ∈ (Finset.Icc 1 (Y / 2)).image (fun k : ℕ => 2 * k + 1), ((p : ℝ) / ((p : ℝ) - 1)) := by
          refine finset_prod_le_of_subset_one_le hsub (fun p hp => ?_) (fun p hp => ?_)
          · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primesBelow (Finset.mem_erase.mp hp).2).two_le
            exact div_nonneg (by linarith) (by linarith)
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hp).1
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
            rw [hcast, one_le_div (by linarith)]
            linarith
      _ = ∏ k ∈ Finset.Icc 1 (Y / 2), ((2 * (k : ℝ) + 1) / (2 * (k : ℝ))) := by
          rw [Finset.prod_image (fun a _ b _ h => by omega)]
          refine Finset.prod_congr rfl (fun k _ => ?_)
          have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
          rw [hcast]; ring_nf
  have hsq : (∏ k ∈ Finset.Icc 1 (Y / 2), ((2 * (k : ℝ) + 1) / (2 * (k : ℝ)))) ≤
      Real.sqrt ((Y : ℝ) + 1) := by
    rw [Real.le_sqrt (Finset.prod_nonneg (fun k hk => by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      positivity)) (by positivity)]
    have h1 := hodd (Y / 2)
    have h2 : 2 * ((Y / 2 : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.mul_div_le Y 2
    linarith
  by_cases h2mem : 2 ∈ Nat.primesBelow Y
  · rw [← Finset.mul_prod_erase _ _ h2mem]
    have h2val : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
    rw [h2val]
    exact mul_le_mul_of_nonneg_left (le_trans hprod_odd hsq) (by norm_num)
  · have herase : (Nat.primesBelow Y).erase 2 = Nat.primesBelow Y := Finset.erase_eq_of_notMem h2mem
    rw [← herase]
    have hnn : (0 : ℝ) ≤ Real.sqrt ((Y : ℝ) + 1) := Real.sqrt_nonneg _
    linarith [le_trans hprod_odd hsq]

lemma rough_second_moment_bound (Y M : ℕ) (hY : 6 ≤ Y) :
    (∑ v ∈ (Finset.Icc 1 M).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p),
      (((v : ℝ) / (Nat.totient v : ℝ)) ^ 2 - 1)) ≤
      (M : ℝ) * (4 / ((Y : ℝ) - 2)) := by
  let Pset := (Nat.primesBelow (M + 1)).filter (fun p => Y ≤ p)
  have hterm : ∀ v ∈ (Finset.Icc 1 M).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p),
      ((v : ℝ) / (Nat.totient v : ℝ)) ^ 2 - 1 =
        ∑ d ∈ v.primeFactors.powerset.erase ∅,
          ∏ p ∈ d, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
    have hphi_eq : (v : ℝ) / (Nat.totient v : ℝ) =
        ∏ p ∈ v.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
      have h1 := Nat.totient_eq_mul_prod_factors v
      have hcast : (Nat.totient v : ℝ) = (v : ℝ) * ∏ p ∈ v.primeFactors, (1 - ((p : ℝ))⁻¹) := by
        have hq : (Nat.totient v : ℚ) = (v : ℚ) * ∏ p ∈ v.primeFactors, (1 - ((p : ℚ))⁻¹) := h1
        have hr := congrArg (Rat.cast : ℚ → ℝ) hq
        simpa using hr
      have hphi_ne : (Nat.totient v : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hv1).ne'
      have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
      rw [hcast, div_mul_eq_div_div, div_self hv_ne, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    rw [hphi_eq, ← Finset.prod_pow]
    have hprod_one : (∏ p ∈ v.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2)) =
        ∏ p ∈ v.primeFactors, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [hprod_one, Finset.prod_one_add]
    have hmem_empty : (∅ : Finset ℕ) ∈ v.primeFactors.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [← Finset.add_sum_erase _ _ hmem_empty]
    simp
  rw [Finset.sum_congr rfl hterm]
  have hsub_pf : ∀ v ∈ (Finset.Icc 1 M).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p),
      v.primeFactors.powerset.erase ∅ ⊆ Pset.powerset.erase ∅ := by
    intro v hv d hd
    have hv_le : v ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2
    have hv_rough := (Finset.mem_filter.mp hv).2
    refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1, Finset.mem_powerset.mpr ?_⟩
    intro p hp
    have hpf : p ∈ v.primeFactors := Finset.mem_powerset.mp (Finset.mem_erase.mp hd).2 hp
    have hprime := Nat.prime_of_mem_primeFactors hpf
    have hdvd := Nat.dvd_of_mem_primeFactors hpf
    have hp_le : p ≤ M := le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1 hdvd) hv_le
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega, hprime⟩, hv_rough p hpf⟩
  have hswap : (∑ v ∈ (Finset.Icc 1 M).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p),
      ∑ d ∈ v.primeFactors.powerset.erase ∅, ∏ p ∈ d, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2)) ≤
      ∑ d ∈ Pset.powerset.erase ∅,
        ((M / (∏ p ∈ d, p) : ℕ) : ℝ) * ∏ p ∈ d, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) := by
    have hle1 : (∑ v ∈ (Finset.Icc 1 M).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p),
        ∑ d ∈ v.primeFactors.powerset.erase ∅, ∏ p ∈ d, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2)) =
        ∑ v ∈ (Finset.Icc 1 M).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p),
          ∑ d ∈ Pset.powerset.erase ∅,
            if d ⊆ v.primeFactors then ∏ p ∈ d, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) else 0 := by
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
      constructor
      · intro ⟨hne, hdv⟩
        have hdp := Finset.mem_erase.mp (hsub_pf v hv (Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr hdv⟩))
        exact ⟨⟨hne, Finset.mem_powerset.mp hdp.2⟩, hdv⟩
      · intro ⟨⟨hne, _⟩, hdv⟩; exact ⟨hne, hdv⟩
    rw [hle1, Finset.sum_comm]
    refine Finset.sum_le_sum (fun d hd => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hnn : (0 : ℝ) ≤ ∏ p ∈ d, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) := by
      refine Finset.prod_nonneg (fun p hp => ?_)
      have hp_mem := Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp hd).2 hp)
      have hpY : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hY hp_mem.2
      have : (0 : ℝ) ≤ 2 * (p : ℝ) - 1 := by linarith
      positivity
    refine mul_le_mul_of_nonneg_right ?_ hnn
    have hcard_le : (((Finset.Icc 1 M).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p)).filter
        (fun v => d ⊆ v.primeFactors)).card ≤ M / (∏ p ∈ d, p) := by
      let D := ∏ p ∈ d, p
      have hD_pos : 1 ≤ D := Finset.one_le_prod fun p hp =>
        (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp
          (Finset.mem_powerset.mp (Finset.mem_erase.mp hd).2 hp)).1).one_le
      have hdiv : ∀ v ∈ ((Finset.Icc 1 M).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p)).filter
          (fun v => d ⊆ v.primeFactors), D ∣ v := by
        intro v hv
        have hdv : d ⊆ v.primeFactors := (Finset.mem_filter.mp hv).2
        have hgen : ∀ S : Finset ℕ, S ⊆ v.primeFactors → (∏ p ∈ S, p) ∣ v := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hs
            rw [Finset.prod_insert ha]
            have ha_v : a ∈ v.primeFactors := hs (Finset.mem_insert_self a s)
            have ha_p := Nat.prime_of_mem_primeFactors ha_v
            have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
              rw [ha_p.coprime_iff_not_dvd]
              intro hdvd
              obtain ⟨q, hq, haq⟩ := nat_prime_dvd_finset_prod ha_p s id hdvd
              have hq_p := Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_of_mem hq))
              exact ha (((Nat.prime_dvd_prime_iff_eq ha_p hq_p).mp haq) ▸ hq)
            exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors ha_v)
              (ih (fun q hq => hs (Finset.mem_insert_of_mem hq)))
        exact hgen d hdv
      have hinj : (((Finset.Icc 1 M).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p)).filter
          (fun v => d ⊆ v.primeFactors)).card ≤ (Finset.Icc 1 (M / D)).card := by
        refine Finset.card_le_card_of_injOn (fun v => v / D) ?_ ?_
        · intro v hv
          have hv_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
          have hDv := hdiv v hv
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hv_icc.1 hDv) hD_pos,
            Nat.div_le_div_right hv_icc.2⟩
        · intro v1 hv1 v2 hv2 heq
          dsimp only at heq
          have h1 := Nat.mul_div_cancel' (hdiv v1 hv1)
          have h2 := Nat.mul_div_cancel' (hdiv v2 hv2)
          rw [← h1, ← h2, heq]
      simpa using hinj
    exact_mod_cast hcard_le
  have hle2 : (∑ d ∈ Pset.powerset.erase ∅,
      ((M / (∏ p ∈ d, p) : ℕ) : ℝ) * ∏ p ∈ d, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2)) ≤
      (M : ℝ) * ((∏ p ∈ Pset, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2))) - 1) := by
    have hprod_exp : (∏ p ∈ Pset, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2))) - 1 =
        ∑ d ∈ Pset.powerset.erase ∅, ∏ p ∈ d, ((2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)) := by
      rw [Finset.prod_one_add]
      have hmem0 : (∅ : Finset ℕ) ∈ Pset.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
      rw [← Finset.add_sum_erase _ _ hmem0]; simp
    rw [hprod_exp, Finset.mul_sum]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hD_pos : (0 : ℝ) < (∏ p ∈ d, (p : ℝ)) := by
      refine Finset.prod_pos (fun p hp => ?_)
      have hp_mem := Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp hd).2 hp)
      exact_mod_cast (Nat.prime_of_mem_primesBelow hp_mem.1).pos
    have hdiv_le : ((M / (∏ p ∈ d, p) : ℕ) : ℝ) ≤ (M : ℝ) / (∏ p ∈ d, (p : ℝ)) := by
      rw [le_div_iff₀ hD_pos, ← Nat.cast_prod]
      exact_mod_cast Nat.div_mul_le_self M (∏ p ∈ d, p)
    have hnn : (0 : ℝ) ≤ ∏ p ∈ d, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) := by
      refine Finset.prod_nonneg (fun p hp => ?_)
      have hp_mem := Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp hd).2 hp)
      have hpY : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hY hp_mem.2
      have : (0 : ℝ) ≤ 2 * (p : ℝ) - 1 := by linarith
      positivity
    calc ((M / (∏ p ∈ d, p) : ℕ) : ℝ) * ∏ p ∈ d, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2)
        ≤ ((M : ℝ) / (∏ p ∈ d, (p : ℝ))) * ∏ p ∈ d, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hdiv_le hnn
      _ = (M : ℝ) * ∏ p ∈ d, ((2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
          congr 1; refine Finset.prod_congr rfl (fun p _ => ?_)
          rw [div_div, mul_comm (((p : ℝ) - 1) ^ 2)]
  have hprod_le : (∏ p ∈ Pset, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2))) - 1 ≤
      4 / ((Y : ℝ) - 2) := by
    have hsum_le : (∑ p ∈ Pset, (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)) ≤ 2 / ((Y : ℝ) - 2) := by
      have hsub_icc : Pset ⊆ Finset.Icc Y (max Y M) := by
        intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := (Nat.mem_primesBelow.mp h1.1).1
        exact Finset.mem_Icc.mpr ⟨h1.2, le_trans (by omega) (le_max_right Y M)⟩
      calc (∑ p ∈ Pset, (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2))
          ≤ ∑ p ∈ Pset, (2 / ((p : ℝ) - 2) - 2 / ((p : ℝ) - 1)) := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            have hpY : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hY (Finset.mem_filter.mp hp).2
            have heq : 2 / ((p : ℝ) - 2) - 2 / ((p : ℝ) - 1) = 2 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
              field_simp [show (p : ℝ) - 2 ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
            have hpos1 : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (by linarith))
            have hpos2 : (0 : ℝ) < ((p : ℝ) - 2) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
            rw [heq, div_le_div_iff₀ hpos1 hpos2]
            nlinarith
        _ ≤ ∑ n ∈ Finset.Icc Y (max Y M), (2 / ((n : ℝ) - 2) - 2 / ((n : ℝ) - 1)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub_icc (fun n hn _ => ?_)
            have hnY : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hY (Finset.mem_Icc.mp hn).1
            rw [sub_nonneg]
            exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
        _ = 2 / ((Y : ℝ) - 2) - 2 / ((max Y M : ℝ) - 1) := by
            have htele : ∀ k : ℕ, (∑ n ∈ Finset.Icc Y (Y + k), (2 / ((n : ℝ) - 2) - 2 / ((n : ℝ) - 1))) =
                2 / ((Y : ℝ) - 2) - 2 / ((Y + k : ℕ) - 1 : ℝ) := by
              intro k
              induction k with
              | zero => simp
              | succ r ih =>
                rw [show Y + (r + 1) = (Y + r) + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih]
                push_cast; ring
            have hmax : max Y M = Y + (max Y M - Y) := by omega
            have h1 := htele (max Y M - Y)
            rw [← hmax] at h1
            simpa [Nat.cast_max] using h1
        _ ≤ 2 / ((Y : ℝ) - 2) := by
            have hmaxY : (6 : ℝ) ≤ (max Y M : ℝ) := by exact_mod_cast le_trans hY (le_max_left Y M)
            have : (0 : ℝ) ≤ 2 / ((max Y M : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
            linarith
    have hexp_prod : (∏ p ∈ Pset, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2))) ≤
        Real.exp (2 / ((Y : ℝ) - 2)) := by
      calc (∏ p ∈ Pset, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)))
          ≤ ∏ p ∈ Pset, Real.exp ((2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)) := by
            refine finset_prod_le_prod_nonneg (fun p hp => ?_) (fun p _ => ?_)
            · have hpY : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hY (Finset.mem_filter.mp hp).2
              have : (0 : ℝ) ≤ (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) :=
                div_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
              linarith
            · linarith [Real.add_one_le_exp ((2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2))]
        _ = Real.exp (∑ p ∈ Pset, (2 * (p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2)) :=
            (Real.exp_sum Pset _).symm
        _ ≤ Real.exp (2 / ((Y : ℝ) - 2)) := Real.exp_le_exp.mpr hsum_le
    have hx_le : (2 : ℝ) / ((Y : ℝ) - 2) ≤ 1 / 2 := by
      have hY' : (6 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hx_nn : (0 : ℝ) ≤ 2 / ((Y : ℝ) - 2) := by
      have hY' : (6 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      exact div_nonneg (by norm_num) (by linarith)
    have hexp_lin : Real.exp (2 / ((Y : ℝ) - 2)) - 1 ≤ 4 / ((Y : ℝ) - 2) := by
      set x := (2 : ℝ) / ((Y : ℝ) - 2)
      have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have hpos1 : (0 : ℝ) < 1 - x := by linarith
      rw [Real.exp_neg] at h1
      have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
        rw [← inv_inv (Real.exp x)]
        exact inv_anti₀ hpos1 h1
      have h3 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
        rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hpos1]
        nlinarith
      have h4 : 2 * x = 4 / ((Y : ℝ) - 2) := by dsimp only [x]; ring
      linarith
    linarith
  exact le_trans hswap (le_trans hle2 (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg M)))

lemma card_rough_tail_bound (Y : ℕ) (hY : 6 ≤ Y) (X η : ℝ) (hX : 0 < X) (hη : 0 < η) (_hη1 : η ≤ 1) :
    (((Finset.Icc 1 (2 * (⌊X⌋₊ + 1) ^ 2)).filter (fun v =>
        (∀ p ∈ v.primeFactors, Y ≤ p) ∧ (Nat.totient v : ℝ) ≤ X ∧ (1 + η) * X < (v : ℝ))).card : ℝ) ≤
      X * (4 / ((Y : ℝ) - 2)) * (1 / η + 3) := by
  let S : Finset ℕ := (Finset.Icc 1 (2 * (⌊X⌋₊ + 1) ^ 2)).filter (fun v =>
    (∀ p ∈ v.primeFactors, Y ≤ p) ∧ (Nat.totient v : ℝ) ≤ X ∧ (1 + η) * X < (v : ℝ))
  let K : ℕ := 2 * (⌊X⌋₊ + 1) ^ 2 + 1
  let S0 : Finset ℕ := S.filter (fun v => (v : ℝ) < 2 * X)
  let Sk : ℕ → Finset ℕ := fun k => S.filter (fun v => (2 : ℝ) ^ k * X ≤ (v : ℝ) ∧ (v : ℝ) < (2 : ℝ) ^ (k + 1) * X)
  have hcover : S ⊆ S0 ∪ (Finset.Icc 1 K).biUnion Sk := by
    intro v hv
    by_cases hv2 : (v : ℝ) < 2 * X
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hv2⟩)
    · push Not at hv2
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      let k := Nat.log 2 ⌊(v : ℝ) / X⌋₊
      have hdiv_ge2 : 2 ≤ ⌊(v : ℝ) / X⌋₊ := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hX]; norm_num; linarith
      have hk1 : 1 ≤ k := by
        dsimp only [k]
        rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
        simpa using hdiv_ge2
      have hkK : k ≤ K := by
        have hlt : k < ⌊(v : ℝ) / X⌋₊ := Nat.log_lt_self 2 (by omega)
        have hX1 : 1 ≤ X := by
          have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
          have hphi1 : (1 : ℝ) ≤ (Nat.totient v : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv1
          exact le_trans hphi1 (Finset.mem_filter.mp hv).2.2.1
        have hle_v : ⌊(v : ℝ) / X⌋₊ ≤ v := Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg v) hX1)
        have hv_le : v ≤ 2 * (⌊X⌋₊ + 1) ^ 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2
        omega
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkK⟩, Finset.mem_filter.mpr ⟨hv, ?_, ?_⟩⟩
      · have hpow_le : 2 ^ k ≤ ⌊(v : ℝ) / X⌋₊ := Nat.pow_log_le_self 2 (by omega)
        have hpow_le_r : (2 : ℝ) ^ k ≤ (v : ℝ) / X := by
          calc (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
            _ ≤ (⌊(v : ℝ) / X⌋₊ : ℝ) := by exact_mod_cast hpow_le
            _ ≤ (v : ℝ) / X := Nat.floor_le (by positivity)
        exact (le_div_iff₀ hX).mp hpow_le_r
      · have hlt_pow : ⌊(v : ℝ) / X⌋₊ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have hlt_r : (v : ℝ) / X < (2 : ℝ) ^ (k + 1) := by
          calc (v : ℝ) / X < (⌊(v : ℝ) / X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            _ ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_pow
            _ = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
        exact (div_lt_iff₀ hX).mp hlt_r
  have hS0 : (S0.card : ℝ) ≤ X * (4 / ((Y : ℝ) - 2)) * (1 / η) := by
    let M0 := ⌊2 * X⌋₊
    have hsub0 : S0 ⊆ (Finset.Icc 1 M0).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p) := by
      intro v hv
      have h1 := Finset.mem_filter.mp hv
      have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_Icc.mp h2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3.1, Nat.le_floor (le_of_lt h1.2)⟩, h2.2.1⟩
    have hlb : (2 * η) * (S0.card : ℝ) ≤
        ∑ v ∈ (Finset.Icc 1 M0).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p),
          (((v : ℝ) / (Nat.totient v : ℝ)) ^ 2 - 1) := by
      calc (2 * η) * (S0.card : ℝ) = ∑ _v ∈ S0, (2 * η) := by simp [mul_comm]
        _ ≤ ∑ v ∈ S0, (((v : ℝ) / (Nat.totient v : ℝ)) ^ 2 - 1) := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hv).1
            have hv1 : 1 ≤ v := (Finset.mem_Icc.mp h2.1).1
            have hphi_pos : (0 : ℝ) < (Nat.totient v : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv1
            have hratio : 1 + η ≤ (v : ℝ) / (Nat.totient v : ℝ) := by
              rw [le_div_iff₀ hphi_pos]
              have h1 : (1 + η) * (Nat.totient v : ℝ) ≤ (1 + η) * X :=
                mul_le_mul_of_nonneg_left h2.2.2.1 (by linarith)
              linarith [h2.2.2.2]
            nlinarith
        _ ≤ ∑ v ∈ (Finset.Icc 1 M0).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p),
              (((v : ℝ) / (Nat.totient v : ℝ)) ^ 2 - 1) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub0 (fun v hv _ => ?_)
            have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
            have hphi_pos : (0 : ℝ) < (Nat.totient v : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv1
            have hphi_le : (Nat.totient v : ℝ) ≤ (v : ℝ) := by exact_mod_cast Nat.totient_le v
            have h1 : (1 : ℝ) ≤ (v : ℝ) / (Nat.totient v : ℝ) := (one_le_div hphi_pos).mpr hphi_le
            nlinarith
    have hub := rough_second_moment_bound Y M0 hY
    have hM0 : (M0 : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
    have hY' : (6 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have hcomb : (2 * η) * (S0.card : ℝ) ≤ (2 * X) * (4 / ((Y : ℝ) - 2)) :=
      le_trans hlb (le_trans hub (mul_le_mul_of_nonneg_right hM0 (div_nonneg (by norm_num) (by linarith))))
    have hdiv : (S0.card : ℝ) ≤ ((2 * X) * (4 / ((Y : ℝ) - 2))) / (2 * η) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have heq : ((2 * X) * (4 / ((Y : ℝ) - 2))) / (2 * η) = X * (4 / ((Y : ℝ) - 2)) * (1 / η) := by
      field_simp [ne_of_gt hη, show (Y : ℝ) - 2 ≠ 0 by linarith]
    linarith
  have hSk : ∀ k ∈ Finset.Icc 1 K, ((Sk k).card : ℝ) ≤
      X * (4 / ((Y : ℝ) - 2)) * ((8 / 3 : ℝ) * ((1 / 2 : ℝ) ^ k)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    let Mk := ⌊(2 : ℝ) ^ (k + 1) * X⌋₊
    have hsubk : Sk k ⊆ (Finset.Icc 1 Mk).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p) := by
      intro v hv
      have h1 := Finset.mem_filter.mp hv
      have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_Icc.mp h2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3.1, Nat.le_floor (le_of_lt h1.2.2)⟩, h2.2.1⟩
    have h4k_ge : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
      have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk1
      simpa using this
    have hlb : ((3 / 4 : ℝ) * (4 : ℝ) ^ k) * ((Sk k).card : ℝ) ≤
        ∑ v ∈ (Finset.Icc 1 Mk).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p),
          (((v : ℝ) / (Nat.totient v : ℝ)) ^ 2 - 1) := by
      calc ((3 / 4 : ℝ) * (4 : ℝ) ^ k) * ((Sk k).card : ℝ) = ∑ _v ∈ Sk k, ((3 / 4 : ℝ) * (4 : ℝ) ^ k) := by
            simp [mul_comm]
        _ ≤ ∑ v ∈ Sk k, (((v : ℝ) / (Nat.totient v : ℝ)) ^ 2 - 1) := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            have h1 := Finset.mem_filter.mp hv
            have h2 := Finset.mem_filter.mp h1.1
            have hv1 : 1 ≤ v := (Finset.mem_Icc.mp h2.1).1
            have hphi_pos : (0 : ℝ) < (Nat.totient v : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv1
            have hratio : (2 : ℝ) ^ k ≤ (v : ℝ) / (Nat.totient v : ℝ) := by
              rw [le_div_iff₀ hphi_pos]
              exact le_trans (mul_le_mul_of_nonneg_left h2.2.2.1 (by positivity)) h1.2.1
            have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ ((v : ℝ) / (Nat.totient v : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hratio 2
            have h4eq : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h4eq] at hsq
            linarith
        _ ≤ ∑ v ∈ (Finset.Icc 1 Mk).filter (fun v => ∀ p ∈ v.primeFactors, Y ≤ p),
              (((v : ℝ) / (Nat.totient v : ℝ)) ^ 2 - 1) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsubk (fun v hv _ => ?_)
            have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
            have hphi_pos : (0 : ℝ) < (Nat.totient v : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv1
            have hphi_le : (Nat.totient v : ℝ) ≤ (v : ℝ) := by exact_mod_cast Nat.totient_le v
            have h1 : (1 : ℝ) ≤ (v : ℝ) / (Nat.totient v : ℝ) := (one_le_div hphi_pos).mpr hphi_le
            nlinarith
    have hub := rough_second_moment_bound Y Mk hY
    have hMk : (Mk : ℝ) ≤ (2 : ℝ) ^ (k + 1) * X := Nat.floor_le (by positivity)
    have hY' : (6 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have hcomb : ((3 / 4 : ℝ) * (4 : ℝ) ^ k) * ((Sk k).card : ℝ) ≤
        ((2 : ℝ) ^ (k + 1) * X) * (4 / ((Y : ℝ) - 2)) :=
      le_trans hlb (le_trans hub (mul_le_mul_of_nonneg_right hMk (div_nonneg (by norm_num) (by linarith))))
    have hpos_coef : (0 : ℝ) < (3 / 4 : ℝ) * (4 : ℝ) ^ k := by positivity
    have hdiv : ((Sk k).card : ℝ) ≤ (((2 : ℝ) ^ (k + 1) * X) * (4 / ((Y : ℝ) - 2))) / ((3 / 4 : ℝ) * (4 : ℝ) ^ k) :=
      (le_div_iff₀ hpos_coef).mpr (by linarith)
    have heq : (((2 : ℝ) ^ (k + 1) * X) * (4 / ((Y : ℝ) - 2))) / ((3 / 4 : ℝ) * (4 : ℝ) ^ k) =
        X * (4 / ((Y : ℝ) - 2)) * ((8 / 3 : ℝ) * ((1 / 2 : ℝ) ^ k)) := by
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      rw [pow_succ, h4, one_div, inv_pow]
      field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity, show (Y : ℝ) - 2 ≠ 0 by linarith]
      ring
    linarith
  have hsum_half : (∑ k ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) ^ k)) ≤ 1 := by
    have hshift : (∑ k ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) ^ k)) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range K, ((1 / 2 : ℝ) ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
      · intro a ha b hb h; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
      · intro j hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
      · intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [← pow_succ', Nat.sub_add_cancel hk1]
    rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
    have heq : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ K - 1) / ((1 / 2 : ℝ) - 1)) = 1 - (1 / 2 : ℝ) ^ K := by ring
    linarith
  have hcard_nat : S.card ≤ S0.card + ∑ k ∈ Finset.Icc 1 K, (Sk k).card := by
    calc S.card ≤ (S0 ∪ (Finset.Icc 1 K).biUnion Sk).card := Finset.card_le_card hcover
      _ ≤ S0.card + ((Finset.Icc 1 K).biUnion Sk).card := Finset.card_union_le _ _
      _ ≤ S0.card + ∑ k ∈ Finset.Icc 1 K, (Sk k).card := Nat.add_le_add_left Finset.card_biUnion_le _
  have hcard_r : (S.card : ℝ) ≤ (S0.card : ℝ) + ∑ k ∈ Finset.Icc 1 K, ((Sk k).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hsum_Sk : (∑ k ∈ Finset.Icc 1 K, ((Sk k).card : ℝ)) ≤
      X * (4 / ((Y : ℝ) - 2)) * (8 / 3) := by
    calc (∑ k ∈ Finset.Icc 1 K, ((Sk k).card : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 K, (X * (4 / ((Y : ℝ) - 2)) * ((8 / 3 : ℝ) * ((1 / 2 : ℝ) ^ k))) :=
          Finset.sum_le_sum hSk
      _ = X * (4 / ((Y : ℝ) - 2)) * (8 / 3 : ℝ) * ∑ k ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) ^ k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ X * (4 / ((Y : ℝ) - 2)) * (8 / 3 : ℝ) * 1 := by
          have hY' : (6 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
          have hnn' : (0 : ℝ) ≤ X * (4 / ((Y : ℝ) - 2)) * (8 / 3 : ℝ) :=
            mul_nonneg (mul_nonneg (le_of_lt hX) (div_nonneg (by norm_num) (by linarith))) (by norm_num)
          exact mul_le_mul_of_nonneg_left hsum_half hnn'
      _ = X * (4 / ((Y : ℝ) - 2)) * (8 / 3) := mul_one _
  have hY' : (6 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hpos_fac : (0 : ℝ) ≤ X * (4 / ((Y : ℝ) - 2)) :=
    mul_nonneg (le_of_lt hX) (div_nonneg (by norm_num) (by linarith))
  nlinarith


lemma psiPos_lower_eventually (δ : ℝ) (hδ : 0 < δ) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B → (cPhi - δ) * B ≤ ((psiPos B).card : ℝ) := by
  obtain ⟨Y, hY_lim⟩ := (Metric.tendsto_atTop.mp tendsto_eulerProd_cPhi) (δ / 3) (by positivity)
  have hY_ge : cPhi - δ / 3 < ∏ p ∈ Nat.primesBelow Y, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    have h1 := hY_lim Y le_rfl
    rw [Real.dist_eq] at h1
    linarith [abs_lt.mp h1]
  have hprod_tend : Filter.Tendsto (fun E : ℕ =>
      (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ))⁻¹)) *
        (∏ p ∈ Nat.primesBelow Y, (1 + ∑ e ∈ Finset.range (E - 1), (((p : ℝ) ^ e * ((p : ℝ) - 1))⁻¹))))
      Filter.atTop (nhds (∏ p ∈ Nat.primesBelow Y, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))))) := by
    have hfin : Filter.Tendsto (fun E : ℕ =>
        ∏ p ∈ Nat.primesBelow Y, (1 + ∑ e ∈ Finset.range (E - 1), (((p : ℝ) ^ e * ((p : ℝ) - 1))⁻¹)))
        Filter.atTop (nhds (∏ p ∈ Nat.primesBelow Y, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2))) :=
      tendsto_finset_prod_real (Nat.primesBelow Y) _ _
        (fun p hp => geom_prime_sum_tendsto p (Nat.prime_of_mem_primesBelow hp))
    have hmul := hfin.const_mul (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ))⁻¹))
    have hlim_eq : (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ))⁻¹)) *
        (∏ p ∈ Nat.primesBelow Y, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2)) =
        ∏ p ∈ Nat.primesBelow Y, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun p hp => prime_smooth_factor_mul p (Nat.prime_of_mem_primesBelow hp))
    rwa [hlim_eq] at hmul
  obtain ⟨E₀, hE₀⟩ := (Metric.tendsto_atTop.mp hprod_tend) (δ / 3) (by positivity)
  let E := max E₀ 1
  have hE1 : 1 ≤ E := le_max_right _ _
  have hprod_ge : cPhi - 2 * δ / 3 ≤
      (Nat.totient (primorialBelow Y) : ℝ) / (primorialBelow Y : ℝ) *
        (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹) := by
    rw [totient_primorialBelow_div Y, sum_inv_totient_smoothBox Y E hE1]
    have h1 := hE₀ E (le_max_left _ _)
    rw [Real.dist_eq] at h1
    linarith [abs_lt.mp h1]
  let P := primorialBelow Y
  have hP1 : 1 ≤ P := primorialBelow_pos Y
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  let B₀ : ℝ := max 1 (((smoothBox Y E).card : ℝ) * (2 * (P : ℝ)) * (3 / δ) + 1)
  refine ⟨B₀, le_max_left _ _, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB
  let pairs := (smoothBox Y E).sigma (fun u =>
    (Finset.Icc 1 ⌊B / (Nat.totient u : ℝ)⌋₊).filter (fun v => Nat.Coprime v P))
  have hinj : ∀ a ∈ pairs, ∀ b ∈ pairs, a.1 * a.2 = b.1 * b.2 → a = b := by
    intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 hmul
    have hu1 : u1 ∈ smoothBox Y E := (Finset.mem_sigma.mp h1).1
    have hv1 := Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2
    have hu2 : u2 ∈ smoothBox Y E := (Finset.mem_sigma.mp h2).1
    have hv2 := Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2
    have h1_pos : 1 ≤ u1 := smoothBox_pos hu1
    have h2_pos : 1 ≤ u2 := smoothBox_pos hu2
    have hv1_pos : 1 ≤ v1 := (Finset.mem_Icc.mp hv1.1).1
    have hv2_pos : 1 ≤ v2 := (Finset.mem_Icc.mp hv2.1).1
    have hrough1 := (coprime_primorialBelow_iff hv1_pos).mp hv1.2
    have hrough2 := (coprime_primorialBelow_iff hv2_pos).mp hv2.2
    have hcop12 : Nat.Coprime u1 v2 := Nat.coprime_of_dvd (fun p hp hpu hpv => by
      have := smoothBox_primeFactors hu1 p (Nat.mem_primeFactors.mpr ⟨hp, hpu, by omega⟩)
      have := hrough2 p (Nat.mem_primeFactors.mpr ⟨hp, hpv, by omega⟩); omega)
    have hcop21 : Nat.Coprime u2 v1 := Nat.coprime_of_dvd (fun p hp hpu hpv => by
      have := smoothBox_primeFactors hu2 p (Nat.mem_primeFactors.mpr ⟨hp, hpu, by omega⟩)
      have := hrough1 p (Nat.mem_primeFactors.mpr ⟨hp, hpv, by omega⟩); omega)
    have hu_eq : u1 = u2 := Nat.dvd_antisymm
      (hcop12.dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right u1 v1))
      (hcop21.dvd_of_dvd_mul_right (hmul.symm ▸ dvd_mul_right u2 v2))
    subst hu_eq
    have hv_eq : v1 = v2 := Nat.eq_of_mul_eq_mul_left h1_pos hmul
    subst hv_eq; rfl
  have hmaps : ∀ a ∈ pairs, a.1 * a.2 ∈ psiPos B := by
    intro ⟨u, v⟩ ha
    have hu : u ∈ smoothBox Y E := (Finset.mem_sigma.mp ha).1
    have hv := Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2
    have hu1 : 1 ≤ u := smoothBox_pos hu
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv.1).1
    have hrough := (coprime_primorialBelow_iff hv1).mp hv.2
    have hcop : Nat.Coprime u v := Nat.coprime_of_dvd (fun p hp hpu hpv => by
      have := smoothBox_primeFactors hu p (Nat.mem_primeFactors.mpr ⟨hp, hpu, by omega⟩)
      have := hrough p (Nat.mem_primeFactors.mpr ⟨hp, hpv, by omega⟩); omega)
    rw [mem_psiPos_iff (by linarith)]
    refine ⟨Nat.mul_pos hu1 hv1, ?_⟩
    rw [Nat.totient_mul hcop, Nat.cast_mul]
    have hphi_u_pos : (0 : ℝ) < (Nat.totient u : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hu1
    have hv_le : (v : ℝ) ≤ B / (Nat.totient u : ℝ) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hv.1).2) (Nat.floor_le (by positivity))
    calc (Nat.totient u : ℝ) * (Nat.totient v : ℝ)
        ≤ (Nat.totient u : ℝ) * (v : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le v) (le_of_lt hphi_u_pos)
      _ ≤ (Nat.totient u : ℝ) * (B / (Nat.totient u : ℝ)) :=
          mul_le_mul_of_nonneg_left hv_le (le_of_lt hphi_u_pos)
      _ = B := mul_div_cancel₀ B (ne_of_gt hphi_u_pos)
  have hcard_ge : (pairs.card : ℝ) ≤ ((psiPos B).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn (fun a : Σ _ : ℕ, ℕ => a.1 * a.2) hmaps hinj
  have hpairs_lb : (Nat.totient P : ℝ) / (P : ℝ) * B *
      (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹) - ((smoothBox Y E).card : ℝ) * (2 * (P : ℝ)) ≤
      (pairs.card : ℝ) := by
    dsimp only [pairs]
    rw [Finset.card_sigma, Nat.cast_sum]
    calc (Nat.totient P : ℝ) / (P : ℝ) * B * (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹) -
            ((smoothBox Y E).card : ℝ) * (2 * (P : ℝ))
        = ∑ u ∈ smoothBox Y E, ((Nat.totient P : ℝ) / (P : ℝ) * (B / (Nat.totient u : ℝ)) - 2 * (P : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl (fun u _ => by ring)
      _ ≤ ∑ u ∈ smoothBox Y E,
            (((Finset.Icc 1 ⌊B / (Nat.totient u : ℝ)⌋₊).filter (fun v => Nat.Coprime v P)).card : ℝ) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            have hlb1 := (card_coprime_Icc P hP1 ⌊B / (Nat.totient u : ℝ)⌋₊).1
            have hlb1_r : ((⌊B / (Nat.totient u : ℝ)⌋₊ / P : ℕ) : ℝ) * (Nat.totient P : ℝ) ≤
                (((Finset.Icc 1 ⌊B / (Nat.totient u : ℝ)⌋₊).filter (fun v => Nat.Coprime v P)).card : ℝ) := by
              exact_mod_cast hlb1
            have hdiv_ge : (⌊B / (Nat.totient u : ℝ)⌋₊ : ℝ) / (P : ℝ) - 1 ≤
                ((⌊B / (Nat.totient u : ℝ)⌋₊ / P : ℕ) : ℝ) := by
              have hlt := Nat.lt_div_mul_add (a := ⌊B / (Nat.totient u : ℝ)⌋₊) hP1
              have hlt_r : (⌊B / (Nat.totient u : ℝ)⌋₊ : ℝ) <
                  ((⌊B / (Nat.totient u : ℝ)⌋₊ / P : ℕ) : ℝ) * (P : ℝ) + (P : ℝ) := by exact_mod_cast hlt
              rw [sub_le_iff_le_add, div_le_iff₀ hP_pos]
              linarith
            have hfl_ge : B / (Nat.totient u : ℝ) - 1 ≤ (⌊B / (Nat.totient u : ℝ)⌋₊ : ℝ) := by
              linarith [Nat.lt_floor_add_one (B / (Nat.totient u : ℝ))]
            have hphiP_le : (Nat.totient P : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.totient_le P
            have hphiP_nn : (0 : ℝ) ≤ (Nat.totient P : ℝ) := Nat.cast_nonneg _
            have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
            have hstep1 : ((B / (Nat.totient u : ℝ) - 1) / (P : ℝ) - 1) * (Nat.totient P : ℝ) ≤
                ((⌊B / (Nat.totient u : ℝ)⌋₊ / P : ℕ) : ℝ) * (Nat.totient P : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ hphiP_nn
              have : (B / (Nat.totient u : ℝ) - 1) / (P : ℝ) ≤ (⌊B / (Nat.totient u : ℝ)⌋₊ : ℝ) / (P : ℝ) :=
                div_le_div_of_nonneg_right hfl_ge (le_of_lt hP_pos)
              linarith
            have hstep2 : (Nat.totient P : ℝ) / (P : ℝ) * (B / (Nat.totient u : ℝ)) - 2 * (P : ℝ) ≤
                ((B / (Nat.totient u : ℝ) - 1) / (P : ℝ) - 1) * (Nat.totient P : ℝ) := by
              have h1 : ((B / (Nat.totient u : ℝ) - 1) / (P : ℝ) - 1) * (Nat.totient P : ℝ) =
                  (Nat.totient P : ℝ) / (P : ℝ) * (B / (Nat.totient u : ℝ)) -
                    ((Nat.totient P : ℝ) / (P : ℝ) + (Nat.totient P : ℝ)) := by ring
              rw [h1]
              have hle1 : (Nat.totient P : ℝ) / (P : ℝ) ≤ 1 := (div_le_one hP_pos).mpr hphiP_le
              linarith
            exact le_trans hstep2 (le_trans hstep1 hlb1_r)
  have hB_big : ((smoothBox Y E).card : ℝ) * (2 * (P : ℝ)) ≤ (δ / 3) * B := by
    have h1 : ((smoothBox Y E).card : ℝ) * (2 * (P : ℝ)) * (3 / δ) ≤ B := by
      have := le_trans (le_max_right 1 (((smoothBox Y E).card : ℝ) * (2 * (P : ℝ)) * (3 / δ) + 1)) hB
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ δ / 3 by positivity)
    have heq : (δ / 3) * (((smoothBox Y E).card : ℝ) * (2 * (P : ℝ)) * (3 / δ)) =
        ((smoothBox Y E).card : ℝ) * (2 * (P : ℝ)) := by field_simp [ne_of_gt hδ]
    linarith
  have hmain : (cPhi - 2 * δ / 3) * B ≤
      (Nat.totient P : ℝ) / (P : ℝ) * B * (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹) := by
    have hmul := mul_le_mul_of_nonneg_right hprod_ge (by linarith : (0 : ℝ) ≤ B)
    linarith
  linarith

lemma psiPos_upper_eventually (δ : ℝ) (hδ : 0 < δ) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B → ((psiPos B).card : ℝ) ≤ (cPhi + δ) * B := by
  let η : ℝ := min 1 (δ / (3 * cPhi))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ (mul_pos (by norm_num) cPhi_pos))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη_cPhi : η * cPhi ≤ δ / 3 := by
    have h1 : η ≤ δ / (3 * cPhi) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt cPhi_pos)
    have heq : δ / (3 * cPhi) * cPhi = δ / 3 := by field_simp [ne_of_gt cPhi_pos]
    linarith
  -- Choose Y >= 6 so that 16 * cPhi * sqrt(Y + 1) / (Y - 2) * (1 / η + 3) <= δ / 3
  -- Since for Y >= 16, sqrt(Y + 1) / (Y - 2) <= 2 / sqrt Y, take Y large enough:
  let M_Y : ℝ := 32 * cPhi * (1 / η + 3) * (3 / δ)
  let Y : ℕ := max 16 (⌈M_Y ^ 2⌉₊ + 1)
  have hY6 : 6 ≤ Y := le_trans (by decide) (le_max_left 16 _)
  have hY16 : 16 ≤ Y := le_max_left 16 _
  have hY_tail : (2 * cPhi * Real.sqrt ((Y : ℝ) + 1)) * (4 / ((Y : ℝ) - 2)) * (1 / η + 3) ≤ δ / 3 := by
    have hY_r : (16 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY16
    have hMY_pos : 0 < M_Y := by
      dsimp only [M_Y]; have := cPhi_pos; positivity
    have hY_gt : M_Y ^ 2 < (Y : ℝ) := by
      calc M_Y ^ 2 ≤ (⌈M_Y ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        _ < ((⌈M_Y ^ 2⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ (Y : ℝ) := by exact_mod_cast le_max_right 16 _
    have hsqrt_gt : M_Y < Real.sqrt (Y : ℝ) := by
      rw [Real.lt_sqrt (le_of_lt hMY_pos)]; exact hY_gt
    have hfrac_le : Real.sqrt ((Y : ℝ) + 1) / ((Y : ℝ) - 2) ≤ 4 / Real.sqrt (Y : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
      have h1 : Real.sqrt ((Y : ℝ) + 1) * Real.sqrt (Y : ℝ) ≤ (Y : ℝ) + 1 := by
        rw [← Real.sqrt_mul (by linarith)]
        exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      linarith
    have h4_div : 4 / Real.sqrt (Y : ℝ) ≤ 4 / M_Y :=
      div_le_div_of_nonneg_left (by norm_num) hMY_pos (le_of_lt hsqrt_gt)
    have hrew : (2 * cPhi * Real.sqrt ((Y : ℝ) + 1)) * (4 / ((Y : ℝ) - 2)) * (1 / η + 3) =
        (8 * cPhi * (1 / η + 3)) * (Real.sqrt ((Y : ℝ) + 1) / ((Y : ℝ) - 2)) := by ring
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_left (le_trans hfrac_le h4_div)
      (show (0 : ℝ) ≤ 8 * cPhi * (1 / η + 3) by have := cPhi_pos; positivity)
    have h2 : (8 * cPhi * (1 / η + 3)) * (4 / M_Y) = δ / 3 := by
      dsimp only [M_Y]
      have := cPhi_pos
      field_simp [ne_of_gt cPhi_pos, ne_of_gt hη_pos, ne_of_gt hδ,
        show (1 / η + 3 : ℝ) ≠ 0 by positivity]
      ring
    linarith
  let P := primorialBelow Y
  have hP1 : 1 ≤ P := primorialBelow_pos Y
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  -- Error term from (Nat.log 2 (⌊B⌋₊ + 1) + 2)^π(Y) * P = o(B):
  let K := (Nat.primesBelow Y).card
  have hlog_tend : Filter.Tendsto (fun B : ℝ =>
      ((Real.log (B + 2) / Real.log 2 + 3) ^ K * (P : ℝ)) / B) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ K / x) Filter.atTop (nhds 0) := by
      have := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
      -- Use (log x)^K / x -> 0 from isLittleO_log_rpow_rpow_atTop
      have hpow : (fun x : ℝ => (Real.log x) ^ K) =o[Filter.atTop] (fun x : ℝ => x ^ (1 : ℝ)) := by
        simpa [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (K : ℝ) (show (0 : ℝ) < 1 by norm_num)
      have ht := hpow.tendsto_div_nhds_zero
      refine ht.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      simp [Real.rpow_one]
    have h2 : Filter.Tendsto (fun B : ℝ => ((Real.log (B + 2)) ^ K / (B + 2))) Filter.atTop (nhds 0) :=
      h1.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 2 Filter.tendsto_id)
    have hC : ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
        ((Real.log (B + 2) / Real.log 2 + 3) ^ K * (P : ℝ)) / B ≤
          C * ((Real.log (B + 2)) ^ K / (B + 2)) := by
      refine ⟨(1 / Real.log 2 + 3) ^ K * (P : ℝ) * 2, by positivity, fun B hB => ?_⟩
      have hlog1 : 1 ≤ Real.log (B + 2) := by
        have h4 : Real.exp 1 ≤ B + 2 := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (B + 2) := Real.log_le_log (Real.exp_pos 1) h4
      have hbase : Real.log (B + 2) / Real.log 2 + 3 ≤ (1 / Real.log 2 + 3) * Real.log (B + 2) := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have : Real.log (B + 2) / Real.log 2 = (1 / Real.log 2) * Real.log (B + 2) := by ring
        rw [this]; nlinarith
      have hpow_le : (Real.log (B + 2) / Real.log 2 + 3) ^ K ≤
          ((1 / Real.log 2 + 3) * Real.log (B + 2)) ^ K :=
        pow_le_pow_left₀ (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity) hbase K
      rw [mul_pow] at hpow_le
      have hB_inv : (1 : ℝ) / B ≤ 2 / (B + 2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      calc ((Real.log (B + 2) / Real.log 2 + 3) ^ K * (P : ℝ)) / B
          = ((Real.log (B + 2) / Real.log 2 + 3) ^ K * (P : ℝ)) * (1 / B) := by ring
        _ ≤ (((1 / Real.log 2 + 3) ^ K * (Real.log (B + 2)) ^ K) * (P : ℝ)) * (2 / (B + 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpow_le (by positivity)) hB_inv (by positivity) (by positivity)
        _ = ((1 / Real.log 2 + 3) ^ K * (P : ℝ) * 2) * ((Real.log (B + 2)) ^ K / (B + 2)) := by ring
    obtain ⟨C, hC_pos, hC_le⟩ := hC
    refine squeeze_zero' ?_ ?_ (by simpa using h2.const_mul C)
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with B hB
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + 2)
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with B hB
      exact hC_le B hB
  obtain ⟨B₁, hB₁⟩ := (Metric.tendsto_atTop.mp hlog_tend) (δ / 3) (by positivity)
  refine ⟨max 2 B₁, le_trans (by norm_num) (le_max_left 2 B₁), fun B hB => ?_⟩
  have hB2 : 2 ≤ B := le_trans (le_max_left 2 B₁) hB
  have hB_pos : 0 < B := by linarith
  let E := Nat.log 2 (⌊B⌋₊ + 1) + 2
  have hE1 : 1 ≤ E := by omega
  have hsmooth_box : ∀ u : ℕ, 1 ≤ u → (∀ p ∈ u.primeFactors, p < Y) → (Nat.totient u : ℝ) ≤ B →
      u ∈ smoothBox Y E := by
    intro u hu1 hupf huphi
    unfold smoothBox
    refine Finset.mem_image.mpr ⟨fun p => ⟨u.factorization p.val, ?_⟩, Finset.mem_univ _, ?_⟩
    · have hprime := Nat.prime_of_mem_primesBelow p.2
      by_cases h0 : u.factorization p.val = 0
      · rw [h0]; omega
      · have hpos : 1 ≤ u.factorization p.val := by omega
        have hpk_dvd : p.val ^ (u.factorization p.val) ∣ u := Nat.ordProj_dvd u p.val
        have hphi_dvd : Nat.totient (p.val ^ (u.factorization p.val)) ∣ Nat.totient u :=
          Nat.totient_dvd_of_dvd hpk_dvd
        have hphi_le : Nat.totient (p.val ^ (u.factorization p.val)) ≤ Nat.totient u :=
          Nat.le_of_dvd (Nat.totient_pos.mpr hu1) hphi_dvd
        rw [Nat.totient_prime_pow hprime hpos] at hphi_le
        have h2pow : 2 ^ (u.factorization p.val - 1) ≤ Nat.totient u := by
          calc 2 ^ (u.factorization p.val - 1)
              ≤ p.val ^ (u.factorization p.val - 1) := Nat.pow_le_pow_left hprime.two_le _
            _ ≤ p.val ^ (u.factorization p.val - 1) * (p.val - 1) :=
                Nat.le_mul_of_pos_right _ (by have := hprime.two_le; omega)
            _ ≤ Nat.totient u := hphi_le
        have hphi_nat : Nat.totient u ≤ ⌊B⌋₊ := Nat.le_floor huphi
        have hlt : 2 ^ (u.factorization p.val - 1) < 2 ^ (Nat.log 2 (⌊B⌋₊ + 1) + 1) :=
          lt_of_le_of_lt (le_trans h2pow (by omega)) (Nat.lt_pow_succ_log_self (by decide) _)
        have hlt_exp : u.factorization p.val - 1 < Nat.log 2 (⌊B⌋₊ + 1) + 1 :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
        omega
    · have hself := nat_prod_primeFactors_pow u (by omega)
      dsimp only
      rw [Finset.prod_coe_sort (Nat.primesBelow Y) (fun p : ℕ => p ^ u.factorization p)]
      have hsub : u.primeFactors ⊆ Nat.primesBelow Y := by
        intro p hp
        exact Nat.mem_primesBelow.mpr ⟨hupf p hp, Nat.prime_of_mem_primeFactors hp⟩
      calc ∏ p ∈ Nat.primesBelow Y, p ^ u.factorization p
          = ∏ p ∈ u.primeFactors, p ^ u.factorization p := by
              refine (Finset.prod_subset hsub (fun p _ hpnot => ?_)).symm
              have : u.factorization p = 0 := by
                rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hpnot
                exact hpnot
              simp [this]
        _ = u := hself
  -- Map each b in psiPos B to (u, v) where u in smoothBox Y E, v Y-rough with phi(v) <= B / phi(u)
  let Good := (smoothBox Y E).sigma (fun u =>
    (Finset.Icc 1 ⌊(1 + η) * (B / (Nat.totient u : ℝ))⌋₊).filter (fun v => Nat.Coprime v P))
  let Tail := (smoothBox Y E).sigma (fun u =>
    (Finset.Icc 1 (2 * (⌊B / (Nat.totient u : ℝ)⌋₊ + 1) ^ 2)).filter (fun v =>
      (∀ p ∈ v.primeFactors, Y ≤ p) ∧ (Nat.totient v : ℝ) ≤ B / (Nat.totient u : ℝ) ∧
        (1 + η) * (B / (Nat.totient u : ℝ)) < (v : ℝ)))
  have hcover_psi : (psiPos B).card ≤ Good.card + Tail.card := by
    have hsub : psiPos B ⊆ (Good ∪ Tail).image (fun a => a.1 * a.2) := by
      intro b hb
      have ⟨hb1, hbphi⟩ := (mem_psiPos_iff (by linarith)).mp hb
      obtain ⟨u, v, hu1, hv1, hbuv, hupf, hvpf, hcop⟩ := smooth_rough_factorization Y b hb1
      have hphi_mul : Nat.totient b = Nat.totient u * Nat.totient v := by rw [hbuv, Nat.totient_mul hcop]
      have hphi_u_pos : 1 ≤ Nat.totient u := Nat.totient_pos.mpr hu1
      have hphi_v_pos : 1 ≤ Nat.totient v := Nat.totient_pos.mpr hv1
      have hphi_u_le : (Nat.totient u : ℝ) ≤ B := by
        have : Nat.totient u ≤ Nat.totient b := by rw [hphi_mul]; exact Nat.le_mul_of_pos_right _ hphi_v_pos
        exact le_trans (by exact_mod_cast this) hbphi
      have hu_box : u ∈ smoothBox Y E := hsmooth_box u hu1 hupf hphi_u_le
      have hphi_v_le : (Nat.totient v : ℝ) ≤ B / (Nat.totient u : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hphi_u_pos)]
        rw [mul_comm, ← Nat.cast_mul, ← hphi_mul]
        exact hbphi
      refine Finset.mem_image.mpr ⟨⟨u, v⟩, ?_, hbuv.symm⟩
      by_cases hv_sm : (v : ℝ) ≤ (1 + η) * (B / (Nat.totient u : ℝ))
      · refine Finset.mem_union_left _ (Finset.mem_sigma.mpr ⟨hu_box, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hv1, Nat.le_floor hv_sm⟩, (coprime_primorialBelow_iff hv1).mpr hvpf⟩⟩)
      · push Not at hv_sm
        have hv_sq : v ≤ 2 * (⌊B / (Nat.totient u : ℝ)⌋₊ + 1) ^ 2 := by
          have h1 := totient_sq_ge_half v hv1
          have h2 : Nat.totient v ≤ ⌊B / (Nat.totient u : ℝ)⌋₊ := Nat.le_floor hphi_v_le
          nlinarith
        refine Finset.mem_union_right _ (Finset.mem_sigma.mpr ⟨hu_box, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hv1, hv_sq⟩, hvpf, hphi_v_le, hv_sm⟩⟩)
    calc (psiPos B).card ≤ ((Good ∪ Tail).image (fun a => a.1 * a.2)).card := Finset.card_le_card hsub
      _ ≤ (Good ∪ Tail).card := Finset.card_image_le
      _ ≤ Good.card + Tail.card := Finset.card_union_le _ _
  -- Bound sum_{u in smoothBox Y E} 1 / phi(u)
  have hsum_u_le : (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹) ≤
      ∏ p ∈ Nat.primesBelow Y, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [sum_inv_totient_smoothBox Y E hE1]
    refine finset_prod_le_prod_nonneg (fun p hp => ?_) (fun p hp => geom_prime_sum_le p (E - 1) (Nat.prime_of_mem_primesBelow hp))
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    have : (0 : ℝ) ≤ ∑ e ∈ Finset.range (E - 1), (((p : ℝ) ^ e * ((p : ℝ) - 1))⁻¹) :=
      Finset.sum_nonneg (fun e _ => inv_nonneg.mpr (mul_nonneg (pow_nonneg (by linarith) _) (by linarith)))
    linarith
  have hprod_tot_u : (Nat.totient P : ℝ) / (P : ℝ) * (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹) ≤ cPhi := by
    calc (Nat.totient P : ℝ) / (P : ℝ) * (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹)
        ≤ (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ))⁻¹)) *
            (∏ p ∈ Nat.primesBelow Y, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2)) := by
          rw [totient_primorialBelow_div Y]
          refine mul_le_mul_of_nonneg_left hsum_u_le (Finset.prod_nonneg (fun p hp => ?_))
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
          have : ((p : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          linarith
      _ = ∏ p ∈ Nat.primesBelow Y, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl (fun p hp => prime_smooth_factor_mul p (Nat.prime_of_mem_primesBelow hp))
      _ ≤ cPhi := eulerProd_cPhi_le Y
  have hsum_u_sqrt : (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹) ≤
      2 * cPhi * Real.sqrt ((Y : ℝ) + 1) := by
    have hP_inv : (∏ p ∈ Nat.primesBelow Y, (1 - ((p : ℝ))⁻¹))⁻¹ =
        ∏ p ∈ Nat.primesBelow Y, ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    have hP_pos' : (0 : ℝ) < (Nat.totient P : ℝ) / (P : ℝ) := by
      have : 0 < Nat.totient P := Nat.totient_pos.mpr hP1
      positivity
    calc (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹)
        = ((Nat.totient P : ℝ) / (P : ℝ))⁻¹ * ((Nat.totient P : ℝ) / (P : ℝ) *
            (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hP_pos'), one_mul]
      _ ≤ ((Nat.totient P : ℝ) / (P : ℝ))⁻¹ * cPhi :=
          mul_le_mul_of_nonneg_left hprod_tot_u (inv_nonneg.mpr (le_of_lt hP_pos'))
      _ = (∏ p ∈ Nat.primesBelow Y, ((p : ℝ) / ((p : ℝ) - 1))) * cPhi := by
          rw [totient_primorialBelow_div Y, hP_inv]
      _ ≤ (2 * Real.sqrt ((Y : ℝ) + 1)) * cPhi :=
          mul_le_mul_of_nonneg_right (prod_prime_ratio_le_two_sqrt Y) (le_of_lt cPhi_pos)
      _ = 2 * cPhi * Real.sqrt ((Y : ℝ) + 1) := by ring
  -- Bound Good.card
  have hGood : (Good.card : ℝ) ≤ (1 + η) * cPhi * B + ((smoothBox Y E).card : ℝ) * (P : ℝ) := by
    dsimp only [Good]
    rw [Finset.card_sigma, Nat.cast_sum]
    calc (∑ u ∈ smoothBox Y E,
            (((Finset.Icc 1 ⌊(1 + η) * (B / (Nat.totient u : ℝ))⌋₊).filter (fun v => Nat.Coprime v P)).card : ℝ))
        ≤ ∑ u ∈ smoothBox Y E,
            ((Nat.totient P : ℝ) / (P : ℝ) * ((1 + η) * (B / (Nat.totient u : ℝ))) + (P : ℝ)) := by
          refine Finset.sum_le_sum (fun u _ => ?_)
          have hub := (card_coprime_Icc P hP1 ⌊(1 + η) * (B / (Nat.totient u : ℝ))⌋₊).2
          have hub_r : (((Finset.Icc 1 ⌊(1 + η) * (B / (Nat.totient u : ℝ))⌋₊).filter
              (fun v => Nat.Coprime v P)).card : ℝ) ≤
              ((⌊(1 + η) * (B / (Nat.totient u : ℝ))⌋₊ / P : ℕ) : ℝ) * (Nat.totient P : ℝ) +
                (Nat.totient P : ℝ) := by
            have : (((Finset.Icc 1 ⌊(1 + η) * (B / (Nat.totient u : ℝ))⌋₊).filter
                (fun v => Nat.Coprime v P)).card : ℝ) ≤
                (((⌊(1 + η) * (B / (Nat.totient u : ℝ))⌋₊ / P + 1) * Nat.totient P : ℕ) : ℝ) := by
              exact_mod_cast hub
            push_cast at this; linarith
          have hdiv : ((⌊(1 + η) * (B / (Nat.totient u : ℝ))⌋₊ / P : ℕ) : ℝ) ≤
              ((1 + η) * (B / (Nat.totient u : ℝ))) / (P : ℝ) := by
            rw [le_div_iff₀ hP_pos]
            calc ((⌊(1 + η) * (B / (Nat.totient u : ℝ))⌋₊ / P : ℕ) : ℝ) * (P : ℝ)
                ≤ (⌊(1 + η) * (B / (Nat.totient u : ℝ))⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self _ P
              _ ≤ (1 + η) * (B / (Nat.totient u : ℝ)) := Nat.floor_le (by positivity)
          have hphiP_le : (Nat.totient P : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.totient_le P
          have hmul := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg (Nat.totient P))
          have heq : ((1 + η) * (B / (Nat.totient u : ℝ))) / (P : ℝ) * (Nat.totient P : ℝ) =
              (Nat.totient P : ℝ) / (P : ℝ) * ((1 + η) * (B / (Nat.totient u : ℝ))) := by ring
          linarith
      _ = (1 + η) * ((Nat.totient P : ℝ) / (P : ℝ) * (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹)) * B +
            ((smoothBox Y E).card : ℝ) * (P : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl (fun u _ => by ring)
      _ ≤ (1 + η) * cPhi * B + ((smoothBox Y E).card : ℝ) * (P : ℝ) := by
          have : (1 + η) * ((Nat.totient P : ℝ) / (P : ℝ) * (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹)) * B ≤
              (1 + η) * cPhi * B := by
            have h1 := mul_le_mul_of_nonneg_left hprod_tot_u (show (0 : ℝ) ≤ 1 + η by linarith)
            exact mul_le_mul_of_nonneg_right h1 (le_of_lt hB_pos)
          linarith
  -- Bound Tail.card
  have hTail : (Tail.card : ℝ) ≤ (δ / 3) * B := by
    dsimp only [Tail]
    rw [Finset.card_sigma, Nat.cast_sum]
    calc (∑ u ∈ smoothBox Y E,
            (((Finset.Icc 1 (2 * (⌊B / (Nat.totient u : ℝ)⌋₊ + 1) ^ 2)).filter (fun v =>
              (∀ p ∈ v.primeFactors, Y ≤ p) ∧ (Nat.totient v : ℝ) ≤ B / (Nat.totient u : ℝ) ∧
                (1 + η) * (B / (Nat.totient u : ℝ)) < (v : ℝ))).card : ℝ))
        ≤ ∑ u ∈ smoothBox Y E, ((B / (Nat.totient u : ℝ)) * (4 / ((Y : ℝ) - 2)) * (1 / η + 3)) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hu_pos : (0 : ℝ) < (Nat.totient u : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (smoothBox_pos hu)
          exact card_rough_tail_bound Y hY6 (B / (Nat.totient u : ℝ)) η (div_pos hB_pos hu_pos) hη_pos hη1
      _ = (∑ u ∈ smoothBox Y E, ((Nat.totient u : ℝ))⁻¹) * (4 / ((Y : ℝ) - 2)) * (1 / η + 3) * B := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun u _ => by ring)
      _ ≤ ((2 * cPhi * Real.sqrt ((Y : ℝ) + 1)) * (4 / ((Y : ℝ) - 2)) * (1 / η + 3)) * B := by
          have hY' : (6 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY6
          have h4nn : (0 : ℝ) ≤ 4 / ((Y : ℝ) - 2) := div_nonneg (by norm_num) (by linarith)
          have h1 := mul_le_mul_of_nonneg_right hsum_u_sqrt h4nn
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / η + 3)
          exact mul_le_mul_of_nonneg_right h2 (le_of_lt hB_pos)
      _ ≤ (δ / 3) * B := mul_le_mul_of_nonneg_right hY_tail (le_of_lt hB_pos)
  -- Bound (smoothBox Y E).card * P <= (δ / 3) * B
  have hBox_err : ((smoothBox Y E).card : ℝ) * (P : ℝ) ≤ (δ / 3) * B := by
    have hcard_box : (smoothBox Y E).card = E ^ K := by
      unfold smoothBox
      rw [Finset.card_image_of_injective _ (smoothBox_inj Y E), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe]
    have hE_le : (E : ℝ) ≤ Real.log (B + 2) / Real.log 2 + 3 := by
      have hlog_nat : (Nat.log 2 (⌊B⌋₊ + 1) : ℝ) ≤ Real.log (B + 2) / Real.log 2 := by
        have hpow : (2 : ℝ) ^ (Nat.log 2 (⌊B⌋₊ + 1)) ≤ B + 2 := by
          calc (2 : ℝ) ^ (Nat.log 2 (⌊B⌋₊ + 1))
              = ((2 ^ Nat.log 2 (⌊B⌋₊ + 1) : ℕ) : ℝ) := by push_cast; rfl
            _ ≤ ((⌊B⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
            _ ≤ B + 1 := by push_cast; linarith [Nat.floor_le (le_of_lt hB_pos)]
            _ ≤ B + 2 := by linarith
        have hlog_le := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hlog_le
        exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog_le
      dsimp only [E]; push_cast; linarith
    have hpow_le : ((smoothBox Y E).card : ℝ) ≤ (Real.log (B + 2) / Real.log 2 + 3) ^ K := by
      rw [hcard_box, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg E) hE_le K
    have hlim := hB₁ B (le_trans (le_max_right 2 B₁) hB)
    rw [Real.dist_eq, sub_zero, abs_lt] at hlim
    have hdiv : ((Real.log (B + 2) / Real.log 2 + 3) ^ K * (P : ℝ)) ≤ (δ / 3) * B :=
      (div_le_iff₀ hB_pos).mp (le_of_lt hlim.2)
    exact le_trans (mul_le_mul_of_nonneg_right hpow_le (le_of_lt hP_pos)) hdiv
  have hcard_r : ((psiPos B).card : ℝ) ≤ (Good.card : ℝ) + (Tail.card : ℝ) := by exact_mod_cast hcover_psi
  have h1 : (1 + η) * cPhi * B = cPhi * B + (η * cPhi) * B := by ring
  have h2 : (η * cPhi) * B ≤ (δ / 3) * B := mul_le_mul_of_nonneg_right hη_cPhi (le_of_lt hB_pos)
  linarith

lemma psiPos_linear_bound : ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 ≤ B → ((psiPos B).card : ℝ) ≤ C * B := by
  obtain ⟨B₀, hB₀, hup⟩ := psiPos_upper_eventually 1 zero_lt_one
  refine ⟨max (cPhi + 1) ((psiPos B₀).card : ℝ), lt_of_lt_of_le (by linarith [cPhi_pos]) (le_max_left _ _), fun B hB => ?_⟩
  by_cases h1 : B < 1
  · have hempty : psiPos B = ∅ := by
      ext b; simp only [Finset.notMem_empty, iff_false]
      intro hb
      have ⟨hb1, hbphi⟩ := (mem_psiPos_iff hB).mp hb
      have : (1 : ℝ) ≤ (Nat.totient b : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hb1
      linarith
    rw [hempty]; simp only [Finset.card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ max (cPhi + 1) ((psiPos B₀).card : ℝ) := le_trans (by linarith [cPhi_pos]) (le_max_left _ _)
    positivity
  · push Not at h1
    by_cases hbig : B₀ ≤ B
    · exact le_trans (hup B hbig) (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
    · push Not at hbig
      have hsub : psiPos B ⊆ psiPos B₀ := by
        intro b hb
        rw [mem_psiPos_iff (by linarith)] at hb ⊢
        exact ⟨hb.1, le_trans hb.2 (le_of_lt hbig)⟩
      calc ((psiPos B).card : ℝ) ≤ ((psiPos B₀).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ max (cPhi + 1) ((psiPos B₀).card : ℝ) * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ max (cPhi + 1) ((psiPos B₀).card : ℝ) * B :=
            mul_le_mul_of_nonneg_left h1 (le_trans (by linarith [cPhi_pos]) (le_max_left _ _))

/- Finite zero set F_B and asymptotic bounds on |F_B|, A_1(B), A_2(B) -/

noncomputable def fSetFin (B : ℝ) : Finset ℚ :=
  (psiPos B).biUnion (fun b =>
    (((Finset.Icc 1 b).filter (fun a : ℕ => Nat.Coprime a b)) : Finset ℕ).image (fun a : ℕ => (a : ℚ) / (b : ℚ)))

lemma mem_fSetFin_of_div {B : ℝ} (hB : 0 ≤ B) {b k : ℕ} (hb : b ∈ psiPos B) (hk1 : 1 ≤ k) (hkb : k ≤ b) :
    (k : ℚ) / (b : ℚ) ∈ fSetFin B := by
  have ⟨hb1, hbphi⟩ := (mem_psiPos_iff hB).mp hb
  let g := Nat.gcd k b
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left b hk1
  let a := k / g
  let b' := b / g
  have hcop : Nat.Coprime a b' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hb'_dvd : b' ∣ b := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k b)
  have hb'_pos : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_right k b)) hg_pos
  have hb'_mem : b' ∈ psiPos B := by
    rw [mem_psiPos_iff hB]
    have hphi_le_nat : Nat.totient b' ≤ Nat.totient b :=
      Nat.le_of_dvd (Nat.totient_pos.mpr hb1) (Nat.totient_dvd_of_dvd hb'_dvd)
    exact ⟨hb'_pos, le_trans (by exact_mod_cast hphi_le_nat) hbphi⟩
  have ha1 : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd hk1 (Nat.gcd_dvd_left k b)) hg_pos
  have hab' : a ≤ b' := Nat.div_le_div_right hkb
  have heq : (k : ℚ) / (b : ℚ) = (a : ℚ) / (b' : ℚ) := by
    have hk_eq : k = a * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left k b)).symm
    have hb_eq : b = b' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right k b)).symm
    rw [hk_eq, hb_eq]
    push_cast
    have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    field_simp [hg0]
  rw [heq]
  unfold fSetFin
  exact Finset.mem_biUnion.mpr ⟨b', hb'_mem, Finset.mem_image.mpr
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, hab'⟩, hcop⟩, rfl⟩⟩

lemma fSetFin_card (B : ℝ) (hB : 0 ≤ B) :
    (fSetFin B).card = ∑ b ∈ psiPos B, Nat.totient b := by
  unfold fSetFin
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun b hb => ?_)
    have hb1 : 1 ≤ b := ((mem_psiPos_iff hB).mp hb).1
    rw [Finset.card_image_of_injOn]
    · by_cases hb_eq1 : b = 1
      · subst hb_eq1; decide
      · have hbij : ((Finset.Icc 1 b).filter (fun a => Nat.Coprime a b)).card =
            ((Finset.range b).filter (fun a => Nat.Coprime a b)).card := by
          refine Finset.card_bij (fun a _ => a) ?_ (fun _ _ _ _ h => h) ?_
          · intro a ha
            have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
            have hcop := (Finset.mem_filter.mp ha).2
            have hlt : a < b := lt_of_le_of_ne h1.2 (fun heq => by
              rw [heq, Nat.coprime_self] at hcop; exact hb_eq1 hcop)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hcop⟩
          · intro a ha
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
            have hcop := (Finset.mem_filter.mp ha).2
            have hpos : 1 ≤ a := by
              by_contra h0; push Not at h0
              have ha0 : a = 0 := by omega
              rw [ha0, Nat.coprime_zero_left] at hcop; exact hb_eq1 hcop
            exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, le_of_lt hlt⟩, hcop⟩, rfl⟩
        rw [hbij, Nat.totient_eq_card_coprime]
        congr 1; ext a; simp [Nat.coprime_comm]
    · intro a1 _ a2 _ heq
      have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      have := (div_left_inj₀ hb0).mp heq
      exact_mod_cast this
  · intro b1 hb1 b2 hb2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨a2, ha2, hqeq⟩ := Finset.mem_image.mp h2
    have hcop1 := (Finset.mem_filter.mp ha1).2
    have hcop2 := (Finset.mem_filter.mp ha2).2
    have hb1_pos : 1 ≤ b1 := ((mem_psiPos_iff hB).mp hb1).1
    have hb2_pos : 1 ≤ b2 := ((mem_psiPos_iff hB).mp hb2).1
    have hmul : (a1 : ℚ) * (b2 : ℚ) = (a2 : ℚ) * (b1 : ℚ) := by
      have hb1_ne : (b1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : b1 ≠ 0)
      have hb2_ne : (b2 : ℚ) ≠ 0 := by exact_mod_cast (by omega : b2 ≠ 0)
      rw [div_eq_div_iff hb2_ne hb1_ne] at hqeq
      linarith
    have hmul_nat : a1 * b2 = a2 * b1 := by exact_mod_cast hmul
    have h12 : b1 ∣ b2 := hcop1.symm.dvd_of_dvd_mul_left (hmul_nat ▸ dvd_mul_left b1 a2)
    have h21 : b2 ∣ b1 := hcop2.symm.dvd_of_dvd_mul_left (hmul_nat.symm ▸ dvd_mul_left b2 a1)
    exact hne (Nat.dvd_antisymm h12 h21)

lemma sum_totient_psiPos_upper (δ : ℝ) (hδ : 0 < δ) :
    ∃ B₀ : ℝ, 2 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B →
      (∑ b ∈ psiPos B, (Nat.totient b : ℝ)) ≤ (cPhi / 2 + δ) * B ^ 2 := by
  obtain ⟨B₁, hB₁, hup⟩ := psiPos_upper_eventually (δ / 4) (by positivity)
  obtain ⟨B₂, hB₂, hlo⟩ := psiPos_lower_eventually (δ / 4) (by positivity)
  let M : ℕ := max 2 (⌈(2 * cPhi + 1) / δ⌉₊ + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  refine ⟨max 2 ((max B₁ B₂) * (M : ℝ) + 1), le_max_left _ _, fun B hB => ?_⟩
  have hB2' : 2 ≤ B := le_trans (le_max_left _ _) hB
  have hB_pos : 0 < B := by linarith
  have hB_big1 : B₁ ≤ B / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    have h1 : B₁ * (M : ℝ) ≤ max B₁ B₂ * (M : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hM_pos)
    linarith [le_trans (le_max_right 2 ((max B₁ B₂) * (M : ℝ) + 1)) hB]
  have hB_big2 : B₂ ≤ B / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    have h1 : B₂ * (M : ℝ) ≤ max B₁ B₂ * (M : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hM_pos)
    linarith [le_trans (le_max_right 2 ((max B₁ B₂) * (M : ℝ) + 1)) hB]
  let N : ℕ → ℝ := fun k => ((psiPos ((k : ℝ) * B / (M : ℝ))).card : ℝ)
  have hN0 : N 0 = 0 := by
    dsimp only [N]
    have h0eq : ((0 : ℕ) : ℝ) * B / (M : ℝ) = 0 := by simp
    rw [h0eq]
    have hempty : psiPos 0 = ∅ := by
      ext b; simp only [Finset.notMem_empty, iff_false]
      intro hb
      have ⟨hb1, hbphi⟩ := (mem_psiPos_iff le_rfl).mp hb
      have h1 : (1 : ℝ) ≤ (Nat.totient b : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hb1
      linarith
    simp [hempty]
  have hNM : N M = ((psiPos B).card : ℝ) := by
    dsimp only [N]
    rw [mul_div_cancel_left₀ B (ne_of_gt hM_pos)]
  -- Partition psiPos B by shells (k-1)*B/M < phi(b) <= k*B/M for k in 1..M
  let shell : ℕ → Finset ℕ := fun k =>
    (psiPos B).filter (fun b => ((k - 1 : ℕ) : ℝ) * B / (M : ℝ) < (Nat.totient b : ℝ) ∧
      (Nat.totient b : ℝ) ≤ (k : ℝ) * B / (M : ℝ))
  have hshell_card : ∀ k ∈ Finset.Icc 1 M, ((shell k).card : ℝ) = N k - N (k - 1) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
    have hsub : psiPos (((k - 1 : ℕ) : ℝ) * B / (M : ℝ)) ⊆ psiPos ((k : ℝ) * B / (M : ℝ)) := by
      intro b hb
      rw [mem_psiPos_iff (by positivity)] at hb ⊢
      refine ⟨hb.1, le_trans hb.2 ?_⟩
      have hkm : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkm (le_of_lt hB_pos)) (le_of_lt hM_pos)
    have hdiff : shell k = psiPos ((k : ℝ) * B / (M : ℝ)) \ psiPos (((k - 1 : ℕ) : ℝ) * B / (M : ℝ)) := by
      ext b
      simp only [shell, Finset.mem_filter, Finset.mem_sdiff]
      rw [mem_psiPos_iff (by linarith), mem_psiPos_iff (by positivity), mem_psiPos_iff (by positivity)]
      constructor
      · intro ⟨⟨hb1, _⟩, hgt, hle⟩
        exact ⟨⟨hb1, hle⟩, fun h => by linarith [h.2]⟩
      · intro ⟨⟨hb1, hle⟩, hnot⟩
        have hleB : (k : ℝ) * B / (M : ℝ) ≤ B := by
          rw [div_le_iff₀ hM_pos]
          have : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
          nlinarith
        have hgt : ((k - 1 : ℕ) : ℝ) * B / (M : ℝ) < (Nat.totient b : ℝ) := by
          by_contra hle'
          push Not at hle'
          exact hnot ⟨hb1, hle'⟩
        exact ⟨⟨hb1, le_trans hle hleB⟩, hgt, hle⟩
    rw [hdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hcard_le : (psiPos (((k - 1 : ℕ) : ℝ) * B / (M : ℝ))).card ≤ (psiPos ((k : ℝ) * B / (M : ℝ))).card :=
      Finset.card_le_card hsub
    dsimp only [N]
    exact Nat.cast_sub hcard_le
  have hpart_sum : (∑ b ∈ psiPos B, (Nat.totient b : ℝ)) =
      ∑ k ∈ Finset.Icc 1 M, ∑ b ∈ shell k, (Nat.totient b : ℝ) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext b
      simp only [Finset.mem_biUnion, Finset.mem_Icc, shell, Finset.mem_filter]
      constructor
      · intro hb
        have ⟨hb1, hbphi⟩ := (mem_psiPos_iff (by linarith)).mp hb
        have hphi_pos : (0 : ℝ) < (Nat.totient b : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hb1
        let k := ⌈(Nat.totient b : ℝ) * (M : ℝ) / B⌉₊
        have hk1 : 1 ≤ k := by
          dsimp only [k]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        have hkM : k ≤ M := by
          dsimp only [k]
          refine Nat.ceil_le.mpr ?_
          rw [div_le_iff₀ hB_pos]
          nlinarith
        refine ⟨k, ⟨hk1, hkM⟩, hb, ?_, ?_⟩
        · have hlt : ((k - 1 : ℕ) : ℝ) < (Nat.totient b : ℝ) * (M : ℝ) / B := by
            have h1 : (k - 1 : ℕ) < k := by omega
            have h2 := Nat.lt_ceil.mp h1
            exact h2
          rw [div_lt_iff₀ hM_pos]
          have := (lt_div_iff₀ hB_pos).mp hlt
          linarith
        · have hle : (Nat.totient b : ℝ) * (M : ℝ) / B ≤ (k : ℝ) := Nat.le_ceil _
          rw [le_div_iff₀ hM_pos]
          have := (div_le_iff₀ hB_pos).mp hle
          linarith
      · rintro ⟨_, _, hb, _, _⟩; exact hb
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      by_cases hlt : k1 < k2
      · have hle : (k1 : ℝ) ≤ ((k2 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k1 ≤ k2 - 1)
        have : (k1 : ℝ) * B / (M : ℝ) ≤ ((k2 - 1 : ℕ) : ℝ) * B / (M : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (le_of_lt hB_pos)) (le_of_lt hM_pos)
        linarith [h1'.2, h2'.1]
      · have hgt : k2 < k1 := by omega
        have hle : (k2 : ℝ) ≤ ((k1 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k2 ≤ k1 - 1)
        have : (k2 : ℝ) * B / (M : ℝ) ≤ ((k1 - 1 : ℕ) : ℝ) * B / (M : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (le_of_lt hB_pos)) (le_of_lt hM_pos)
        linarith [h2'.2, h1'.1]
  have habp : (∑ k ∈ Finset.Icc 1 M, ((k : ℝ) * B / (M : ℝ)) * (N k - N (k - 1))) =
      B * N M - (B / (M : ℝ)) * ∑ k ∈ Finset.Icc 1 (M - 1), N k := by
    have htele : ∀ m : ℕ, 1 ≤ m →
        (∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (N k - N (k - 1))) =
          (m : ℝ) * N m - ∑ k ∈ Finset.Icc 1 (m - 1), N k := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0; simp [hN0]
        · have hr1 : 1 ≤ r := by omega
          rw [Finset.sum_Icc_succ_top (by omega), ih hr1]
          have hsub : r + 1 - 1 = r := by omega
          rw [hsub]
          have hsum_split : (∑ k ∈ Finset.Icc 1 r, N k) =
              (∑ k ∈ Finset.Icc 1 (r - 1), N k) + N r := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
            simp [show r - 1 + 1 = r by omega]
          rw [hsum_split]
          push_cast; ring
    have h1 : (∑ k ∈ Finset.Icc 1 M, ((k : ℝ) * B / (M : ℝ)) * (N k - N (k - 1))) =
        (B / (M : ℝ)) * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * (N k - N (k - 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [h1, htele M (by omega)]
    field_simp [ne_of_gt hM_pos]
  have hsum_le : (∑ b ∈ psiPos B, (Nat.totient b : ℝ)) ≤
      B * N M - (B / (M : ℝ)) * ∑ k ∈ Finset.Icc 1 (M - 1), N k := by
    rw [hpart_sum, ← habp]
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [← hshell_card k hk]
    calc (∑ b ∈ shell k, (Nat.totient b : ℝ))
        ≤ ∑ _b ∈ shell k, ((k : ℝ) * B / (M : ℝ)) :=
          Finset.sum_le_sum (fun b hb => (Finset.mem_filter.mp hb).2.2)
      _ = ((k : ℝ) * B / (M : ℝ)) * ((shell k).card : ℝ) := by simp [mul_comm]
  have hNM_le : N M ≤ (cPhi + δ / 4) * B := by
    rw [hNM]
    refine hup B ?_
    have h1 : B / (M : ℝ) ≤ B := div_le_self (le_of_lt hB_pos) (by exact_mod_cast (by omega : 1 ≤ M))
    linarith
  have hNk_ge : ∀ k ∈ Finset.Icc 1 (M - 1), (cPhi - δ / 4) * ((k : ℝ) * B / (M : ℝ)) ≤ N k := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    refine hlo ((k : ℝ) * B / (M : ℝ)) ?_
    have h1 : B / (M : ℝ) ≤ (k : ℝ) * B / (M : ℝ) := by
      rw [div_le_div_iff_of_pos_right hM_pos]; nlinarith
    linarith
  have hsum_k : (∑ k ∈ Finset.Icc 1 (M - 1), (k : ℝ)) = ((M : ℝ) - 1) * (M : ℝ) / 2 := by
    have hnat : 2 * (∑ k ∈ Finset.Icc 1 (M - 1), k) = (M - 1) * M := by
      have h1 : (∑ k ∈ Finset.Icc 1 (M - 1), k) = ∑ k ∈ Finset.range M, k := by
        rw [Finset.sum_range_eq_add_Ico _ (show 1 ≤ M by omega)]
        simp only [zero_add]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [h1]
      have h2 := Finset.sum_range_id_mul_two M
      linarith
    have hr : (2 : ℝ) * (∑ k ∈ Finset.Icc 1 (M - 1), (k : ℝ)) = ((M - 1 : ℕ) : ℝ) * (M : ℝ) := by
      have := congrArg (Nat.cast : ℕ → ℝ) hnat
      simpa [Nat.cast_mul, Nat.cast_sum] using this
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one] at hr
    linarith
  have hsum_N_ge : (cPhi - δ / 4) * (B / (M : ℝ)) * (((M : ℝ) - 1) * (M : ℝ) / 2) ≤
      ∑ k ∈ Finset.Icc 1 (M - 1), N k := by
    calc (cPhi - δ / 4) * (B / (M : ℝ)) * (((M : ℝ) - 1) * (M : ℝ) / 2)
        = ∑ k ∈ Finset.Icc 1 (M - 1), ((cPhi - δ / 4) * ((k : ℝ) * B / (M : ℝ))) := by
          rw [← hsum_k, Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ ∑ k ∈ Finset.Icc 1 (M - 1), N k := Finset.sum_le_sum hNk_ge
  have hM_err : cPhi / (2 * (M : ℝ)) ≤ δ / 2 := by
    have hM_gt : (2 * cPhi + 1) / δ < (M : ℝ) := by
      calc (2 * cPhi + 1) / δ ≤ (⌈(2 * cPhi + 1) / δ⌉₊ : ℝ) := Nat.le_ceil _
        _ < ((⌈(2 * cPhi + 1) / δ⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ (M : ℝ) := by exact_mod_cast le_max_right 2 _
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hδ).mp hM_gt
    have := cPhi_pos
    nlinarith
  have hfin : B * ((cPhi + δ / 4) * B) -
      (B / (M : ℝ)) * ((cPhi - δ / 4) * (B / (M : ℝ)) * (((M : ℝ) - 1) * (M : ℝ) / 2)) ≤
      (cPhi / 2 + δ) * B ^ 2 := by
    have hsimp : B * ((cPhi + δ / 4) * B) -
        (B / (M : ℝ)) * ((cPhi - δ / 4) * (B / (M : ℝ)) * (((M : ℝ) - 1) * (M : ℝ) / 2)) =
        (cPhi / 2 + 3 * δ / 8 + (cPhi - δ / 4) / (2 * (M : ℝ))) * B ^ 2 := by
      field_simp [ne_of_gt hM_pos]; ring
    rw [hsimp]
    have hcoef : cPhi / 2 + 3 * δ / 8 + (cPhi - δ / 4) / (2 * (M : ℝ)) ≤ cPhi / 2 + δ := by
      have : (cPhi - δ / 4) / (2 * (M : ℝ)) ≤ cPhi / (2 * (M : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg B)
  have h1 : B * N M ≤ B * ((cPhi + δ / 4) * B) := mul_le_mul_of_nonneg_left hNM_le (le_of_lt hB_pos)
  have h2 : (B / (M : ℝ)) * ((cPhi - δ / 4) * (B / (M : ℝ)) * (((M : ℝ) - 1) * (M : ℝ) / 2)) ≤
      (B / (M : ℝ)) * ∑ k ∈ Finset.Icc 1 (M - 1), N k :=
    mul_le_mul_of_nonneg_left hsum_N_ge (by positivity)
  linarith

lemma fSetFin_card_le_sq : ∃ B₀ : ℝ, 2 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B → ((fSetFin B).card : ℝ) ≤ B ^ 2 := by
  have hgap : 0 < 1 - cPhi / 2 := by linarith [cPhi_lt_two]
  obtain ⟨B₀, hB₀, hup⟩ := sum_totient_psiPos_upper (1 - cPhi / 2) hgap
  refine ⟨B₀, hB₀, fun B hB => ?_⟩
  rw [fSetFin_card B (by linarith), Nat.cast_sum]
  have := hup B hB
  linarith

lemma totient_ge_rpow (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, 1 ≤ b → C * (b : ℝ) ^ (1 - η) ≤ (Nat.totient b : ℝ) := by
  let P0 : ℕ := ⌈(2 : ℝ) ^ (1 / η)⌉₊ + 1
  refine ⟨(2 : ℝ)⁻¹ ^ P0, by positivity, fun b hb => ?_⟩
  have hphi_eq : (Nat.totient b : ℝ) = (b : ℝ) * ∏ p ∈ b.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hq : (Nat.totient b : ℚ) = (b : ℚ) * ∏ p ∈ b.primeFactors, (1 - ((p : ℚ))⁻¹) :=
      Nat.totient_eq_mul_prod_factors b
    have hr := congrArg (Rat.cast : ℚ → ℝ) hq
    simpa using hr
  have hb_prod : (b : ℝ) = ∏ p ∈ b.primeFactors, (p : ℝ) ^ (b.factorization p) := by
    have h1 := nat_prod_primeFactors_pow b (by omega)
    have hr := congrArg (Nat.cast : ℕ → ℝ) h1.symm
    simpa [Nat.cast_prod, Nat.cast_pow] using hr
  have hb_rpow : (b : ℝ) ^ (1 - η) = ∏ p ∈ b.primeFactors, ((p : ℝ) ^ (b.factorization p)) ^ (1 - η) := by
    rw [hb_prod, finset_prod_rpow _ _ _ (fun p _ => by positivity)]
  rw [hphi_eq, hb_rpow, hb_prod, ← Finset.prod_mul_distrib]
  have hsplit : (∏ p ∈ b.primeFactors, ((p : ℝ) ^ (b.factorization p) * (1 - ((p : ℝ))⁻¹))) =
      (∏ p ∈ b.primeFactors.filter (· < P0), ((p : ℝ) ^ (b.factorization p) * (1 - ((p : ℝ))⁻¹))) *
      (∏ p ∈ b.primeFactors.filter (fun p => ¬ p < P0), ((p : ℝ) ^ (b.factorization p) * (1 - ((p : ℝ))⁻¹))) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hsplit_r : (∏ p ∈ b.primeFactors, ((p : ℝ) ^ (b.factorization p)) ^ (1 - η)) =
      (∏ p ∈ b.primeFactors.filter (· < P0), ((p : ℝ) ^ (b.factorization p)) ^ (1 - η)) *
      (∏ p ∈ b.primeFactors.filter (fun p => ¬ p < P0), ((p : ℝ) ^ (b.factorization p)) ^ (1 - η)) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hsplit, hsplit_r, ← mul_assoc]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg (fun p _ => by positivity))
    (Finset.prod_nonneg (fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      have : ((p : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      exact mul_nonneg (by positivity) (by linarith)))
  · have hcard : (b.primeFactors.filter (· < P0)).card ≤ P0 := by
      calc (b.primeFactors.filter (· < P0)).card
          ≤ (Finset.range P0).card := Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        _ = P0 := Finset.card_range P0
    have hpow2 : (2 : ℝ)⁻¹ ^ P0 ≤ (2 : ℝ)⁻¹ ^ (b.primeFactors.filter (· < P0)).card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
    calc (2 : ℝ)⁻¹ ^ P0 * ∏ p ∈ b.primeFactors.filter (· < P0), ((p : ℝ) ^ (b.factorization p)) ^ (1 - η)
        ≤ (2 : ℝ)⁻¹ ^ (b.primeFactors.filter (· < P0)).card *
            ∏ p ∈ b.primeFactors.filter (· < P0), ((p : ℝ) ^ (b.factorization p)) ^ (1 - η) :=
          mul_le_mul_of_nonneg_right hpow2 (Finset.prod_nonneg (fun _ _ => by positivity))
      _ = ∏ p ∈ b.primeFactors.filter (· < P0), ((2 : ℝ)⁻¹ * ((p : ℝ) ^ (b.factorization p)) ^ (1 - η)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ ∏ p ∈ b.primeFactors.filter (· < P0), ((p : ℝ) ^ (b.factorization p) * (1 - ((p : ℝ))⁻¹)) := by
          refine finset_prod_le_prod_nonneg (fun _ _ => by positivity) (fun p hp => ?_)
          have hp_mem := (Finset.mem_filter.mp hp).1
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp_mem).two_le
          have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ (b.factorization p) := one_le_pow₀ (by linarith)
          have hrp : ((p : ℝ) ^ (b.factorization p)) ^ (1 - η) ≤ (p : ℝ) ^ (b.factorization p) := by
            have := Real.rpow_le_rpow_of_exponent_le hge1 (show 1 - η ≤ 1 by linarith)
            rwa [Real.rpow_one] at this
          have hinv : (2 : ℝ)⁻¹ ≤ 1 - ((p : ℝ))⁻¹ := by
            have : ((p : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
            linarith
          rw [mul_comm ((p : ℝ) ^ (b.factorization p))]
          exact mul_le_mul hinv hrp (by positivity) (by linarith)
  · refine finset_prod_le_prod_nonneg (fun _ _ => by positivity) (fun p hp => ?_)
    have hp_mem := (Finset.mem_filter.mp hp).1
    have hp_ge : P0 ≤ p := by have := (Finset.mem_filter.mp hp).2; omega
    have hprime := Nat.prime_of_mem_primeFactors hp_mem
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    have he1 : 1 ≤ b.factorization p := Nat.Prime.factorization_pos_of_dvd hprime (by omega)
      (Nat.dvd_of_mem_primeFactors hp_mem)
    have h2_le_peta : (2 : ℝ) ≤ (p : ℝ) ^ η := by
      have h1 : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) := by
        calc (2 : ℝ) ^ (1 / η) ≤ (⌈(2 : ℝ) ^ (1 / η)⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (P0 : ℝ) := by dsimp only [P0]; push_cast; linarith
          _ ≤ (p : ℝ) := by exact_mod_cast hp_ge
      have h2 := Real.rpow_le_rpow (by positivity) h1 (le_of_lt hη)
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hη), Real.rpow_one] at h2
      exact h2
    have hpe_ge_p : (p : ℝ) ≤ (p : ℝ) ^ (b.factorization p) := by
      have : (p : ℝ) ^ 1 ≤ (p : ℝ) ^ (b.factorization p) := pow_le_pow_right₀ (by linarith) he1
      simpa using this
    have h2_le_pe : (2 : ℝ) ≤ ((p : ℝ) ^ (b.factorization p)) ^ η :=
      le_trans h2_le_peta (Real.rpow_le_rpow (by linarith) hpe_ge_p (le_of_lt hη))
    have hinv_ge : ((p : ℝ) ^ (b.factorization p)) ^ (-η) ≤ 1 - ((p : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      have h1 : (((p : ℝ) ^ (b.factorization p)) ^ η)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2_le_pe
      have h2 : ((p : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
      linarith
    have hrp_eq : ((p : ℝ) ^ (b.factorization p)) ^ (1 - η) =
        (p : ℝ) ^ (b.factorization p) * ((p : ℝ) ^ (b.factorization p)) ^ (-η) := by
      rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
    rw [hrp_eq]
    exact mul_le_mul_of_nonneg_left hinv_ge (by positivity)

lemma log_A1_upper (δ : ℝ) (hδ : 0 < δ) :
    ∃ B₀ : ℝ, 2 ≤ B₀ ∧ ∀ B : ℝ, B₀ ≤ B →
      (∑ b ∈ psiPos B, (Nat.totient b : ℝ) * Real.log (b : ℝ)) ≤
        (cPhi / 2 + δ) * B ^ 2 * Real.log B := by
  let D := cPhi + δ + 1
  have hD_pos : 0 < D := by dsimp only [D]; linarith [cPhi_pos]
  let η : ℝ := min (1 / 2) (δ / (4 * D))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨C, hC_pos, hC_lb⟩ := totient_ge_rpow η hη_pos hη_lt1
  obtain ⟨B₁, hB₁, hsum_up⟩ := sum_totient_psiPos_upper (δ / 4) (by positivity)
  have hlog_C_tend : Filter.Tendsto (fun B : ℝ => Real.log (C⁻¹) / ((1 - η) * Real.log B))
      Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_log_atTop.const_mul_atTop (show 0 < 1 - η by linarith)
    exact tendsto_const_nhds.div_atTop h1
  obtain ⟨B₂, hB₂⟩ := (Metric.tendsto_atTop.mp hlog_C_tend) (δ / (4 * D)) (by positivity)
  refine ⟨max (max 2 B₁) (max B₂ (Real.exp 1)),
    le_trans (le_max_left 2 B₁) (le_max_left _ _), fun B hB => ?_⟩
  have hB1 : B₁ ≤ B := le_trans (le_max_right 2 B₁) (le_trans (le_max_left _ _) hB)
  have hB2 : B₂ ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hB)
  have hBe : Real.exp 1 ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB)
  have hlogB_ge1 : 1 ≤ Real.log B := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log B := Real.log_le_log (Real.exp_pos 1) hBe
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 1) hBe
  have hlog_b_le : ∀ b ∈ psiPos B,
      Real.log (b : ℝ) ≤ (1 / (1 - η) + δ / (4 * D)) * Real.log B := by
    intro b hb
    have ⟨hb1, hbphi⟩ := (mem_psiPos_iff (le_of_lt hB_pos)).mp hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have h1 : (b : ℝ) ^ (1 - η) ≤ C⁻¹ * B := by
      have hlb := le_trans (hC_lb b hb1) hbphi
      have := mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr (le_of_lt hC_pos))
      rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hC_pos), one_mul] at this
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_rpow hb_pos, Real.log_mul (ne_of_gt (inv_pos.mpr hC_pos)) (ne_of_gt hB_pos)] at hlog
    have hdiv : Real.log (b : ℝ) ≤ (Real.log B + Real.log (C⁻¹)) / (1 - η) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have herr := hB₂ B hB2
    rw [Real.dist_eq, sub_zero, abs_lt] at herr
    have hlogC : Real.log (C⁻¹) / (1 - η) ≤ (δ / (4 * D)) * Real.log B := by
      have h2 := herr.2
      rw [div_lt_iff₀ (by positivity)] at h2
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hsplit : (Real.log B + Real.log (C⁻¹)) / (1 - η) =
        (1 / (1 - η)) * Real.log B + Real.log (C⁻¹) / (1 - η) := by ring
    linarith
  have hsum1 : (∑ b ∈ psiPos B, (Nat.totient b : ℝ) * Real.log (b : ℝ)) ≤
      (1 / (1 - η) + δ / (4 * D)) * Real.log B * (∑ b ∈ psiPos B, (Nat.totient b : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun b hb => ?_)
    rw [mul_comm _ (Nat.totient b : ℝ)]
    exact mul_le_mul_of_nonneg_left (hlog_b_le b hb) (Nat.cast_nonneg _)
  have hsum2 := hsum_up B hB1
  have hcoef_le : (1 / (1 - η) + δ / (4 * D)) * (cPhi / 2 + δ / 4) ≤ cPhi / 2 + δ := by
    have h1 : 1 / (1 - η) ≤ 1 + 2 * η := by
      have hη_half : η ≤ 1 / 2 := min_le_left _ _
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : η ≤ δ / (4 * D) := min_le_right _ _
    have h3 : (1 / (1 - η) + δ / (4 * D)) ≤ 1 + 3 * δ / (4 * D) := by
      have h3' : 1 + 2 * (δ / (4 * D)) + δ / (4 * D) = 1 + 3 * δ / (4 * D) := by ring
      linarith
    have h4 : 0 ≤ cPhi / 2 + δ / 4 := by linarith [cPhi_pos]
    have hfrac : (cPhi / 2 + δ / 4) / D ≤ 1 := by
      rw [div_le_one hD_pos]; dsimp only [D]; linarith [cPhi_pos]
    have h5 : (1 + 3 * δ / (4 * D)) * (cPhi / 2 + δ / 4) =
        cPhi / 2 + δ / 4 + (3 * δ / 4) * ((cPhi / 2 + δ / 4) / D) := by ring
    have hmul := mul_le_mul_of_nonneg_right h3 h4
    have h6 : (3 * δ / 4) * ((cPhi / 2 + δ / 4) / D) ≤ 3 * δ / 4 := by nlinarith
    linarith
  have hnn : 0 ≤ (1 / (1 - η) + δ / (4 * D)) * Real.log B :=
    mul_nonneg (add_nonneg (div_nonneg zero_le_one (by linarith)) (by positivity)) (by linarith)
  have hcomb := le_trans hsum1 (mul_le_mul_of_nonneg_left hsum2 hnn)
  have hrew : (1 / (1 - η) + δ / (4 * D)) * Real.log B * ((cPhi / 2 + δ / 4) * B ^ 2) =
      ((1 / (1 - η) + δ / (4 * D)) * (cPhi / 2 + δ / 4)) * B ^ 2 * Real.log B := by ring
  rw [hrew] at hcomb
  exact le_trans hcomb (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg B)) (by linarith))

lemma log_A2_upper : ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
    (∑ b ∈ psiPos B, (Nat.totient b : ℝ) *
      ∑ p ∈ b.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤ C * B ^ 2 := by
  obtain ⟨C0, hC0_pos, hC0_lin⟩ := psiPos_linear_bound
  have hsum_tail : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    have h := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)
    have h' := h.comp_injective Nat.succ_injective
    refine h'.congr (fun n => ?_)
    simp only [Function.comp_def, Nat.cast_succ, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  let S_tail := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))
  have hS_pos : 0 < S_tail := by
    calc (0 : ℝ) < (((0 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by positivity
      _ ≤ S_tail := hsum_tail.le_tsum 0 (fun n _ => by positivity)
  refine ⟨8 * C0 * S_tail, by positivity, fun B hB => ?_⟩
  have hB_pos : 0 < B := by linarith
  -- Any prime p dividing some b in psiPos B satisfies p - 1 <= phi(b) <= B, so p <= ⌊B⌋₊ + 1
  let Pbig := Nat.primesBelow (⌊B⌋₊ + 2)
  have hpf_sub : ∀ b ∈ psiPos B, b.primeFactors ⊆ Pbig := by
    intro b hb p hp
    have ⟨hb1, hbphi⟩ := (mem_psiPos_iff (by linarith)).mp hb
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hphi_dvd : Nat.totient p ∣ Nat.totient b := Nat.totient_dvd_of_dvd hdvd
    have hphi_le : p - 1 ≤ Nat.totient b := by
      rw [← Nat.totient_prime hprime]
      exact Nat.le_of_dvd (Nat.totient_pos.mpr hb1) hphi_dvd
    have hphi_nat : Nat.totient b ≤ ⌊B⌋₊ := Nat.le_floor hbphi
    exact Nat.mem_primesBelow.mpr ⟨by omega, hprime⟩
  have hswap : (∑ b ∈ psiPos B, (Nat.totient b : ℝ) *
        ∑ p ∈ b.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤
      ∑ p ∈ Pbig, (Real.log (p : ℝ) / ((p : ℝ) - 1)) *
        (B * (((psiPos B).filter (fun b => p ∣ b)).card : ℝ)) := by
    have h1 : (∑ b ∈ psiPos B, (Nat.totient b : ℝ) *
          ∑ p ∈ b.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)) =
        ∑ b ∈ psiPos B, ∑ p ∈ Pbig,
          if p ∣ b then (Nat.totient b : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) else 0 := by
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      have hb1 : 1 ≤ b := ((mem_psiPos_iff (by linarith)).mp hb).1
      ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · intro ⟨hp, hdvd, _⟩
        exact ⟨hpf_sub b hb (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩), hdvd⟩
      · intro ⟨hpP, hdvd⟩
        exact ⟨Nat.prime_of_mem_primesBelow hpP, hdvd, by omega⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_le_sum (fun p hp => ?_)
    rw [← Finset.sum_filter]
    have hlog_nn : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) - 1) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    calc (∑ b ∈ (psiPos B).filter (fun b => p ∣ b), (Nat.totient b : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)))
        ≤ ∑ _b ∈ (psiPos B).filter (fun b => p ∣ b), (B * (Real.log (p : ℝ) / ((p : ℝ) - 1))) := by
          refine Finset.sum_le_sum (fun b hb => ?_)
          have hbphi := ((mem_psiPos_iff (by linarith)).mp (Finset.mem_filter.mp hb).1).2
          exact mul_le_mul_of_nonneg_right hbphi hlog_nn
      _ = (Real.log (p : ℝ) / ((p : ℝ) - 1)) * (B * (((psiPos B).filter (fun b => p ∣ b)).card : ℝ)) := by
          simp; ring
  have hdiv_card : ∀ p ∈ Pbig,
      (((psiPos B).filter (fun b => p ∣ b)).card : ℝ) ≤ C0 * (B / ((p : ℝ) - 1)) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primesBelow hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    have hinj : ((psiPos B).filter (fun b => p ∣ b)).card ≤ (psiPos (B / ((p : ℝ) - 1))).card := by
      refine Finset.card_le_card_of_injOn (fun b => b / p) ?_ ?_
      · intro b hb
        rw [Finset.mem_coe] at hb ⊢
        dsimp only
        have hb_mem := (Finset.mem_filter.mp hb).1
        have hpdvd := (Finset.mem_filter.mp hb).2
        have ⟨hb1, hbphi⟩ := (mem_psiPos_iff (by linarith)).mp hb_mem
        have hk_pos : 1 ≤ b / p := Nat.div_pos (Nat.le_of_dvd hb1 hpdvd) hprime.pos
        rw [mem_psiPos_iff (div_nonneg (by linarith) (by linarith))]
        refine ⟨hk_pos, ?_⟩
        rw [le_div_iff₀ (by linarith)]
        have hphi_mul_le : (p - 1) * Nat.totient (b / p) ≤ Nat.totient b := by
          let k := b / p
          have hk_def : b / p = k := rfl
          have hbk : b = p * k := (Nat.mul_div_cancel' hpdvd).symm
          rw [hk_def]
          by_cases hpk : p ∣ k
          · obtain ⟨m, hm⟩ := hpk
            have h1 : Nat.totient (p * k) = p * Nat.totient k := by
              have hq1 := Nat.totient_eq_mul_prod_factors (p * k)
              have hq2 := Nat.totient_eq_mul_prod_factors k
              have hpf_eq : (p * k).primeFactors = k.primeFactors := by
                ext q; simp only [Nat.mem_primeFactors]
                constructor
                · intro ⟨hq, hqpk, _⟩
                  refine ⟨hq, ?_, by omega⟩
                  rcases hq.dvd_mul.mp hqpk with hqp | hqk
                  · have : q = p := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hqp
                    exact this ▸ ⟨m, hm⟩
                  · exact hqk
                · intro ⟨hq, hqk, _⟩
                  exact ⟨hq, dvd_mul_of_dvd_right hqk p, by have := hprime.pos; positivity⟩
              rw [hpf_eq] at hq1
              have hq3 : (Nat.totient (p * k) : ℚ) = (p : ℚ) * (Nat.totient k : ℚ) := by
                rw [hq1, hq2, Nat.cast_mul]; ring
              exact_mod_cast hq3
            rw [hbk, h1]
            exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)
          · have hcop : Nat.Coprime p k := hprime.coprime_iff_not_dvd.mpr hpk
            rw [hbk, Nat.totient_mul hcop, Nat.totient_prime hprime]
        have hcast : ((p : ℝ) - 1) * (Nat.totient (b / p) : ℝ) ≤ (Nat.totient b : ℝ) := by
          have : (((p - 1) * Nat.totient (b / p) : ℕ) : ℝ) ≤ (Nat.totient b : ℝ) := by exact_mod_cast hphi_mul_le
          rwa [Nat.cast_mul, Nat.cast_sub hprime.one_le, Nat.cast_one] at this
        linarith
      · intro b1 hb1 b2 hb2 heq
        rw [Finset.mem_coe] at hb1 hb2
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hb1).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hb2).2
        rw [← h1, ← h2, heq]
    calc (((psiPos B).filter (fun b => p ∣ b)).card : ℝ)
        ≤ ((psiPos (B / ((p : ℝ) - 1))).card : ℝ) := by exact_mod_cast hinj
      _ ≤ C0 * (B / ((p : ℝ) - 1)) := hC0_lin _ (div_nonneg (by linarith) (by linarith))
  have hlog_p_le : ∀ p ∈ Pbig,
      Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 8 * ((p - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primesBelow hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hlog_sqrt : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have h1 : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
      rw [Real.log_sqrt (by linarith)] at h1
      linarith
    have hsqrt_le : Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt ((p : ℝ) - 1) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (le_of_lt hpm1_pos)]
      linarith
    have hlog_pm1 : Real.log (p : ℝ) ≤ 4 * Real.sqrt ((p : ℝ) - 1) := by linarith
    have hcast_pm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hprime.one_le, Nat.cast_one]
    rw [hcast_pm1]
    have hpow_eq : ((p : ℝ) - 1) ^ (-(3 / 2 : ℝ)) = Real.sqrt ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((p : ℝ) - 1) 2, ← Real.rpow_sub hpm1_pos]
      norm_num
    rw [hpow_eq]
    have h1 := div_le_div_of_nonneg_right hlog_pm1 (sq_nonneg ((p : ℝ) - 1))
    have hnn_rhs : (0 : ℝ) ≤ Real.sqrt ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by positivity
    have h4eq : 4 * Real.sqrt ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 =
        4 * (Real.sqrt ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) := by ring
    linarith
  have hsum_p_le : (∑ p ∈ Pbig, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ 8 * S_tail := by
    calc (∑ p ∈ Pbig, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2)
        ≤ ∑ p ∈ Pbig, (8 * ((p - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := Finset.sum_le_sum hlog_p_le
      _ = 8 * ∑ p ∈ Pbig, ((p - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * S_tail := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hinj : (∑ p ∈ Pbig, ((p - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
              ∑ n ∈ Pbig.image (fun p : ℕ => p - 2), (((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl (fun p hp => ?_)
              have hp2 := (Nat.prime_of_mem_primesBelow hp).two_le
              congr 1
              have hnat : (p - 2) + 1 = p - 1 := by omega
              have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
              simpa [Nat.cast_add, Nat.cast_one] using hcast.symm
            · intro a ha b hb h
              rw [Finset.mem_coe] at ha hb
              dsimp only at h
              have := (Nat.prime_of_mem_primesBelow ha).two_le
              have := (Nat.prime_of_mem_primesBelow hb).two_le
              omega
          rw [hinj]
          exact hsum_tail.sum_le_tsum _ (fun n _ => by positivity)
  calc (∑ b ∈ psiPos B, (Nat.totient b : ℝ) * ∑ p ∈ b.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1))
      ≤ ∑ p ∈ Pbig, (Real.log (p : ℝ) / ((p : ℝ) - 1)) * (B * (C0 * (B / ((p : ℝ) - 1)))) := by
        refine le_trans hswap (Finset.sum_le_sum (fun p hp => ?_))
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
        have hlog_nn : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) - 1) :=
          div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdiv_card p hp) (le_of_lt hB_pos)) hlog_nn
    _ = C0 * B ^ 2 * ∑ p ∈ Pbig, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p hp => ?_)
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
        field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
    _ ≤ C0 * B ^ 2 * (8 * S_tail) := mul_le_mul_of_nonneg_left hsum_p_le (by positivity)
    _ = (8 * C0 * S_tail) * B ^ 2 := by ring

/-
  Stage 2 (Parts 3 & 4) of Audit.A1638.claim_1:
  Part 3: Auxiliary rational functions R_n(t), Laurent coefficients a_{i,k}, symmetry, and LemmaLin.
  Part 4: Arithmetic lemmas (consecutive arithmetic progressions, AriF, LemmaAri, Sprang's Lemma).
-/

/- Part 3: Auxiliary rational functions, Laurent decomposition, symmetry, and linear forms -/

structure GoodZeroSet (F : Finset ℚ) : Prop where
  one_mem : (1 : ℚ) ∈ F
  pos : ∀ θ ∈ F, (0 : ℚ) < θ
  le_one : ∀ θ ∈ F, θ ≤ 1
  symm : ∀ θ ∈ F, θ ≠ 1 → 1 - θ ∈ F

noncomputable def P_step_F (F : Finset ℚ) (q_r : ℕ) : ℕ :=
  2 * q_r * F.lcm (fun θ => θ.den.primeFactors.lcm (fun p => p - 1))

lemma finset_lcm_pos {α : Type*} {s : Finset α} {f : α → ℕ}
    (hf : ∀ x ∈ s, 0 < f x) : 0 < s.lcm f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.lcm_insert]
    exact Nat.lcm_pos (hf a (Finset.mem_insert_self a t))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

lemma P_step_F_pos (F : Finset ℚ) {q_r : ℕ} (hq : 1 ≤ q_r) :
    0 < P_step_F F q_r := by
  unfold P_step_F
  refine Nat.mul_pos (by omega) ?_
  refine finset_lcm_pos (fun θ _ => finset_lcm_pos (fun p hp => ?_))
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

lemma P_step_F_dvd_props {F : Finset ℚ} {q_r p_r n : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n) :
    q_r ∣ n ∧
    2 ∣ (n / q_r) ∧
    2 ≤ n / q_r ∧
    2 ≤ p_r * (n / q_r) ∧
    Even ((2 * p_r + q_r) * (n / q_r)) ∧
    (∀ θ ∈ F, ∀ p ∈ θ.den.primeFactors, (p - 1) ∣ (n / q_r)) := by
  set L := F.lcm (fun θ => θ.den.primeFactors.lcm (fun p => p - 1))
  have h2qL : 2 * q_r * L ∣ n := hdvd
  have hq_dvd : q_r ∣ n := dvd_trans (dvd_trans (dvd_mul_left q_r 2) (dvd_mul_right _ L)) h2qL
  obtain ⟨k, hk⟩ := h2qL
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp at hk; omega
    · exact hkpos
  have hL_pos : 1 ≤ L := finset_lcm_pos (fun θ _ => finset_lcm_pos (fun p hp' => by
    have := (Nat.prime_of_mem_primeFactors hp').two_le; omega))
  have hdiv_eq : n / q_r = 2 * L * k := by
    have : n = q_r * (2 * L * k) := by rw [hk]; ring
    rw [this, Nat.mul_div_right _ (by omega)]
  have h2_dvd : 2 ∣ (n / q_r) := ⟨L * k, by rw [hdiv_eq]; ring⟩
  have hdiv_ge2 : 2 ≤ n / q_r := by rw [hdiv_eq]; nlinarith
  have hrn_ge2 : 2 ≤ p_r * (n / q_r) := by nlinarith
  have hWn_even : Even ((2 * p_r + q_r) * (n / q_r)) := by
    obtain ⟨m, hm⟩ := h2_dvd
    exact ⟨(2 * p_r + q_r) * m, by rw [hm]; ring⟩
  have hpm1 : ∀ θ ∈ F, ∀ p ∈ θ.den.primeFactors, (p - 1) ∣ (n / q_r) := by
    intro θ hθ p hp'
    have h1 : (p - 1) ∣ θ.den.primeFactors.lcm (fun p => p - 1) := Finset.dvd_lcm hp'
    have h2 : θ.den.primeFactors.lcm (fun p => p - 1) ∣ L := Finset.dvd_lcm hθ
    have h3 : L ∣ n / q_r := ⟨2 * k, by rw [hdiv_eq]; ring⟩
    exact dvd_trans (dvd_trans h1 h2) h3
  exact ⟨hq_dvd, h2_dvd, hdiv_ge2, hrn_ge2, hWn_even, hpm1⟩

/- Polynomial truncated geometric inverse and Laurent decomposition apparatus -/

lemma poly_coeff_finset_sum {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) (d : ℕ) :
    (∑ x ∈ s, f x).coeff d = ∑ x ∈ s, (f x).coeff d :=
  map_sum (Polynomial.lcoeff ℚ d) f s

lemma poly_eval_finset_sum {α : Type*} {R : Type*} [CommSemiring R]
    (s : Finset α) (f : α → Polynomial R) (t : R) :
    (∑ x ∈ s, f x).eval t = ∑ x ∈ s, (f x).eval t :=
  map_sum (Polynomial.evalRingHom t) f s

lemma poly_natDegree_finset_sum_le {α : Type*} {s : Finset α} {f : α → Polynomial ℚ} {M : ℕ}
    (h : ∀ x ∈ s, (f x).natDegree ≤ M) : (∑ x ∈ s, f x).natDegree ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a t))
        (ih (fun x hx => h x (Finset.mem_insert_of_mem hx))))

lemma poly_natDegree_finset_sum_lt {α : Type*} {s : Finset α} {f : α → Polynomial ℚ} {M : ℕ}
    (hM : 0 < M) (h : ∀ x ∈ s, (f x).natDegree < M) : (∑ x ∈ s, f x).natDegree < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a t))
        (ih (fun x hx => h x (Finset.mem_insert_of_mem hx))))

noncomputable def geomPoly (c : ℚ) (s : ℕ) : Polynomial ℚ :=
  ∑ l ∈ Finset.range (s + 1), Polynomial.C ((-c) ^ l) * Polynomial.X ^ l

lemma geomPoly_mul_one_add (c : ℚ) (s : ℕ) :
    (1 + Polynomial.C c * Polynomial.X) * geomPoly c s =
      1 - (Polynomial.C (-c) * Polynomial.X) ^ (s + 1) := by
  unfold geomPoly
  have h1 : (1 + Polynomial.C c * Polynomial.X) *
      ∑ l ∈ Finset.range (s + 1), Polynomial.C ((-c) ^ l) * Polynomial.X ^ l =
      ∑ l ∈ Finset.range (s + 1),
        (Polynomial.C ((-c) ^ l) * Polynomial.X ^ l -
          Polynomial.C ((-c) ^ (l + 1)) * Polynomial.X ^ (l + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [pow_succ, pow_succ, map_mul, map_neg]
    ring
  rw [h1, Finset.sum_range_sub' (fun l => Polynomial.C ((-c) ^ l) * Polynomial.X ^ l) (s + 1)]
  rw [pow_zero, pow_zero, map_one, mul_one, mul_pow, map_pow]

lemma X_pow_dvd_one_add_mul_geomPoly (c : ℚ) (s : ℕ) :
    Polynomial.X ^ (s + 1) ∣
      (1 + Polynomial.C c * Polynomial.X) ^ (s + 1) * (geomPoly c s) ^ (s + 1) - 1 := by
  rw [← mul_pow, geomPoly_mul_one_add]
  have hfact : ∀ a : Polynomial ℚ, ∀ m : ℕ, a ∣ (1 - a) ^ m - 1 := by
    intro a m
    induction m with
    | zero => simp
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨q * (1 - a) - 1, ?_⟩
      rw [pow_succ]
      have h1 : (1 - a) ^ k = a * q + 1 := by linear_combination hq
      rw [h1]
      ring
  have hdvd1 := hfact ((Polynomial.C (-c) * Polynomial.X) ^ (s + 1)) (s + 1)
  have hdvd2 : Polynomial.X ^ (s + 1) ∣ (Polynomial.C (-c) * Polynomial.X) ^ (s + 1) := by
    rw [mul_pow]
    exact dvd_mul_left _ _
  exact dvd_trans hdvd2 hdvd1

lemma isCoprime_X_add_C_pow {a b : ℚ} (hab : a ≠ b) (m k : ℕ) :
    IsCoprime ((Polynomial.X + Polynomial.C a) ^ m) ((Polynomial.X + Polynomial.C b) ^ k) := by
  have h1 : IsCoprime (Polynomial.X + Polynomial.C a) (Polynomial.X + Polynomial.C b) := by
    refine ⟨Polynomial.C ((a - b)⁻¹), Polynomial.C (-((a - b)⁻¹)), ?_⟩
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hinv : Polynomial.C ((a - b)⁻¹) * Polynomial.C (a - b) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hsub, map_one]
    calc Polynomial.C (a - b)⁻¹ * (Polynomial.X + Polynomial.C a) +
          Polynomial.C (-(a - b)⁻¹) * (Polynomial.X + Polynomial.C b)
        = Polynomial.C (a - b)⁻¹ * (Polynomial.C a - Polynomial.C b) := by
            rw [map_neg]; ring
      _ = Polynomial.C (a - b)⁻¹ * Polynomial.C (a - b) := by rw [← map_sub]
      _ = 1 := hinv
  exact (h1.pow_left).pow_right

noncomputable def pfD (s n k : ℕ) : Polynomial ℚ :=
  ∏ j ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ)) ^ (s + 1)

noncomputable def pfConst (s n k : ℕ) : ℚ :=
  ∏ j ∈ (Finset.range (n + 1)).erase k, ((j : ℚ) - (k : ℚ)) ^ (s + 1)

noncomputable def pfQ (P : Polynomial ℚ) (s n k : ℕ) : Polynomial ℚ :=
  Polynomial.C (pfConst s n k)⁻¹ * (P.comp (Polynomial.X - Polynomial.C (k : ℚ))) *
    ∏ j ∈ (Finset.range (n + 1)).erase k,
      (geomPoly (((j : ℚ) - (k : ℚ))⁻¹) s) ^ (s + 1)

noncomputable def pfA (P : Polynomial ℚ) (s n i k : ℕ) : ℚ :=
  (pfQ P s n k).coeff (s + 1 - i)

lemma pfConst_ne_zero (s n k : ℕ) : pfConst s n k ≠ 0 := by
  unfold pfConst
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hne : j ≠ k := (Finset.mem_erase.mp hj).1
  refine pow_ne_zero _ ?_
  intro hsub
  have : (j : ℚ) = (k : ℚ) := sub_eq_zero.mp hsub
  exact hne (Nat.cast_injective this)

lemma pfD_natDegree (s n k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
    (pfD s n k).natDegree = (s + 1) * n := by
  unfold pfD
  have hmonic : ∀ j ∈ (Finset.range (n + 1)).erase k,
      ((Polynomial.X + Polynomial.C (j : ℚ)) ^ (s + 1)).Monic := by
    intro j _
    exact (Polynomial.monic_X_add_C (j : ℚ)).pow (s + 1)
  rw [Polynomial.natDegree_prod_of_monic _ _ hmonic]
  have hdeg1 : ∀ j ∈ (Finset.range (n + 1)).erase k,
      ((Polynomial.X + Polynomial.C (j : ℚ)) ^ (s + 1)).natDegree = s + 1 := by
    intro j _
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  rw [Finset.sum_congr rfl hdeg1, Finset.sum_const, Finset.card_erase_of_mem hk,
    Finset.card_range]
  simp [Nat.mul_comm]

lemma pfD_monic (s n k : ℕ) : (pfD s n k).Monic := by
  unfold pfD
  exact Polynomial.monic_prod_of_monic _ _ (fun j _ => (Polynomial.monic_X_add_C (j : ℚ)).pow _)

lemma pfD_comp_sub (s n k : ℕ) :
    (pfD s n k).comp (Polynomial.X - Polynomial.C (k : ℚ)) =
      Polynomial.C (pfConst s n k) *
        ∏ j ∈ (Finset.range (n + 1)).erase k,
          (1 + Polynomial.C (((j : ℚ) - (k : ℚ))⁻¹) * Polynomial.X) ^ (s + 1) := by
  unfold pfD pfConst
  rw [Polynomial.prod_comp, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hne : (j : ℚ) - (k : ℚ) ≠ 0 := by
    intro hsub
    exact (Finset.mem_erase.mp hj).1 (Nat.cast_injective (sub_eq_zero.mp hsub))
  rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    map_pow, ← mul_pow]
  congr 1
  rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul, map_sub]
  ring

lemma X_pow_dvd_trunc_sub (Q : Polynomial ℚ) (s : ℕ) :
    Polynomial.X ^ (s + 1) ∣
      Q - ∑ l ∈ Finset.range (s + 1), Polynomial.C (Q.coeff l) * Polynomial.X ^ l := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, poly_coeff_finset_sum]
  have hsum : (∑ l ∈ Finset.range (s + 1),
      (Polynomial.C (Q.coeff l) * Polynomial.X ^ l).coeff d) = Q.coeff d := by
    rw [Finset.sum_eq_single d]
    · simp [Polynomial.coeff_C_mul]
    · intro l _ hld
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hld]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hd))
  rw [hsum, sub_self]

lemma finset_prod_sub_one_dvd {α : Type*} {R : Type*} [CommRing R] {t : Finset α}
    {d : R} {f : α → R} (hf : ∀ x ∈ t, d ∣ f x - 1) :
    d ∣ (∏ x ∈ t, f x) - 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a u)
    have h2 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have heq : f a * ∏ x ∈ u, f x - 1 = (f a - 1) * (∏ x ∈ u, f x) + ((∏ x ∈ u, f x) - 1) := by
      ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) h2

lemma pf_poly_eq (P : Polynomial ℚ) (s n : ℕ)
    (hdeg : P.natDegree < (s + 1) * (n + 1)) :
    P = ∑ k ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.Icc 1 (s + 1),
        Polynomial.C (pfA P s n i k) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s + 1 - i)) *
      pfD s n k := by
  let A_poly : ℕ → Polynomial ℚ := fun k =>
    ∑ l ∈ Finset.range (s + 1), Polynomial.C ((pfQ P s n k).coeff l) * Polynomial.X ^ l
  have hA_eq : ∀ k : ℕ,
      (∑ i ∈ Finset.Icc 1 (s + 1),
        Polynomial.C (pfA P s n i k) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s + 1 - i)) =
      (A_poly k).comp (Polynomial.X + Polynomial.C (k : ℚ)) := by
    intro k
    dsimp only [A_poly, pfA]
    rw [Polynomial.sum_comp]
    refine Finset.sum_bij (fun i _ => s + 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]; omega
    · intro i1 hi1 i2 hi2 h
      rw [Finset.mem_Icc] at hi1 hi2; omega
    · intro l hl
      rw [Finset.mem_range] at hl
      refine ⟨s + 1 - l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i _
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hsum_eq : (∑ k ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.Icc 1 (s + 1),
        Polynomial.C (pfA P s n i k) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s + 1 - i)) *
      pfD s n k) =
      ∑ k ∈ Finset.range (n + 1), (A_poly k).comp (Polynomial.X + Polynomial.C (k : ℚ)) * pfD s n k :=
    Finset.sum_congr rfl (fun k _ => by rw [hA_eq k])
  rw [hsum_eq]
  set Diff := (∑ k ∈ Finset.range (n + 1),
    (A_poly k).comp (Polynomial.X + Polynomial.C (k : ℚ)) * pfD s n k) - P
  have hdvd_each : ∀ m ∈ Finset.range (n + 1),
      (Polynomial.X + Polynomial.C (m : ℚ)) ^ (s + 1) ∣ Diff := by
    intro m hm
    have hsplit : Diff =
        ((A_poly m).comp (Polynomial.X + Polynomial.C (m : ℚ)) * pfD s n m - P) +
        ∑ k ∈ (Finset.range (n + 1)).erase m,
          (A_poly k).comp (Polynomial.X + Polynomial.C (k : ℚ)) * pfD s n k := by
      dsimp only [Diff]
      rw [← Finset.add_sum_erase _ _ hm]
      ring
    rw [hsplit]
    refine dvd_add ?_ (Finset.dvd_sum (fun k hk => ?_))
    · -- Show (X + C m)^(s+1) ∣ (A_poly m).comp (X + C m) * pfD s n m - P
      have hcomp_dvd : Polynomial.X ^ (s + 1) ∣
          A_poly m * (pfD s n m).comp (Polynomial.X - Polynomial.C (m : ℚ)) -
            P.comp (Polynomial.X - Polynomial.C (m : ℚ)) := by
        have h1 : Polynomial.X ^ (s + 1) ∣
            (pfQ P s n m) * (pfD s n m).comp (Polynomial.X - Polynomial.C (m : ℚ)) -
              P.comp (Polynomial.X - Polynomial.C (m : ℚ)) := by
          rw [pfD_comp_sub]
          unfold pfQ
          have hconst : Polynomial.C (pfConst s n m)⁻¹ * Polynomial.C (pfConst s n m) = 1 := by
            rw [← map_mul, inv_mul_cancel₀ (pfConst_ne_zero s n m), map_one]
          have hrearr :
              Polynomial.C (pfConst s n m)⁻¹ * P.comp (Polynomial.X - Polynomial.C (m : ℚ)) *
                (∏ j ∈ (Finset.range (n + 1)).erase m,
                  geomPoly ((j : ℚ) - (m : ℚ))⁻¹ s ^ (s + 1)) *
                (Polynomial.C (pfConst s n m) *
                  ∏ j ∈ (Finset.range (n + 1)).erase m,
                    (1 + Polynomial.C ((j : ℚ) - (m : ℚ))⁻¹ * Polynomial.X) ^ (s + 1)) -
                P.comp (Polynomial.X - Polynomial.C (m : ℚ)) =
              P.comp (Polynomial.X - Polynomial.C (m : ℚ)) *
                ((∏ j ∈ (Finset.range (n + 1)).erase m,
                    ((1 + Polynomial.C ((j : ℚ) - (m : ℚ))⁻¹ * Polynomial.X) ^ (s + 1) *
                      geomPoly ((j : ℚ) - (m : ℚ))⁻¹ s ^ (s + 1))) - 1) := by
            rw [Finset.prod_mul_distrib]
            have hmul : Polynomial.C (pfConst s n m)⁻¹ * Polynomial.C (pfConst s n m) = 1 := hconst
            linear_combination
              P.comp (Polynomial.X - Polynomial.C (m : ℚ)) *
                (∏ j ∈ (Finset.range (n + 1)).erase m,
                  geomPoly ((j : ℚ) - (m : ℚ))⁻¹ s ^ (s + 1)) *
                (∏ j ∈ (Finset.range (n + 1)).erase m,
                  (1 + Polynomial.C ((j : ℚ) - (m : ℚ))⁻¹ * Polynomial.X) ^ (s + 1)) * hmul
          rw [hrearr]
          refine dvd_mul_of_dvd_right ?_ _
          exact finset_prod_sub_one_dvd (fun j _ => X_pow_dvd_one_add_mul_geomPoly _ s)
        have h2 : Polynomial.X ^ (s + 1) ∣
            (pfQ P s n m - A_poly m) * (pfD s n m).comp (Polynomial.X - Polynomial.C (m : ℚ)) :=
          dvd_mul_of_dvd_left (X_pow_dvd_trunc_sub (pfQ P s n m) s) _
        have hdiff_eq : A_poly m * (pfD s n m).comp (Polynomial.X - Polynomial.C (m : ℚ)) -
            P.comp (Polynomial.X - Polynomial.C (m : ℚ)) =
            (pfQ P s n m * (pfD s n m).comp (Polynomial.X - Polynomial.C (m : ℚ)) -
              P.comp (Polynomial.X - Polynomial.C (m : ℚ))) -
            (pfQ P s n m - A_poly m) * (pfD s n m).comp (Polynomial.X - Polynomial.C (m : ℚ)) := by
          ring
        rw [hdiff_eq]
        exact dvd_sub h1 h2
      obtain ⟨Q, hQ⟩ := hcomp_dvd
      refine ⟨Q.comp (Polynomial.X + Polynomial.C (m : ℚ)), ?_⟩
      have hsub_add : (Polynomial.X - Polynomial.C (m : ℚ)).comp (Polynomial.X + Polynomial.C (m : ℚ)) =
          Polynomial.X := by
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]; ring
      have hcomp := congrArg (fun R : Polynomial ℚ => R.comp (Polynomial.X + Polynomial.C (m : ℚ))) hQ
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.comp_assoc, hsub_add, Polynomial.comp_X] at hcomp
      exact hcomp
    · -- For k != m, (X + C m)^(s+1) ∣ pfD s n k
      have hm_in : m ∈ (Finset.range (n + 1)).erase k :=
        Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hk).1, hm⟩
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hm_in) _
  have hprod_dvd : (∏ m ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C (m : ℚ)) ^ (s + 1)) ∣ Diff := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd_each
    intro a _ b _ hab
    exact isCoprime_X_add_C_pow (fun h => hab (Nat.cast_injective h)) (s + 1) (s + 1)
  have hprod_monic : (∏ m ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C (m : ℚ)) ^ (s + 1)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun m _ => (Polynomial.monic_X_add_C (m : ℚ)).pow _)
  have hprod_deg : (∏ m ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C (m : ℚ)) ^ (s + 1)).natDegree =
      (s + 1) * (n + 1) := by
    rw [Polynomial.natDegree_prod_of_monic (Finset.range (n + 1))
      (fun m => (Polynomial.X + Polynomial.C (m : ℚ)) ^ (s + 1))
      (fun m _ => (Polynomial.monic_X_add_C (m : ℚ)).pow _)]
    have h1 : ∀ m ∈ Finset.range (n + 1),
        ((Polynomial.X + Polynomial.C (m : ℚ)) ^ (s + 1)).natDegree = s + 1 := by
      intro m _
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range]
    simp [Nat.mul_comm]
  have hDiff_deg : Diff.natDegree < (s + 1) * (n + 1) := by
    dsimp only [Diff]
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ hdeg)
    refine poly_natDegree_finset_sum_lt (by omega) (fun k hk => ?_)
    refine lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
    have hA_deg : (A_poly k).natDegree ≤ s := by
      dsimp only [A_poly]
      refine poly_natDegree_finset_sum_le (fun l hl => ?_)
      rw [Finset.mem_range] at hl
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [Polynomial.natDegree_X_pow]
      omega
    have hcomp_deg : ((A_poly k).comp (Polynomial.X + Polynomial.C (k : ℚ))).natDegree ≤ s := by
      refine le_trans Polynomial.natDegree_comp_le ?_
      rw [Polynomial.natDegree_X_add_C, mul_one]
      exact hA_deg
    rw [pfD_natDegree s n k hk]
    nlinarith
  have hDiff_zero : Diff = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hne
    rw [hprod_deg] at hle
    omega
  exact (sub_eq_zero.mp hDiff_zero).symm

lemma pf_unique (s n : ℕ) (a b : ℕ → ℕ → ℚ)
    (heq : (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.Icc 1 (s + 1),
          Polynomial.C (a i k) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s + 1 - i)) *
        pfD s n k) =
      (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.Icc 1 (s + 1),
          Polynomial.C (b i k) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s + 1 - i)) *
        pfD s n k)) :
    ∀ k ∈ Finset.range (n + 1), ∀ i ∈ Finset.Icc 1 (s + 1), a i k = b i k := by
  intro m hm i hi
  let c : ℕ → ℕ → ℚ := fun j k => a j k - b j k
  have hzero : (∑ k ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.Icc 1 (s + 1),
        Polynomial.C (c j k) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s + 1 - j)) *
      pfD s n k) = 0 := by
    have h1 : ∀ k, (∑ j ∈ Finset.Icc 1 (s + 1),
        Polynomial.C (c j k) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s + 1 - j)) * pfD s n k =
        (∑ j ∈ Finset.Icc 1 (s + 1),
          Polynomial.C (a j k) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s + 1 - j)) * pfD s n k -
        (∑ j ∈ Finset.Icc 1 (s + 1),
          Polynomial.C (b j k) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s + 1 - j)) * pfD s n k := by
      intro k
      rw [← sub_mul, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [c]; rw [map_sub]; ring
    simp_rw [h1, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr heq
  set Bm := ∑ j ∈ Finset.Icc 1 (s + 1),
    Polynomial.C (c j m) * (Polynomial.X + Polynomial.C (m : ℚ)) ^ (s + 1 - j)
  have hdvd_prod : (Polynomial.X + Polynomial.C (m : ℚ)) ^ (s + 1) ∣ Bm * pfD s n m := by
    have hsplit : Bm * pfD s n m = -(∑ k ∈ (Finset.range (n + 1)).erase m,
        (∑ j ∈ Finset.Icc 1 (s + 1),
          Polynomial.C (c j k) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s + 1 - j)) *
        pfD s n k) := by
      rw [← Finset.add_sum_erase _ _ hm] at hzero
      exact eq_neg_of_add_eq_zero_left hzero
    rw [hsplit]
    refine dvd_neg.mpr (Finset.dvd_sum (fun k hk => ?_))
    have hm_in : m ∈ (Finset.range (n + 1)).erase k :=
      Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hk).1, hm⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hm_in) _
  have hcop : IsCoprime ((Polynomial.X + Polynomial.C (m : ℚ)) ^ (s + 1)) (pfD s n m) := by
    unfold pfD
    exact IsCoprime.prod_right (fun j hj =>
      isCoprime_X_add_C_pow (fun h => (Finset.mem_erase.mp hj).1 (Nat.cast_injective h).symm) _ _)
  have hdvd_Bm : (Polynomial.X + Polynomial.C (m : ℚ)) ^ (s + 1) ∣ Bm :=
    hcop.dvd_of_dvd_mul_right hdvd_prod
  have hBm_deg : Bm.natDegree < s + 1 := by
    dsimp only [Bm]
    refine poly_natDegree_finset_sum_lt (by omega) (fun j hj => ?_)
    rw [Finset.mem_Icc] at hj
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    omega
  have hBm_zero : Bm = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_Bm hne
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one] at hle
    omega
  have hcomp0 : Bm.comp (Polynomial.X - Polynomial.C (m : ℚ)) = 0 := by
    rw [hBm_zero, Polynomial.zero_comp]
  have hcomp_eq : Bm.comp (Polynomial.X - Polynomial.C (m : ℚ)) =
      ∑ j ∈ Finset.Icc 1 (s + 1), Polynomial.C (c j m) * Polynomial.X ^ (s + 1 - j) := by
    dsimp only [Bm]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp]
    congr 2; ring
  have hcoeff0 : (∑ j ∈ Finset.Icc 1 (s + 1),
      Polynomial.C (c j m) * Polynomial.X ^ (s + 1 - j)).coeff (s + 1 - i) = 0 := by
    rw [← hcomp_eq, hcomp0, Polynomial.coeff_zero]
  rw [poly_coeff_finset_sum, Finset.sum_eq_single i] at hcoeff0
  · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at hcoeff0
    exact sub_eq_zero.mp hcoeff0
  · intro j hj hji
    rw [Finset.mem_Icc] at hi hj
    have hne : s + 1 - i ≠ s + 1 - j := by omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hnot; exact False.elim (hnot hi)

lemma pf_eval_zero_top (P : Polynomial ℚ) (s n k : ℕ)
    (hdeg : P.natDegree < (s + 1) * (n + 1)) (hk : k ∈ Finset.range (n + 1))
    (heval : P.eval (-(k : ℚ)) = 0) :
    pfA P s n (s + 1) k = 0 := by
  have hpoly := congrArg (fun R : Polynomial ℚ => R.eval (-(k : ℚ))) (pf_poly_eq P s n hdeg)
  rw [heval, poly_eval_finset_sum] at hpoly
  rw [Finset.sum_eq_single k] at hpoly
  · rw [Polynomial.eval_mul, poly_eval_finset_sum] at hpoly
    rw [Finset.sum_eq_single (s + 1)] at hpoly
    · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.eval_C] at hpoly
      have hDk : (pfD s n k).eval (-(k : ℚ)) = pfConst s n k := by
        unfold pfD pfConst
        rw [Polynomial.eval_prod]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        simp [sub_eq_add_neg, add_comm]
      rw [hDk] at hpoly
      exact (mul_eq_zero.mp hpoly.symm).resolve_right (pfConst_ne_zero s n k)
    · intro i hi hne
      rw [Finset.mem_Icc] at hi
      have hpos : 1 ≤ s + 1 - i := by omega
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, zero_pow (by omega : s + 1 - i ≠ 0), mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  · intro m hm hmk
    rw [Polynomial.eval_mul]
    have hDm : (pfD s n m).eval (-(k : ℚ)) = 0 := by
      unfold pfD
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hmk, hk⟩) ?_
      simp
    rw [hDm, mul_zero]
  · intro hnot; exact False.elim (hnot hk)

lemma pf_eval_rat (P : Polynomial ℚ) (s n : ℕ)
    (hdeg : P.natDegree < (s + 1) * (n + 1))
    (hzero : ∀ k ∈ Finset.range (n + 1), P.eval (-(k : ℚ)) = 0)
    (t : ℚ) (ht : ∀ k ∈ Finset.range (n + 1), t + (k : ℚ) ≠ 0) :
    P.eval t / (∏ j ∈ Finset.range (n + 1), (t + (j : ℚ)) ^ (s + 1)) =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 s,
        pfA P s n i k / (t + (k : ℚ)) ^ i := by
  have hpoly := congrArg (fun R : Polynomial ℚ => R.eval t) (pf_poly_eq P s n hdeg)
  rw [hpoly, poly_eval_finset_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have htk : t + (k : ℚ) ≠ 0 := ht k hk
  have hprod_split : (∏ j ∈ Finset.range (n + 1), (t + (j : ℚ)) ^ (s + 1)) =
      (t + (k : ℚ)) ^ (s + 1) * (pfD s n k).eval t := by
    unfold pfD
    rw [Polynomial.eval_prod]
    have h1 : (∏ j ∈ (Finset.range (n + 1)).erase k,
        ((Polynomial.X + Polynomial.C (j : ℚ)) ^ (s + 1)).eval t) =
        ∏ j ∈ (Finset.range (n + 1)).erase k, (t + (j : ℚ)) ^ (s + 1) := by
      refine Finset.prod_congr rfl (fun j _ => by simp)
    rw [h1]
    exact (Finset.mul_prod_erase (Finset.range (n + 1)) (fun j => (t + (j : ℚ)) ^ (s + 1)) hk).symm
  have hDk_ne : (pfD s n k).eval t ≠ 0 := by
    unfold pfD
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro j hj
    have hj' := (Finset.mem_erase.mp hj).2
    simpa using pow_ne_zero (s + 1) (ht j hj')
  rw [Polynomial.eval_mul, hprod_split, mul_div_mul_right _ _ hDk_ne,
    poly_eval_finset_sum, Finset.sum_div]
  have htop : pfA P s n (s + 1) k = 0 := pf_eval_zero_top P s n k hdeg hk (hzero k hk)
  have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, htop, zero_mul, zero_div, zero_add]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_Icc] at hi
  have hpow : (t + (k : ℚ)) ^ (s + 1) = (t + (k : ℚ)) ^ i * (t + (k : ℚ)) ^ (s + 1 - i) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, mul_div_mul_right _ _ (pow_ne_zero _ htk)]

lemma pf_eval_real (P : Polynomial ℚ) (s n : ℕ)
    (hdeg : P.natDegree < (s + 1) * (n + 1))
    (hzero : ∀ k ∈ Finset.range (n + 1), P.eval (-(k : ℚ)) = 0)
    (t : ℝ) (ht : ∀ k ∈ Finset.range (n + 1), t + (k : ℝ) ≠ 0) :
    (P.map (Rat.castHom ℝ)).eval t / (∏ j ∈ Finset.range (n + 1), (t + (j : ℝ)) ^ (s + 1)) =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 s,
        (pfA P s n i k : ℝ) / (t + (k : ℝ)) ^ i := by
  have hpoly := congrArg (fun R : Polynomial ℚ => (R.map (Rat.castHom ℝ)).eval t)
    (pf_poly_eq P s n hdeg)
  rw [hpoly, Polynomial.map_sum, poly_eval_finset_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have htk : t + (k : ℝ) ≠ 0 := ht k hk
  have hDk_eval : ((pfD s n k).map (Rat.castHom ℝ)).eval t =
      ∏ j ∈ (Finset.range (n + 1)).erase k, (t + (j : ℝ)) ^ (s + 1) := by
    unfold pfD
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl (fun j _ => by simp)
  have hprod_split : (∏ j ∈ Finset.range (n + 1), (t + (j : ℝ)) ^ (s + 1)) =
      (t + (k : ℝ)) ^ (s + 1) * ((pfD s n k).map (Rat.castHom ℝ)).eval t := by
    rw [hDk_eval]
    exact (Finset.mul_prod_erase (Finset.range (n + 1)) (fun j => (t + (j : ℝ)) ^ (s + 1)) hk).symm
  have hDk_ne : ((pfD s n k).map (Rat.castHom ℝ)).eval t ≠ 0 := by
    rw [hDk_eval, Finset.prod_ne_zero_iff]
    intro j hj
    exact pow_ne_zero (s + 1) (ht j (Finset.mem_erase.mp hj).2)
  rw [Polynomial.map_mul, Polynomial.eval_mul, hprod_split, mul_div_mul_right _ _ hDk_ne,
    Polynomial.map_sum, poly_eval_finset_sum, Finset.sum_div]
  have htop : pfA P s n (s + 1) k = 0 := pf_eval_zero_top P s n k hdeg hk (hzero k hk)
  have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Rat.coe_castHom, Rat.cast_natCast,
    htop, Rat.cast_zero, zero_mul, zero_div, zero_add]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_Icc] at hi
  have hpow : (t + (k : ℝ)) ^ (s + 1) = (t + (k : ℝ)) ^ i * (t + (k : ℝ)) ^ (s + 1 - i) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, mul_div_mul_right _ _ (pow_ne_zero _ htk)]

lemma pf_sum_one_eq_zero (P : Polynomial ℚ) (s n : ℕ)
    (hdeg : P.natDegree + 2 ≤ (s + 1) * (n + 1)) :
    ∑ k ∈ Finset.range (n + 1), pfA P s n 1 k = 0 := by
  set N := (s + 1) * (n + 1) - 1
  have hN_eq : N = s + (s + 1) * n := by
    dsimp only [N]
    have hmul : (s + 1) * (n + 1) = s + (s + 1) * n + 1 := by ring
    omega
  have hdeg_lt : P.natDegree < (s + 1) * (n + 1) := by omega
  have hpoly := congrArg (fun R : Polynomial ℚ => R.coeff N) (pf_poly_eq P s n hdeg_lt)
  have hP0 : P.coeff N = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hP0, poly_coeff_finset_sum] at hpoly
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((∑ i ∈ Finset.Icc 1 (s + 1),
        Polynomial.C (pfA P s n i k) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s + 1 - i)) *
        pfD s n k).coeff N = pfA P s n 1 k := by
    intro k hk
    rw [Finset.sum_mul, poly_coeff_finset_sum, Finset.sum_eq_single 1]
    · have hmon : ((Polynomial.X + Polynomial.C (k : ℚ)) ^ s * pfD s n k).Monic :=
        ((Polynomial.monic_X_add_C (k : ℚ)).pow s).mul (pfD_monic s n k)
      have hdegM : ((Polynomial.X + Polynomial.C (k : ℚ)) ^ s * pfD s n k).natDegree = N := by
        rw [Polynomial.natDegree_mul (((Polynomial.monic_X_add_C (k : ℚ)).pow s).ne_zero)
          (pfD_monic s n k).ne_zero, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C,
          mul_one, pfD_natDegree s n k hk, hN_eq]
      have hsub : s + 1 - 1 = s := by omega
      rw [hsub, mul_assoc, Polynomial.coeff_C_mul, ← hdegM, hmon.coeff_natDegree, mul_one]
    · intro i hi hi1
      rw [Finset.mem_Icc] at hi
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      refine lt_of_le_of_lt (Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ _) _) ?_
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one,
        pfD_natDegree s n k hk, hN_eq]
      omega
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  rw [Finset.sum_congr rfl hterm] at hpoly
  exact hpoly.symm

lemma pf_symm (P : Polynomial ℚ) (s n : ℕ) (hs_odd : Odd s)
    (hdeg : P.natDegree < (s + 1) * (n + 1))
    (hsymm : P.comp (-Polynomial.X - Polynomial.C (n : ℚ)) = -P) :
    ∀ k ∈ Finset.range (n + 1), ∀ i ∈ Finset.Icc 1 (s + 1),
      (-1 : ℚ) ^ i * pfA P s n i k = -pfA P s n i (n - k) := by
  have heven : Even (s + 1) := hs_odd.add_one
  have hD_comp : ∀ k ∈ Finset.range (n + 1),
      (pfD s n k).comp (-Polynomial.X - Polynomial.C (n : ℚ)) = pfD s n (n - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    unfold pfD
    rw [Polynomial.prod_comp]
    refine Finset.prod_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase, Finset.mem_range] at hj ⊢
      omega
    · intro j1 hj1 j2 hj2 h
      rw [Finset.mem_erase, Finset.mem_range] at hj1 hj2
      omega
    · intro j hj
      rw [Finset.mem_erase, Finset.mem_range] at hj
      refine ⟨n - j, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_erase, Finset.mem_range] at hj
      rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hsub : -Polynomial.X - Polynomial.C (n : ℚ) + Polynomial.C (j : ℚ) =
          -(Polynomial.X + Polynomial.C ((n - j : ℕ) : ℚ)) := by
        rw [Nat.cast_sub (by omega : j ≤ n), map_sub]; ring
      rw [hsub, heven.neg_pow]
  have hpoly := congrArg (fun R : Polynomial ℚ => R.comp (-Polynomial.X - Polynomial.C (n : ℚ)))
    (pf_poly_eq P s n hdeg)
  rw [hsymm, Polynomial.sum_comp] at hpoly
  have hneg_eq : P = ∑ k ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.Icc 1 (s + 1),
        Polynomial.C (-((-1 : ℚ) ^ i * pfA P s n i (n - k))) *
          (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s + 1 - i)) *
      pfD s n k := by
    have h1 := congrArg Neg.neg hpoly
    rw [neg_neg] at h1
    refine h1.trans ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; rw [Finset.mem_range] at hk1 hk2; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Polynomial.mul_comp, hD_comp k (Finset.mem_range.mpr hk), ← neg_mul,
        Polynomial.sum_comp, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_Icc] at hi
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      have hsub : -Polynomial.X - Polynomial.C (n : ℚ) + Polynomial.C (k : ℚ) =
          (-1 : Polynomial ℚ) * (Polynomial.X + Polynomial.C ((n - k : ℕ) : ℚ)) := by
        rw [Nat.cast_sub (by omega : k ≤ n), map_sub]; ring
      rw [hsub, mul_pow]
      have hsign : (-1 : Polynomial ℚ) ^ (s + 1 - i) = Polynomial.C ((-1 : ℚ) ^ i) := by
        have h1' : (-1 : Polynomial ℚ) = Polynomial.C (-1 : ℚ) := by simp
        rw [h1', ← map_pow]
        congr 1
        obtain ⟨m, hm⟩ := heven
        have hpow_eq : (-1 : ℚ) ^ (s + 1 - i) * (-1 : ℚ) ^ i = 1 := by
          rw [← pow_add, Nat.sub_add_cancel hi.2, hm, ← two_mul, pow_mul]
          norm_num
        have hsq : (-1 : ℚ) ^ i * (-1 : ℚ) ^ i = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        linear_combination (-1 : ℚ) ^ i * hpow_eq - (-1 : ℚ) ^ (s + 1 - i) * hsq
      have hsubk : n - (n - k) = k := Nat.sub_sub_self (by omega : k ≤ n)
      rw [hsign, hsubk, map_neg, map_mul]
      ring
  have huniq := pf_unique s n (pfA P s n) (fun i k => -((-1 : ℚ) ^ i * pfA P s n i (n - k)))
    ((pf_poly_eq P s n hdeg).symm.trans hneg_eq)
  intro k hk i hi
  have hk' : n - k ∈ Finset.range (n + 1) := by rw [Finset.mem_range] at hk ⊢; omega
  have hval := huniq (n - k) hk' i hi
  rw [Nat.sub_sub_self (by rw [Finset.mem_range] at hk; omega)] at hval
  linear_combination hval

lemma sum_range_rev (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f (n - k) = ∑ k ∈ Finset.range (n + 1), f k := by
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  · intro k1 hk1 k2 hk2 h; rw [Finset.mem_range] at hk1 hk2; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

lemma pf_sum_even_eq_zero (P : Polynomial ℚ) (s n i : ℕ) (hs_odd : Odd s)
    (hdeg : P.natDegree < (s + 1) * (n + 1))
    (hsymm : P.comp (-Polynomial.X - Polynomial.C (n : ℚ)) = -P)
    (hi : i ∈ Finset.Icc 1 (s + 1)) (hieven : Even i) :
    ∑ k ∈ Finset.range (n + 1), pfA P s n i k = 0 := by
  have hsym := pf_symm P s n hs_odd hdeg hsymm
  have hS : (∑ k ∈ Finset.range (n + 1), pfA P s n i k) =
      -(∑ k ∈ Finset.range (n + 1), pfA P s n i k) := by
    calc ∑ k ∈ Finset.range (n + 1), pfA P s n i k
        = ∑ k ∈ Finset.range (n + 1), -pfA P s n i (n - k) := by
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have h := hsym k hk i hi
            rw [hieven.neg_one_pow, one_mul] at h
            exact h
      _ = -(∑ k ∈ Finset.range (n + 1), pfA P s n i (n - k)) := by rw [Finset.sum_neg_distrib]
      _ = -(∑ k ∈ Finset.range (n + 1), pfA P s n i k) := by rw [sum_range_rev (pfA P s n i) n]
  linarith

/- Auxiliary function definitions: F_poly, F_tilde, P_num, D_den, R_rat, R_real -/

noncomputable def F_poly (q_r p_r n : ℕ) (θ : ℚ) : Polynomial ℚ :=
  let Wn := (2 * p_r + q_r) * (n / q_r)
  let rn := p_r * (n / q_r)
  let b := θ.den
  let facDen : ℚ := (Nat.factorial (n / q_r) : ℚ) ^ (2 * p_r + q_r)
  let pProd : ℚ := ∏ p ∈ b.primeFactors, (p : ℚ) ^ (Wn / (p - 1))
  Polynomial.C (pProd / facDen * (b : ℚ) ^ Wn) *
    ∏ j ∈ Finset.range Wn,
      (Polynomial.X - Polynomial.C (rn : ℚ) + Polynomial.C (j : ℚ) + Polynomial.C θ)

noncomputable def F_tilde (q_r p_r n : ℕ) (θ : ℚ) : Polynomial ℚ :=
  if θ = 1 then
    (Polynomial.X - Polynomial.C ((p_r * (n / q_r) : ℕ) : ℚ)) * F_poly q_r p_r n θ
  else
    F_poly q_r p_r n θ

noncomputable def P_num (F : Finset ℚ) (q_r p_r s n : ℕ) : Polynomial ℚ :=
  Polynomial.C ((Nat.factorial n : ℚ) ^ (s + 1)) * ∏ θ ∈ F, F_tilde q_r p_r n θ

noncomputable def R_rat (F : Finset ℚ) (q_r p_r s n : ℕ) (t : ℚ) : ℚ :=
  (P_num F q_r p_r s n).eval t /
    ∏ j ∈ Finset.range (n + 1), (t + (j : ℚ)) ^ (s + 1)

noncomputable def R_real (F : Finset ℚ) (q_r p_r s n : ℕ) (t : ℝ) : ℝ :=
  ((P_num F q_r p_r s n).map (Rat.castHom ℝ)).eval t /
    ∏ j ∈ Finset.range (n + 1), (t + (j : ℝ)) ^ (s + 1)

lemma F_poly_natDegree_le (q_r p_r n : ℕ) (θ : ℚ) :
    (F_poly q_r p_r n θ).natDegree ≤ (2 * p_r + q_r) * (n / q_r) := by
  unfold F_poly
  dsimp only
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have h1 : ∀ j ∈ Finset.range ((2 * p_r + q_r) * (n / q_r)),
      (Polynomial.X - Polynomial.C ((p_r * (n / q_r) : ℕ) : ℚ) +
        Polynomial.C (j : ℚ) + Polynomial.C θ).natDegree ≤ 1 := by
    intro j _
    have heq : Polynomial.X - Polynomial.C ((p_r * (n / q_r) : ℕ) : ℚ) +
        Polynomial.C (j : ℚ) + Polynomial.C θ =
        Polynomial.X + Polynomial.C (-((p_r * (n / q_r) : ℕ) : ℚ) + (j : ℚ) + θ) := by
      simp only [map_add, map_neg]; ring
    rw [heq, Polynomial.natDegree_X_add_C]
  exact le_trans (Finset.sum_le_sum h1) (by simp)

lemma F_tilde_natDegree_le (q_r p_r n : ℕ) (θ : ℚ) :
    (F_tilde q_r p_r n θ).natDegree ≤
      (2 * p_r + q_r) * (n / q_r) + (if θ = 1 then 1 else 0) := by
  unfold F_tilde
  split_ifs with h
  · refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_X_sub_C]
    linarith [F_poly_natDegree_le q_r p_r n θ]
  · simpa using F_poly_natDegree_le q_r p_r n θ

lemma P_num_natDegree_le (F : Finset ℚ) (hF : GoodZeroSet F) (q_r p_r s n : ℕ) :
    (P_num F q_r p_r s n).natDegree ≤ 1 + (2 * p_r + q_r) * (n / q_r) * F.card := by
  unfold P_num
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun θ _ => F_tilde_natDegree_le q_r p_r n θ)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_eq']
  simp [hF.one_mem, Nat.mul_comm, Nat.add_comm]

lemma P_num_eval_neg_nat {F : Finset ℚ} (hF : GoodZeroSet F) {q_r p_r s n : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n)
    {k : ℕ} (hk : k ∈ Finset.range (n + 1)) :
    (P_num F q_r p_r s n).eval (-(k : ℚ)) = 0 := by
  have ⟨hq_dvd, _, _, hrn2, _, _⟩ := P_step_F_dvd_props hq hp hn1 hdvd
  rw [Finset.mem_range] at hk
  set rn := p_r * (n / q_r)
  set Wn := (2 * p_r + q_r) * (n / q_r)
  have hWn_eq : Wn = 2 * rn + n := by
    have hqn : q_r * (n / q_r) = n := Nat.mul_div_cancel' hq_dvd
    dsimp only [Wn, rn]; nlinarith
  unfold P_num
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hF.one_mem ?_)
  unfold F_tilde F_poly
  simp only [↓reduceIte, Polynomial.eval_mul, Polynomial.eval_prod]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  have hj_mem : rn + k - 1 ∈ Finset.range Wn := by
    rw [Finset.mem_range]; omega
  refine Finset.prod_eq_zero hj_mem ?_
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hcast : ((rn + k - 1 : ℕ) : ℚ) = (rn : ℚ) + (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ rn + k), Nat.cast_add, Nat.cast_one]
  rw [hcast]
  ring

lemma P_num_eval_sprang_zero {F : Finset ℚ} (hF : GoodZeroSet F) {q_r p_r s n : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n)
    {θ : ℚ} (hθ : θ ∈ F) (hθ1 : θ ≠ 1) {k l : ℕ} (hlk : l ≤ k) (hkn : k ≤ n) :
    (P_num F q_r p_r s n).eval ((l : ℚ) - (k : ℚ) + θ) = 0 := by
  have ⟨hq_dvd, _, _, hrn2, _, _⟩ := P_step_F_dvd_props hq hp hn1 hdvd
  set rn := p_r * (n / q_r)
  set Wn := (2 * p_r + q_r) * (n / q_r)
  have hWn_eq : Wn = 2 * rn + n := by
    have hqn : q_r * (n / q_r) = n := Nat.mul_div_cancel' hq_dvd
    dsimp only [Wn, rn]; nlinarith
  have h1m : 1 - θ ∈ F := hF.symm θ hθ hθ1
  have h1m_ne : 1 - θ ≠ 1 := by
    intro h
    have hθ0 : θ = 0 := by linarith
    linarith [hF.pos θ hθ]
  unfold P_num
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero h1m ?_)
  unfold F_tilde F_poly
  simp only [h1m_ne, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_prod]
  refine mul_eq_zero_of_right _ ?_
  have hj_mem : rn + k - l - 1 ∈ Finset.range Wn := by
    rw [Finset.mem_range]; omega
  refine Finset.prod_eq_zero hj_mem ?_
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hcast : ((rn + k - l - 1 : ℕ) : ℚ) = (rn : ℚ) + (k : ℚ) - (l : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ rn + k - l), Nat.cast_sub (by omega : l ≤ rn + k),
      Nat.cast_add, Nat.cast_one]
  rw [hcast]
  ring

lemma P_num_eval_pos_zero {F : Finset ℚ} (hF : GoodZeroSet F) {q_r p_r s n : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n)
    {θ : ℚ} (hθ : θ ∈ F) {m : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < p_r * (n / q_r)) :
    (P_num F q_r p_r s n).eval ((m : ℚ) + θ) = 0 := by
  have ⟨hq_dvd, _, _, hrn2, _, _⟩ := P_step_F_dvd_props hq hp hn1 hdvd
  set rn := p_r * (n / q_r)
  set Wn := (2 * p_r + q_r) * (n / q_r)
  have hWn_eq : Wn = 2 * rn + n := by
    have hqn : q_r * (n / q_r) = n := Nat.mul_div_cancel' hq_dvd
    dsimp only [Wn, rn]; nlinarith
  unfold P_num
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  by_cases hθ1 : θ = 1
  · subst hθ1
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hF.one_mem ?_)
    unfold F_tilde F_poly
    simp only [↓reduceIte, Polynomial.eval_mul, Polynomial.eval_prod]
    by_cases htop : m + 1 = rn
    · refine mul_eq_zero_of_left ?_ _
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have : (m : ℚ) + 1 = (rn : ℚ) := by exact_mod_cast htop
      linarith
    · refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
      have hj_mem : rn - m - 2 ∈ Finset.range Wn := by
        rw [Finset.mem_range]; omega
      refine Finset.prod_eq_zero hj_mem ?_
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hcast : ((rn - m - 2 : ℕ) : ℚ) = (rn : ℚ) - (m : ℚ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ rn - m), Nat.cast_sub (by omega : m ≤ rn)]
        norm_num
      rw [hcast]; ring
  · have h1m : 1 - θ ∈ F := hF.symm θ hθ hθ1
    have h1m_ne : 1 - θ ≠ 1 := by
      intro h; linarith [hF.pos θ hθ]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero h1m ?_)
    unfold F_tilde F_poly
    simp only [h1m_ne, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_prod]
    refine mul_eq_zero_of_right _ ?_
    have hj_mem : rn - m - 1 ∈ Finset.range Wn := by
      rw [Finset.mem_range]; omega
    refine Finset.prod_eq_zero hj_mem ?_
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hcast : ((rn - m - 1 : ℕ) : ℚ) = (rn : ℚ) - (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ rn - m), Nat.cast_sub (by omega : m ≤ rn), Nat.cast_one]
    rw [hcast]; ring

lemma rat_den_dvd_of_mul_eq_int {q : ℚ} {m : ℕ} {z : ℤ} (h : (m : ℚ) * q = (z : ℚ)) :
    q.den ∣ m := by
  have hmul_den : (q.den : ℚ) * q = (q.num : ℚ) := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [← hq]
      _ = (q.num : ℚ) := mul_div_cancel₀ _ hden_ne
  have hmul_q : (m : ℚ) * (q.num : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    calc (m : ℚ) * (q.num : ℚ) = (m : ℚ) * ((q.den : ℚ) * q) := by rw [hmul_den]
      _ = (q.den : ℚ) * ((m : ℚ) * q) := by ring
      _ = (q.den : ℚ) * (z : ℚ) := by rw [h]
      _ = (z : ℚ) * (q.den : ℚ) := by ring
  have hmul_z : (m : ℤ) * q.num = z * (q.den : ℤ) := by exact_mod_cast hmul_q
  have hdvd_z : (q.den : ℤ) ∣ (m : ℤ) * q.num := ⟨z, by linarith⟩
  have hdvd_n : q.den ∣ m * q.num.natAbs := by
    have h1 := Int.natCast_dvd.mp hdvd_z
    simpa [Int.natAbs_mul] using h1
  exact q.reduced.symm.dvd_of_dvd_mul_right hdvd_n

lemma rat_den_one_sub {θ : ℚ} (_hpos : 0 < θ) (_hlt : θ < 1) : (1 - θ).den = θ.den := by
  have hmul1 : (θ.den : ℚ) * θ = (θ.num : ℚ) := by
    have hne : (θ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr θ.den_ne_zero
    calc (θ.den : ℚ) * θ = (θ.den : ℚ) * ((θ.num : ℚ) / (θ.den : ℚ)) := by rw [Rat.num_div_den]
      _ = (θ.num : ℚ) := mul_div_cancel₀ _ hne
  have h1 : (θ.den : ℚ) * (1 - θ) = (((θ.den : ℤ) - θ.num : ℤ) : ℚ) := by
    push_cast; linear_combination -hmul1
  have hmul2 : ((1 - θ).den : ℚ) * (1 - θ) = ((1 - θ).num : ℚ) := by
    have hne : ((1 - θ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (1 - θ).den_ne_zero
    calc ((1 - θ).den : ℚ) * (1 - θ) = ((1 - θ).den : ℚ) * (((1 - θ).num : ℚ) / ((1 - θ).den : ℚ)) := by
          rw [Rat.num_div_den]
      _ = ((1 - θ).num : ℚ) := mul_div_cancel₀ _ hne
  have h2 : ((1 - θ).den : ℚ) * θ = ((((1 - θ).den : ℤ) - (1 - θ).num : ℤ) : ℚ) := by
    push_cast; linear_combination -hmul2
  exact Nat.dvd_antisymm (rat_den_dvd_of_mul_eq_int h1) (rat_den_dvd_of_mul_eq_int h2)

lemma P_num_symm {F : Finset ℚ} (hF : GoodZeroSet F) {q_r p_r s n : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n) :
    (P_num F q_r p_r s n).comp (-Polynomial.X - Polynomial.C (n : ℚ)) =
      -(P_num F q_r p_r s n) := by
  have ⟨hq_dvd, _, _, _, hWn_even, _⟩ := P_step_F_dvd_props hq hp hn1 hdvd
  set rn := p_r * (n / q_r)
  set Wn := (2 * p_r + q_r) * (n / q_r)
  have hWn_eq : Wn = 2 * rn + n := by
    have hqn : q_r * (n / q_r) = n := Nat.mul_div_cancel' hq_dvd
    dsimp only [Wn, rn]; nlinarith
  have hF_poly_comp : ∀ θ : ℚ, (0 < θ) → (θ < 1) →
      (F_poly q_r p_r n θ).comp (-Polynomial.X - Polynomial.C (n : ℚ)) =
        F_poly q_r p_r n (1 - θ) := by
    intro θ hpos hlt
    unfold F_poly
    dsimp only
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp, rat_den_one_sub hpos hlt]
    congr 1
    have hbij : (∏ j ∈ Finset.range Wn,
        (Polynomial.X - Polynomial.C (rn : ℚ) + Polynomial.C (j : ℚ) + Polynomial.C θ).comp
          (-Polynomial.X - Polynomial.C (n : ℚ))) =
        ∏ j ∈ Finset.range Wn,
          (-(Polynomial.X - Polynomial.C (rn : ℚ) + Polynomial.C (j : ℚ) + Polynomial.C (1 - θ))) := by
      refine Finset.prod_bij (fun j _ => Wn - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 h; rw [Finset.mem_range] at hj1 hj2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨Wn - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
        have hcast : ((Wn - 1 - j : ℕ) : ℚ) = 2 * (rn : ℚ) + (n : ℚ) - 1 - (j : ℚ) := by
          rw [Nat.cast_sub (by omega : j ≤ Wn - 1), Nat.cast_sub (by omega : 1 ≤ Wn), hWn_eq]
          push_cast; ring
        rw [hcast]
        simp only [map_sub, map_add, map_mul, map_ofNat, map_one]
        ring
    rw [hbij, Finset.prod_neg, Finset.card_range, hWn_even.neg_one_pow, one_mul]
  have hF_one_comp :
      (F_tilde q_r p_r n 1).comp (-Polynomial.X - Polynomial.C (n : ℚ)) =
        -(F_tilde q_r p_r n 1) := by
    unfold F_tilde F_poly
    simp only [↓reduceIte]
    rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
    have hfac : ∀ j ∈ Finset.range Wn,
        (Polynomial.X - Polynomial.C (rn : ℚ) + Polynomial.C (j : ℚ) + Polynomial.C (1 : ℚ)) =
        Polynomial.X - Polynomial.C (rn : ℚ) + Polynomial.C ((j + 1 : ℕ) : ℚ) := by
      intro j _
      rw [Nat.cast_add, Nat.cast_one, map_add, add_assoc]
    have hprod_all : (Polynomial.X - Polynomial.C (rn : ℚ)) *
        ∏ j ∈ Finset.range Wn,
          (Polynomial.X - Polynomial.C (rn : ℚ) + Polynomial.C (j : ℚ) + Polynomial.C (1 : ℚ)) =
        ∏ j ∈ Finset.range (Wn + 1),
          (Polynomial.X - Polynomial.C (rn : ℚ) + Polynomial.C (j : ℚ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, map_zero, add_zero, mul_comm]
      congr 1
      exact Finset.prod_congr rfl hfac
    have hcomp_all :
        ((Polynomial.X - Polynomial.C (rn : ℚ)) *
          ∏ j ∈ Finset.range Wn,
            (Polynomial.X - Polynomial.C (rn : ℚ) + Polynomial.C (j : ℚ) + Polynomial.C (1 : ℚ))).comp
          (-Polynomial.X - Polynomial.C (n : ℚ)) =
        -((Polynomial.X - Polynomial.C (rn : ℚ)) *
          ∏ j ∈ Finset.range Wn,
            (Polynomial.X - Polynomial.C (rn : ℚ) + Polynomial.C (j : ℚ) + Polynomial.C (1 : ℚ))) := by
      rw [hprod_all, Polynomial.prod_comp]
      have hbij : (∏ j ∈ Finset.range (Wn + 1),
          (Polynomial.X - Polynomial.C (rn : ℚ) + Polynomial.C (j : ℚ)).comp
            (-Polynomial.X - Polynomial.C (n : ℚ))) =
          ∏ j ∈ Finset.range (Wn + 1),
            (-(Polynomial.X - Polynomial.C (rn : ℚ) + Polynomial.C (j : ℚ))) := by
        refine Finset.prod_bij (fun j _ => Wn - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 h; rw [Finset.mem_range] at hj1 hj2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨Wn - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          rw [Finset.mem_range] at hj
          simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
          have hcast : ((Wn - j : ℕ) : ℚ) = 2 * (rn : ℚ) + (n : ℚ) - (j : ℚ) := by
            rw [Nat.cast_sub (by omega : j ≤ Wn), hWn_eq]; push_cast; ring
          rw [hcast]
          simp only [map_sub, map_add, map_mul, map_ofNat]
          ring
      rw [hbij, Finset.prod_neg, Finset.card_range, pow_succ, hWn_even.neg_one_pow]
      ring
    rw [Polynomial.mul_comp, Polynomial.prod_comp] at hcomp_all
    linear_combination
      Polynomial.C ((∏ p ∈ (1 : ℚ).den.primeFactors, (p : ℚ) ^ (Wn / (p - 1))) /
        (Nat.factorial (n / q_r) : ℚ) ^ (2 * p_r + q_r) * ((1 : ℚ).den : ℚ) ^ Wn) * hcomp_all
  unfold P_num
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
  rw [← Finset.mul_prod_erase F _ hF.one_mem, ← Finset.mul_prod_erase F _ hF.one_mem]
  rw [hF_one_comp]
  have hrest : (∏ θ ∈ F.erase 1, (F_tilde q_r p_r n θ).comp (-Polynomial.X - Polynomial.C (n : ℚ))) =
      ∏ θ ∈ F.erase 1, F_tilde q_r p_r n θ := by
    refine Finset.prod_bij (fun θ _ => 1 - θ) ?_ ?_ ?_ ?_
    · intro θ hθ
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp hθ
      refine Finset.mem_erase.mpr ⟨?_, hF.symm θ hmem hne⟩
      intro h; linarith [hF.pos θ hmem]
    · intro θ1 _ θ2 _ h; linarith
    · intro θ hθ
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp hθ
      refine ⟨1 - θ, Finset.mem_erase.mpr ⟨by intro h; linarith [hF.pos θ hmem],
        hF.symm θ hmem hne⟩, by ring⟩
    · intro θ hθ
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp hθ
      have hlt : θ < 1 := lt_of_le_of_ne (hF.le_one θ hmem) hne
      have hpos : 0 < θ := hF.pos θ hmem
      have h1mne : 1 - θ ≠ 1 := by intro h; linarith
      unfold F_tilde
      simp only [hne, h1mne, ↓reduceIte]
      exact hF_poly_comp θ hpos hlt
  rw [hrest]
  ring

lemma R_real_eval_formula {F : Finset ℚ} (hF : GoodZeroSet F) (q_r p_r s n : ℕ) (t : ℝ) :
    let Wn := (2 * p_r + q_r) * (n / q_r)
    let rn := p_r * (n / q_r)
    R_real F q_r p_r s n t =
      (∏ θ ∈ F, (θ.den : ℝ) ^ Wn) *
      (∏ θ ∈ F, ∏ p ∈ θ.den.primeFactors, (p : ℝ) ^ (Wn / (p - 1))) *
      ((Nat.factorial n : ℝ) ^ (s + 1) /
        ((Nat.factorial (n / q_r) : ℝ) ^ ((2 * p_r + q_r) * F.card))) *
      ((t - (rn : ℝ)) *
        ∏ θ ∈ F, ∏ j ∈ Finset.range Wn, (t - (rn : ℝ) + (j : ℝ) + (θ : ℝ))) /
      (∏ j ∈ Finset.range (n + 1), (t + (j : ℝ)) ^ (s + 1)) := by
  dsimp only
  set Wn := (2 * p_r + q_r) * (n / q_r)
  set rn := p_r * (n / q_r)
  unfold R_real P_num
  congr 1
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have h1 : (∏ θ ∈ F, ((F_tilde q_r p_r n θ).map (Rat.castHom ℝ)).eval t) =
      (t - (rn : ℝ)) * ∏ θ ∈ F, ((F_poly q_r p_r n θ).map (Rat.castHom ℝ)).eval t := by
    rw [← Finset.mul_prod_erase F _ hF.one_mem, ← Finset.mul_prod_erase F _ hF.one_mem]
    have hone : ((F_tilde q_r p_r n 1).map (Rat.castHom ℝ)).eval t =
        (t - (rn : ℝ)) * ((F_poly q_r p_r n 1).map (Rat.castHom ℝ)).eval t := by
      unfold F_tilde; simp [rn]
    have hrest : (∏ θ ∈ F.erase 1, ((F_tilde q_r p_r n θ).map (Rat.castHom ℝ)).eval t) =
        ∏ θ ∈ F.erase 1, ((F_poly q_r p_r n θ).map (Rat.castHom ℝ)).eval t := by
      refine Finset.prod_congr rfl (fun θ hθ => ?_)
      have hne := (Finset.mem_erase.mp hθ).1
      unfold F_tilde; simp [hne]
    rw [hone, hrest]; ring
  rw [h1]
  have hpoly_eval : ∀ θ ∈ F, ((F_poly q_r p_r n θ).map (Rat.castHom ℝ)).eval t =
      ((∏ p ∈ θ.den.primeFactors, (p : ℝ) ^ (Wn / (p - 1))) /
        ((Nat.factorial (n / q_r) : ℝ) ^ (2 * p_r + q_r)) * (θ.den : ℝ) ^ Wn) *
      ∏ j ∈ Finset.range Wn, (t - (rn : ℝ) + (j : ℝ) + (θ : ℝ)) := by
    intro θ _
    unfold F_poly
    dsimp only
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1
    · simp [Wn]
    · refine Finset.prod_congr rfl (fun j _ => by simp [rn])
  rw [Finset.prod_congr rfl hpoly_eval, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_div_distrib, Finset.prod_const, ← pow_mul]
  have hcast : ((Rat.castHom ℝ) ((Nat.factorial n : ℚ) ^ (s + 1))) =
      (Nat.factorial n : ℝ) ^ (s + 1) := by simp
  rw [hcast]
  ring

/- Hurwitz zeta values and LemmaLin -/

noncomputable def hurwitzZeta (i : ℕ) (α : ℝ) : ℝ :=
  ∑' m : ℕ, (((m : ℝ) + α) ^ i)⁻¹

lemma summable_hurwitzZeta (i : ℕ) (hi : 2 ≤ i) (α : ℝ) (hα : 0 < α) :
    Summable (fun m : ℕ => (((m : ℝ) + α) ^ i)⁻¹) := by
  have hbase : Summable (fun m : ℕ => (((m : ℝ) + 1) ^ i)⁻¹) := by
    have hk : (1 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 1 < i)
    have h0 := Real.summable_nat_rpow_inv.mpr hk
    have h1 := h0.comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ, Real.rpow_natCast] using h1
  have hdom : Summable (fun m : ℕ => (max 1 α⁻¹) ^ i * (((m : ℝ) + 1) ^ i)⁻¹) :=
    hbase.mul_left _
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hdom
  have h1 : (m : ℝ) + 1 ≤ max 1 α⁻¹ * ((m : ℝ) + α) := by
    have hge1 : 1 ≤ max 1 α⁻¹ := le_max_left _ _
    have hgea : α⁻¹ ≤ max 1 α⁻¹ := le_max_right _ _
    have hmul1 : (m : ℝ) ≤ max 1 α⁻¹ * (m : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg m) hge1
    have hmul2 : 1 ≤ max 1 α⁻¹ * α := by
      calc (1 : ℝ) = α⁻¹ * α := (inv_mul_cancel₀ (ne_of_gt hα)).symm
        _ ≤ max 1 α⁻¹ * α := mul_le_mul_of_nonneg_right hgea (le_of_lt hα)
    linarith
  have hpow : ((m : ℝ) + 1) ^ i ≤ (max 1 α⁻¹) ^ i * ((m : ℝ) + α) ^ i := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 i
  have hpos1 : 0 < ((m : ℝ) + α) ^ i := by positivity
  have hpos2 : 0 < ((m : ℝ) + 1) ^ i := by positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hpos1 hpos2]
  linarith

lemma hurwitzZeta_sum_div (i : ℕ) (hi : 2 ≤ i) (b : ℕ) (hb : 1 ≤ b) :
    ∑ k ∈ Finset.Icc 1 b, hurwitzZeta i ((k : ℝ) / (b : ℝ)) =
      (b : ℝ) ^ i * ∑' m : ℕ, (((m : ℝ) + 1) ^ i)⁻¹ := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hterm : ∀ k ∈ Finset.Icc 1 b,
      hurwitzZeta i ((k : ℝ) / (b : ℝ)) =
        (b : ℝ) ^ i * ∑' m : ℕ, ((((m * b + (k - 1) : ℕ) : ℝ) + 1) ^ i)⁻¹ := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    unfold hurwitzZeta
    rw [← tsum_mul_left]
    congr 1; ext m
    have hcast : (((m * b + (k - 1) : ℕ) : ℝ) + 1) = (m : ℝ) * (b : ℝ) + (k : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one]; ring
    rw [hcast]
    have heq : (m : ℝ) + (k : ℝ) / (b : ℝ) = ((m : ℝ) * (b : ℝ) + (k : ℝ)) / (b : ℝ) := by
      field_simp [ne_of_gt hb_pos]
    rw [heq, div_pow, inv_div, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hsum_all : Summable (fun N : ℕ => (((N : ℝ) + 1) ^ i)⁻¹) := by
    have hk : (1 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 1 < i)
    have h0 := (Real.summable_nat_rpow_inv.mpr hk).comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ, Real.rpow_natCast] using h0
  let e : Fin b × ℕ ≃ ℕ :=
    { toFun := fun p => p.2 * b + p.1.val
      invFun := fun N => (⟨N % b, Nat.mod_lt N (by omega)⟩, N / b)
      left_inv := fun ⟨⟨r, hr⟩, m⟩ => by
        ext
        · dsimp only
          rw [Nat.mul_comm m b, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        · dsimp only
          rw [Nat.mul_comm m b, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hr, add_zero]
      right_inv := fun N => by
        dsimp only
        rw [Nat.mul_comm, Nat.div_add_mod] }
  have hreindex : (∑' N : ℕ, (((N : ℝ) + 1) ^ i)⁻¹) =
      ∑' p : Fin b × ℕ, ((((e p : ℕ) : ℝ) + 1) ^ i)⁻¹ :=
    (e.tsum_eq (fun N : ℕ => (((N : ℝ) + 1) ^ i)⁻¹)).symm
  rw [hreindex]
  have hsum_prod : Summable (fun p : Fin b × ℕ => ((((e p : ℕ) : ℝ) + 1) ^ i)⁻¹) :=
    hsum_all.comp_injective e.injective
  have hsum_fiber : ∀ r : Fin b, Summable (fun m : ℕ => ((((e (r, m) : ℕ) : ℝ) + 1) ^ i)⁻¹) :=
    fun r => hsum_prod.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  rw [hsum_prod.tsum_prod' hsum_fiber, tsum_fintype]
  rw [← Finset.sum_coe_sort (Finset.Icc 1 b)
    (fun k => ∑' m : ℕ, ((((m * b + (k - 1) : ℕ) : ℝ) + 1) ^ i)⁻¹)]
  refine (Fintype.sum_equiv (Equiv.ofBijective
    (fun k : Finset.Icc 1 b => (⟨k.val - 1, by
      have hk := Finset.mem_Icc.mp k.2; omega⟩ : Fin b))
    ⟨fun k1 k2 h => by
        ext
        have h1 := Finset.mem_Icc.mp k1.2
        have h2 := Finset.mem_Icc.mp k2.2
        have hv : k1.val - 1 = k2.val - 1 := congrArg Fin.val h
        omega,
     fun ⟨r, hr⟩ => ⟨⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by ext; dsimp only; omega⟩⟩)
    _ _ (fun k => rfl))

noncomputable def r_ntheta (F : Finset ℚ) (q_r p_r s n : ℕ) (θ : ℚ) : ℝ :=
  ∑' m : ℕ, R_real F q_r p_r s n (((m + 1 : ℕ) : ℝ) + (θ : ℝ))

noncomputable def rho_i (F : Finset ℚ) (q_r p_r s n i : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), pfA (P_num F q_r p_r s n) s n i k

noncomputable def rho_0 (F : Finset ℚ) (q_r p_r s n : ℕ) (θ : ℚ) : ℚ :=
  - ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.Icc 1 s,
      pfA (P_num F q_r p_r s n) s n i k / ((l : ℚ) + θ) ^ i

lemma summable_R_real_shift {F : Finset ℚ} (hF : GoodZeroSet F) {q_r p_r s n : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n)
    (hdeg : 1 + (2 * p_r + q_r) * (n / q_r) * F.card + 2 ≤ (s + 1) * (n + 1))
    {θ : ℚ} (hθ : θ ∈ F) :
    Summable (fun m : ℕ => R_real F q_r p_r s n (((m + 1 : ℕ) : ℝ) + (θ : ℝ))) := by
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hF.pos θ hθ
  set P := P_num F q_r p_r s n
  have hP_deg2 : P.natDegree + 2 ≤ (s + 1) * (n + 1) :=
    le_trans (Nat.add_le_add_right (P_num_natDegree_le F hF q_r p_r s n) 2) hdeg
  have hP_deg : P.natDegree < (s + 1) * (n + 1) := by omega
  have hzero : ∀ k ∈ Finset.range (n + 1), P.eval (-(k : ℚ)) = 0 :=
    fun k hk => P_num_eval_neg_nat hF hq hp hn1 hdvd hk
  have hsum1 : ∑ k ∈ Finset.range (n + 1), (pfA P s n 1 k : ℝ) = 0 := by
    exact_mod_cast pf_sum_one_eq_zero P s n hP_deg2
  have hrew : ∀ m : ℕ, R_real F q_r p_r s n (((m + 1 : ℕ) : ℝ) + (θ : ℝ)) =
      (∑ k ∈ Finset.range (n + 1),
        (pfA P s n 1 k : ℝ) *
          ((((m + 1 + k : ℕ) : ℝ) + (θ : ℝ))⁻¹ - (((m + 1 : ℕ) : ℝ) + (θ : ℝ))⁻¹)) +
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 2 s,
        (pfA P s n i k : ℝ) / (((m + 1 + k : ℕ) : ℝ) + (θ : ℝ)) ^ i := by
    intro m
    have ht : ∀ k ∈ Finset.range (n + 1), (((m + 1 : ℕ) : ℝ) + (θ : ℝ)) + (k : ℝ) ≠ 0 := by
      intro k _; positivity
    unfold R_real
    rw [pf_eval_real P s n hP_deg hzero _ ht]
    have hsplit_i : ∀ k : ℕ, (∑ i ∈ Finset.Icc 1 s,
        (pfA P s n i k : ℝ) / ((((m + 1 : ℕ) : ℝ) + (θ : ℝ)) + (k : ℝ)) ^ i) =
        (pfA P s n 1 k : ℝ) * ((((m + 1 + k : ℕ) : ℝ) + (θ : ℝ))⁻¹) +
        ∑ i ∈ Finset.Icc 2 s, (pfA P s n i k : ℝ) / (((m + 1 + k : ℕ) : ℝ) + (θ : ℝ)) ^ i := by
      intro k
      have hcast : (((m + 1 : ℕ) : ℝ) + (θ : ℝ)) + (k : ℝ) = (((m + 1 + k : ℕ) : ℝ) + (θ : ℝ)) := by
        push_cast; ring
      simp_rw [hcast]
      by_cases hs1 : 1 ≤ s
      · have hIcc : Finset.Icc 1 s = insert 1 (Finset.Icc 2 s) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), pow_one, div_eq_mul_inv]
      · have hs0 : s = 0 := by omega
        subst hs0
        have ⟨hq_dvd, _, _, hrn2, _, _⟩ := P_step_F_dvd_props hq hp hn1 hdvd
        have hF1 : 1 ≤ F.card := Finset.card_pos.mpr ⟨1, hF.one_mem⟩
        have hqn : q_r * (n / q_r) = n := Nat.mul_div_cancel' hq_dvd
        have hWn_ge : n + 4 ≤ (2 * p_r + q_r) * (n / q_r) := by nlinarith
        have hmul_ge : n + 4 ≤ (2 * p_r + q_r) * (n / q_r) * F.card := by nlinarith
        omega
    simp_rw [hsplit_i, Finset.sum_add_distrib]
    congr 1
    have hzero_sub : (∑ k ∈ Finset.range (n + 1),
        (pfA P s n 1 k : ℝ) * (((m + 1 : ℕ) : ℝ) + (θ : ℝ))⁻¹) = 0 := by
      rw [← Finset.sum_mul, hsum1, zero_mul]
    rw [← sub_zero (∑ k ∈ Finset.range (n + 1), _), ← hzero_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  simp_rw [hrew]
  refine Summable.add ?_ ?_
  · refine summable_sum (fun k _ => ?_)
    have hbase : Summable (fun m : ℕ =>
        |((pfA P s n 1 k : ℝ) * (k : ℝ))| * (((m : ℝ) + 1) ^ 2)⁻¹) := by
      have h2 := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
        Nat.succ_injective
      have h2' : Summable (fun m : ℕ => (((m : ℝ) + 1) ^ 2)⁻¹) := by
        simpa [Function.comp_def, Nat.cast_succ, Real.rpow_natCast] using h2
      exact h2'.mul_left _
    refine Summable.of_norm_bounded hbase (fun m => ?_)
    have hpos1 : 0 < (((m + 1 + k : ℕ) : ℝ) + (θ : ℝ)) := by positivity
    have hpos2 : 0 < (((m + 1 : ℕ) : ℝ) + (θ : ℝ)) := by positivity
    have hdiff : ((((m + 1 + k : ℕ) : ℝ) + (θ : ℝ))⁻¹ - (((m + 1 : ℕ) : ℝ) + (θ : ℝ))⁻¹) =
        -(k : ℝ) / ((((m + 1 + k : ℕ) : ℝ) + (θ : ℝ)) * (((m + 1 : ℕ) : ℝ) + (θ : ℝ))) := by
      field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
      push_cast; ring
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_div, abs_neg,
      abs_of_pos (mul_pos hpos1 hpos2), mul_div_assoc', ← abs_mul, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [inv_le_inv₀ (mul_pos hpos1 hpos2) (by positivity)]
    have hge1 : (m : ℝ) + 1 ≤ (((m + 1 : ℕ) : ℝ) + (θ : ℝ)) := by push_cast; linarith
    have hge2 : (m : ℝ) + 1 ≤ (((m + 1 + k : ℕ) : ℝ) + (θ : ℝ)) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  · refine summable_sum (fun k _ => summable_sum (fun i hi => ?_))
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hsh := summable_hurwitzZeta i hi2 (((1 + k : ℕ) : ℝ) + (θ : ℝ)) (by positivity)
    have hmul := hsh.mul_left (pfA P s n i k : ℝ)
    refine hmul.congr (fun m => ?_)
    have hcast : (m : ℝ) + (((1 + k : ℕ) : ℝ) + (θ : ℝ)) = (((m + 1 + k : ℕ) : ℝ) + (θ : ℝ)) := by
      push_cast; ring
    rw [hcast, div_eq_mul_inv]

lemma tendsto_finset_sum_real {α : Type*} {s : Finset α} {f : α → ℕ → ℝ} {L : α → ℝ}
    (hf : ∀ x ∈ s, Filter.Tendsto (f x) Filter.atTop (nhds (L x))) :
    Filter.Tendsto (fun N => ∑ x ∈ s, f x N) Filter.atTop (nhds (∑ x ∈ s, L x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

lemma lemma_lin {F : Finset ℚ} (hF : GoodZeroSet F) {q_r p_r s n : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hs_odd : Odd s) (hs3 : 3 ≤ s)
    (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n)
    (hdeg : 1 + (2 * p_r + q_r) * (n / q_r) * F.card + 2 ≤ (s + 1) * (n + 1))
    {θ : ℚ} (hθ : θ ∈ F) :
    r_ntheta F q_r p_r s n θ =
      (rho_0 F q_r p_r s n θ : ℝ) +
      ∑ i ∈ (Finset.Icc 3 s).filter Odd,
        (rho_i F q_r p_r s n i : ℝ) * hurwitzZeta i (θ : ℝ) := by
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hF.pos θ hθ
  set P := P_num F q_r p_r s n
  have hP_deg2 : P.natDegree + 2 ≤ (s + 1) * (n + 1) :=
    le_trans (Nat.add_le_add_right (P_num_natDegree_le F hF q_r p_r s n) 2) hdeg
  have hP_deg : P.natDegree < (s + 1) * (n + 1) := by omega
  have hzero : ∀ k ∈ Finset.range (n + 1), P.eval (-(k : ℚ)) = 0 :=
    fun k hk => P_num_eval_neg_nat hF hq hp hn1 hdvd hk
  have hsymmP : P.comp (-Polynomial.X - Polynomial.C (n : ℚ)) = -P :=
    P_num_symm hF hq hp hn1 hdvd
  have hsum1 : ∑ k ∈ Finset.range (n + 1), (pfA P s n 1 k : ℝ) = 0 := by
    exact_mod_cast pf_sum_one_eq_zero P s n hP_deg2
  have hsumm := summable_R_real_shift hF hq hp hn1 hdvd hdeg hθ
  have htend_lhs : Filter.Tendsto
      (fun N : ℕ => ∑ m ∈ Finset.range N, R_real F q_r p_r s n (((m + 1 : ℕ) : ℝ) + (θ : ℝ)))
      Filter.atTop (nhds (r_ntheta F q_r p_r s n θ)) :=
    hsumm.hasSum.tendsto_sum_nat
  -- Compute finite sum for N >= 1
  have hpart : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, R_real F q_r p_r s n (((m + 1 : ℕ) : ℝ) + (θ : ℝ))) =
        (rho_0 F q_r p_r s n θ : ℝ) +
        (∑ k ∈ Finset.range (n + 1),
          (pfA P s n 1 k : ℝ) *
            ∑ u ∈ Finset.Ico (N + 1) (N + k + 1), (((u : ℝ) + (θ : ℝ))⁻¹)) +
        ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 2 s,
          (pfA P s n i k : ℝ) * ∑ u ∈ Finset.range (N + k + 1), (((u : ℝ) + (θ : ℝ)) ^ i)⁻¹ := by
    intro N
    have hstep1 : ∀ m : ℕ, R_real F q_r p_r s n (((m + 1 : ℕ) : ℝ) + (θ : ℝ)) =
        ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 s,
          (pfA P s n i k : ℝ) / (((m + k + 1 : ℕ) : ℝ) + (θ : ℝ)) ^ i := by
      intro m
      unfold R_real
      rw [pf_eval_real P s n hP_deg hzero _ (fun k _ => by positivity)]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
      congr 2; push_cast; ring
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.range (n + 1),
        (∑ m ∈ Finset.range N, ∑ i ∈ Finset.Icc 1 s,
          (pfA P s n i k : ℝ) / (((m + k + 1 : ℕ) : ℝ) + (θ : ℝ)) ^ i) =
        (- ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.Icc 1 s,
            (pfA P s n i k : ℝ) / ((l : ℝ) + (θ : ℝ)) ^ i) +
        (pfA P s n 1 k : ℝ) * (∑ u ∈ Finset.range (N + 1), (((u : ℝ) + (θ : ℝ))⁻¹)) +
        (pfA P s n 1 k : ℝ) * (∑ u ∈ Finset.Ico (N + 1) (N + k + 1), (((u : ℝ) + (θ : ℝ))⁻¹)) +
        ∑ i ∈ Finset.Icc 2 s,
          (pfA P s n i k : ℝ) * ∑ u ∈ Finset.range (N + k + 1), (((u : ℝ) + (θ : ℝ)) ^ i)⁻¹ := by
      intro k _
      rw [Finset.sum_comm]
      have hIcc : Finset.Icc 1 s = insert 1 (Finset.Icc 2 s) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hshift : ∀ f : ℕ → ℝ,
          (∑ m ∈ Finset.range N, f (m + k + 1)) =
          (∑ u ∈ Finset.range (N + k + 1), f u) - ∑ l ∈ Finset.range (k + 1), f l := by
        intro f
        have h1 : (∑ u ∈ Finset.range (N + k + 1), f u) =
            (∑ l ∈ Finset.range (k + 1), f l) + ∑ m ∈ Finset.range N, f (m + k + 1) := by
          rw [Nat.add_assoc, Nat.add_comm N (k + 1), Finset.sum_range_add]
          congr 1
          refine Finset.sum_congr rfl (fun m _ => by congr 1; omega)
        linarith
      have hterm_i : ∀ i : ℕ,
          (∑ m ∈ Finset.range N, (pfA P s n i k : ℝ) / (((m + k + 1 : ℕ) : ℝ) + (θ : ℝ)) ^ i) =
          (pfA P s n i k : ℝ) * (∑ u ∈ Finset.range (N + k + 1), (((u : ℝ) + (θ : ℝ)) ^ i)⁻¹) -
          ∑ l ∈ Finset.range (k + 1), (pfA P s n i k : ℝ) / ((l : ℝ) + (θ : ℝ)) ^ i := by
        intro i
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
        rw [hshift (fun u => (((u : ℝ) + (θ : ℝ)) ^ i)⁻¹), mul_sub]
      rw [Finset.sum_congr rfl (fun i _ => hterm_i i), Finset.sum_sub_distrib,
        Finset.sum_comm (s := Finset.Icc 1 s) (t := Finset.range (k + 1))]
      rw [hIcc, Finset.sum_insert (by simp)]
      have hrange_split :
          (∑ u ∈ Finset.range (N + k + 1), (((u : ℝ) + (θ : ℝ)) ^ 1)⁻¹) =
          (∑ u ∈ Finset.range (N + 1), (((u : ℝ) + (θ : ℝ))⁻¹)) +
          ∑ u ∈ Finset.Ico (N + 1) (N + k + 1), (((u : ℝ) + (θ : ℝ))⁻¹) := by
        simp_rw [pow_one]
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
        exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)).symm
      rw [hrange_split]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hzero_term : (∑ k ∈ Finset.range (n + 1),
        (pfA P s n 1 k : ℝ) * ∑ u ∈ Finset.range (N + 1), ((u : ℝ) + (θ : ℝ))⁻¹) = 0 := by
      rw [← Finset.sum_mul, hsum1, zero_mul]
    have hrho0_cast : (∑ k ∈ Finset.range (n + 1),
        -∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.Icc 1 s,
          (pfA P s n i k : ℝ) / ((l : ℝ) + (θ : ℝ)) ^ i) = (rho_0 F q_r p_r s n θ : ℝ) := by
      unfold rho_0
      rw [Finset.sum_neg_distrib]
      push_cast
      rfl
    rw [hrho0_cast, hzero_term, add_zero]
  -- Take limit as N -> infinity
  have htend_rhs : Filter.Tendsto
      (fun N : ℕ =>
        (rho_0 F q_r p_r s n θ : ℝ) +
        (∑ k ∈ Finset.range (n + 1),
          (pfA P s n 1 k : ℝ) *
            ∑ u ∈ Finset.Ico (N + 1) (N + k + 1), (((u : ℝ) + (θ : ℝ))⁻¹)) +
        ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 2 s,
          (pfA P s n i k : ℝ) * ∑ u ∈ Finset.range (N + k + 1), (((u : ℝ) + (θ : ℝ)) ^ i)⁻¹)
      Filter.atTop
      (nhds ((rho_0 F q_r p_r s n θ : ℝ) + 0 +
        ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 2 s,
          (pfA P s n i k : ℝ) * hurwitzZeta i (θ : ℝ))) := by
    refine (tendsto_const_nhds.add ?_).add ?_
    · rw [show (0 : ℝ) = ∑ _k ∈ Finset.range (n + 1), (0 : ℝ) by simp]
      refine tendsto_finset_sum_real (fun k _ => ?_)
      rw [show (0 : ℝ) = (pfA P s n 1 k : ℝ) * 0 by simp]
      refine Filter.Tendsto.const_mul _ ?_
      refine squeeze_zero (g := fun N : ℕ => (k : ℝ) * ((N : ℝ) + 1)⁻¹)
        (fun N => Finset.sum_nonneg (fun u _ => by positivity))
        (fun N => ?_) ?_
      · have hle : (∑ u ∈ Finset.Ico (N + 1) (N + k + 1), ((u : ℝ) + (θ : ℝ))⁻¹) ≤
            ∑ _u ∈ Finset.Ico (N + 1) (N + k + 1), ((N : ℝ) + 1)⁻¹ := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hu1 : N + 1 ≤ u := (Finset.mem_Ico.mp hu).1
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          have : (N : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast hu1
          linarith
        refine le_trans hle ?_
        rw [Finset.sum_const, Nat.card_Ico, show N + k + 1 - (N + 1) = k by omega, nsmul_eq_mul]
      · have h0 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h0.const_mul (k : ℝ)
    · refine tendsto_finset_sum_real (fun k _ => tendsto_finset_sum_real (fun i hi => ?_))
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      refine Filter.Tendsto.const_mul _ ?_
      have hsh := (summable_hurwitzZeta i hi2 (θ : ℝ) hθ_pos).hasSum.tendsto_sum_nat
      exact hsh.comp (Filter.tendsto_add_atTop_nat (k + 1))
  have heq_lim := tendsto_nhds_unique htend_lhs (htend_rhs.congr (fun N => (hpart N).symm))
  rw [heq_lim, add_zero]
  congr 1
  rw [Finset.sum_comm]
  have hfactor : (∑ i ∈ Finset.Icc 2 s, ∑ k ∈ Finset.range (n + 1),
      (pfA P s n i k : ℝ) * hurwitzZeta i (θ : ℝ)) =
      ∑ i ∈ Finset.Icc 2 s, (rho_i F q_r p_r s n i : ℝ) * hurwitzZeta i (θ : ℝ) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_mul]; unfold rho_i; push_cast; rfl
  rw [hfactor]
  have hsub : (Finset.Icc 3 s).filter Odd ⊆ Finset.Icc 2 s := by
    intro i hi
    have ⟨hi1, _⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_Icc] at hi1 ⊢; omega
  refine (Finset.sum_subset hsub (fun i hi hnot => ?_)).symm
  have hieven : Even i := by
    rw [Finset.mem_Icc] at hi
    by_contra hne
    have hodd : Odd i := Nat.not_even_iff_odd.mp hne
    have hi3 : 3 ≤ i := by
      rcases hodd with ⟨m, hm⟩; omega
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi3, hi.2⟩, hodd⟩)
  have hrho0 : rho_i F q_r p_r s n i = 0 := by
    unfold rho_i
    exact pf_sum_even_eq_zero P s n i hs_odd hP_deg hsymmP
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
        by have := (Finset.mem_Icc.mp hi).2; omega⟩) hieven
  rw [hrho0, Rat.cast_zero, zero_mul]

lemma r_ntheta_eq_tsum_shift {F : Finset ℚ} (hF : GoodZeroSet F) {q_r p_r s n : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n)
    (hdeg : 1 + (2 * p_r + q_r) * (n / q_r) * F.card + 2 ≤ (s + 1) * (n + 1))
    {θ : ℚ} (hθ : θ ∈ F) :
    r_ntheta F q_r p_r s n θ =
      ∑' k : ℕ, R_real F q_r p_r s n ((k : ℝ) + ((p_r * (n / q_r) : ℕ) : ℝ) + (θ : ℝ)) := by
  have ⟨_, _, _, hrn2, _, _⟩ := P_step_F_dvd_props hq hp hn1 hdvd
  set rn := p_r * (n / q_r)
  have hsumm := summable_R_real_shift hF hq hp hn1 hdvd hdeg hθ
  unfold r_ntheta
  rw [← hsumm.sum_add_tsum_nat_add (rn - 1)]
  have hvan : ∑ m ∈ Finset.range (rn - 1), R_real F q_r p_r s n (((m + 1 : ℕ) : ℝ) + (θ : ℝ)) = 0 := by
    refine Finset.sum_eq_zero (fun m hm => ?_)
    rw [Finset.mem_range] at hm
    have hm1 : 1 ≤ m + 1 := by omega
    have hmlt : m + 1 < rn := by omega
    have h0 := P_num_eval_pos_zero (s := s) hF hq hp hn1 hdvd hθ hm1 hmlt
    unfold R_real
    have hmap : ((P_num F q_r p_r s n).map (Rat.castHom ℝ)).eval (((m + 1 : ℕ) : ℝ) + (θ : ℝ)) = 0 := by
      have hcast : (((m + 1 : ℕ) : ℝ) + (θ : ℝ)) = (Rat.castHom ℝ) ((m + 1 : ℕ) + θ) := by
        simp
      rw [hcast, Polynomial.eval_map_apply, h0, map_zero]
    rw [hmap, zero_div]
  rw [hvan, zero_add]
  congr 1; ext k
  congr 1
  have hnat : k + (rn - 1) + 1 = k + rn := by omega
  rw [hnat, Nat.cast_add]

/- Part 4: Arithmetic lemmas (IsPadicInt, IsScaledInt, consecutive progressions, AriF, LemmaAri) -/

def IsPadicInt (q : ℕ) (x : ℚ) : Prop :=
  x = 0 ∨ 0 ≤ padicValRat q x

lemma isPadicInt_zero (q : ℕ) : IsPadicInt q 0 := Or.inl rfl

lemma isPadicInt_int (q : ℕ) (z : ℤ) : IsPadicInt q (z : ℚ) := by
  right
  rw [padicValRat.of_int]
  exact Nat.cast_nonneg _

lemma isPadicInt_nat (q : ℕ) (m : ℕ) : IsPadicInt q (m : ℚ) := by
  simpa using isPadicInt_int q (m : ℤ)

lemma isPadicInt_neg {q : ℕ} {x : ℚ} (hx : IsPadicInt q x) : IsPadicInt q (-x) := by
  rcases hx with rfl | h
  · left; simp
  · right; rw [padicValRat.neg]; exact h

lemma isPadicInt_add {q : ℕ} [Fact q.Prime] {x y : ℚ}
    (hx : IsPadicInt q x) (hy : IsPadicInt q y) : IsPadicInt q (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · rcases hx with rfl | hx'
    · simpa using hy
    · rcases hy with rfl | hy'
      · rw [add_zero]; exact Or.inr hx'
      · right
        exact le_trans (le_min hx' hy') (padicValRat.min_le_padicValRat_add hxy)

lemma isPadicInt_mul {q : ℕ} [Fact q.Prime] {x y : ℚ}
    (hx : IsPadicInt q x) (hy : IsPadicInt q y) : IsPadicInt q (x * y) := by
  rcases hx with rfl | hx'
  · left; simp
  · rcases hy with rfl | hy'
    · left; simp
    · by_cases hx0 : x = 0
      · left; simp [hx0]
      · by_cases hy0 : y = 0
        · left; simp [hy0]
        · right
          rw [padicValRat.mul hx0 hy0]
          omega

lemma isPadicInt_sum {α : Type*} {q : ℕ} [Fact q.Prime] {s : Finset α} {f : α → ℚ}
    (hf : ∀ x ∈ s, IsPadicInt q (f x)) : IsPadicInt q (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isPadicInt_zero q
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isPadicInt_add (hf a (Finset.mem_insert_self a t))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

lemma rat_is_int_of_padic {x : ℚ} (h : ∀ q : ℕ, q.Prime → IsPadicInt q x) :
    ∃ z : ℤ, x = (z : ℚ) := by
  by_cases hx0 : x = 0
  · exact ⟨0, by simp [hx0]⟩
  · have hden1 : x.den = 1 := by
      by_contra hne
      obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd hne
      have : Fact q.Prime := ⟨hqp⟩
      have hpi := (h q hqp).resolve_left hx0
      have hnum_ne : x.num ≠ 0 := Rat.num_ne_zero.mpr hx0
      have hden_ne : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
      have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      rw [hx_eq, padicValRat.div (by exact_mod_cast hnum_ne) (by exact_mod_cast hden_ne),
        padicValRat.of_int, padicValRat.of_nat] at hpi
      have hndvd_num : ¬ (q ∣ x.num.natAbs) := by
        intro hd
        have hg := Nat.dvd_gcd hd hqdvd
        rw [x.reduced] at hg
        exact hqp.not_dvd_one hg
      have hval_num : padicValInt q x.num = 0 := by
        unfold padicValInt
        exact multiplicity_eq_zero_of_not_dvd hndvd_num
      have hval_den : 1 ≤ multiplicity q x.den :=
        one_le_multiplicity_of_dvd x.den_ne_zero hqdvd
      rw [hval_num] at hpi
      omega
    refine ⟨x.num, ?_⟩
    have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    rw [hden1] at hx_eq
    simpa using hx_eq

lemma nat_dvd_lcmUpto {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ Nat.lcmUpto n := by
  have hkne : k ≠ 0 := by omega
  have hne : Nat.lcmUpto n ≠ 0 := (Nat.lcmUpto_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hkne hne]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto n hp]
    by_cases h0 : k.factorization p = 0
    · rw [h0]; exact Nat.zero_le _
    · have hdvd : p ^ (k.factorization p) ∣ k := Nat.ordProj_dvd k p
      have hle : p ^ (k.factorization p) ≤ n := le_trans (Nat.le_of_dvd (by omega) hdvd) hkn
      exact Nat.le_log_of_pow_le hp.one_lt hle
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

lemma nat_lcmUpto_dvd_succ (n : ℕ) : Nat.lcmUpto n ∣ Nat.lcmUpto (n + 1) := by
  rw [← Nat.factorization_le_iff_dvd (Nat.lcmUpto_pos n).ne' (Nat.lcmUpto_pos (n + 1)).ne']
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto n hp, Nat.factorization_lcmUpto (n + 1) hp]
    exact Nat.log_mono_right (Nat.le_succ n)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

lemma padicValNat_lcmUpto (q n : ℕ) (hq : q.Prime) :
    padicValNat q (Nat.lcmUpto n) = Nat.log q n := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def (Nat.lcmUpto n) hq,
    Nat.factorization_lcmUpto n hq]

lemma padicValNat_factorial_eq (q m : ℕ) (hq : q.Prime) :
    padicValNat q (Nat.factorial m) = ∑ i ∈ Finset.Icc 1 (Nat.log q m), m / q ^ i := by
  have : Fact q.Prime := ⟨hq⟩
  have hlt : Nat.log q m < Nat.log q m + 1 := Nat.lt_succ_self _
  have hm := multiplicity_factorial (p := q) (n := m) hlt
  rw [Nat.padicValNat_def, hm]
  rfl

lemma sub_one_mul_padicValNat_factorial_le (q m : ℕ) (hq : q.Prime) :
    (q - 1) * padicValNat q (Nat.factorial m) ≤ m := by
  rw [Nat.padicValNat_def]
  have h1 := Nat.Prime.sub_one_mul_multiplicity_factorial (n := m) hq
  omega

/- Scaled integrality of polynomials -/

lemma finset_sum_isInt {α : Type*} {s : Finset α} {f : α → ℚ}
    (hf : ∀ x ∈ s, ∃ z : ℤ, f x = (z : ℚ)) : ∃ z : ℤ, ∑ x ∈ s, f x = (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a t ha ih =>
    obtain ⟨za, hza⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨zt, hzt⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    exact ⟨za + zt, by rw [Finset.sum_insert ha, hza, hzt, Int.cast_add]⟩

def IsScaledInt (D : ℕ) (P : Polynomial ℚ) : Prop :=
  ∀ l : ℕ, ∃ z : ℤ, (D : ℚ) ^ l * P.coeff l = (z : ℚ)

lemma isScaledInt_one (D : ℕ) : IsScaledInt D 1 := by
  intro l
  rcases l with _ | l
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp [Polynomial.coeff_one]⟩

lemma isScaledInt_mul {D : ℕ} {P Q : Polynomial ℚ}
    (hP : IsScaledInt D P) (hQ : IsScaledInt D Q) : IsScaledInt D (P * Q) := by
  intro l
  rw [Polynomial.coeff_mul, Finset.mul_sum]
  refine finset_sum_isInt (fun x hx => ?_)
  have hadd : x.1 + x.2 = l := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  obtain ⟨z1, hz1⟩ := hP x.1
  obtain ⟨z2, hz2⟩ := hQ x.2
  refine ⟨z1 * z2, ?_⟩
  rw [← hadd, pow_add, Int.cast_mul]
  linear_combination (D : ℚ) ^ x.2 * Q.coeff x.2 * hz1 + (z1 : ℚ) * hz2

lemma isScaledInt_pow {D : ℕ} {P : Polynomial ℚ} (hP : IsScaledInt D P) (k : ℕ) :
    IsScaledInt D (P ^ k) := by
  induction k with
  | zero => exact isScaledInt_one D
  | succ k ih => rw [pow_succ]; exact isScaledInt_mul ih hP

lemma isScaledInt_prod {α : Type*} {D : ℕ} {s : Finset α} {f : α → Polynomial ℚ}
    (hf : ∀ x ∈ s, IsScaledInt D (f x)) : IsScaledInt D (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isScaledInt_one D
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact isScaledInt_mul (hf a (Finset.mem_insert_self a t))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

lemma isScaledInt_X_add_int (D : ℕ) (z : ℤ) :
    IsScaledInt D (Polynomial.X + Polynomial.C (z : ℚ)) := by
  intro l
  match l with
  | 0 => exact ⟨z, by rw [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero]; simp⟩
  | 1 => exact ⟨(D : ℤ), by rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ]; simp⟩
  | l + 2 =>
    exact ⟨0, by
      rw [Polynomial.coeff_add, Polynomial.coeff_C_succ]
      simp [Polynomial.coeff_X]⟩

lemma isScaledInt_geomPoly {n j k s : ℕ} (hj : j ≤ n) (hk : k ≤ n) (hne : j ≠ k) :
    IsScaledInt (Nat.lcmUpto n) (geomPoly (((j : ℚ) - (k : ℚ))⁻¹) s) := by
  intro l
  unfold geomPoly
  rw [poly_coeff_finset_sum]
  by_cases hl : l < s + 1
  · rw [Finset.sum_eq_single l]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
      have hdist1 : 1 ≤ j.dist k := by
        unfold Nat.dist; omega
      have hdistn : j.dist k ≤ n := by
        unfold Nat.dist; omega
      have hdvd_nat : j.dist k ∣ Nat.lcmUpto n := nat_dvd_lcmUpto hdist1 hdistn
      have hdvd_int : ((j : ℤ) - (k : ℤ)) ∣ (Nat.lcmUpto n : ℤ) := by
        obtain ⟨q, hq⟩ := hdvd_nat
        by_cases hjk : k ≤ j
        · refine ⟨(q : ℤ), ?_⟩
          have hd : j.dist k = j - k := by unfold Nat.dist; omega
          rw [hd] at hq
          have hq' : (Nat.lcmUpto n : ℤ) = ((j - k : ℕ) : ℤ) * (q : ℤ) := by exact_mod_cast hq
          rw [Nat.cast_sub hjk] at hq'
          exact hq'
        · refine ⟨-(q : ℤ), ?_⟩
          have hd : j.dist k = k - j := by unfold Nat.dist; omega
          rw [hd] at hq
          have hq' : (Nat.lcmUpto n : ℤ) = ((k - j : ℕ) : ℤ) * (q : ℤ) := by exact_mod_cast hq
          rw [Nat.cast_sub (by omega : j ≤ k)] at hq'
          linarith
      obtain ⟨q, hq⟩ := hdvd_int
      refine ⟨(-q) ^ l, ?_⟩
      have hne_q : (j : ℚ) - (k : ℚ) ≠ 0 := by
        intro h; exact hne (Nat.cast_injective (sub_eq_zero.mp h))
      have hq_rat : (Nat.lcmUpto n : ℚ) = ((j : ℚ) - (k : ℚ)) * (q : ℚ) := by exact_mod_cast hq
      rw [← mul_pow, hq_rat]
      push_cast
      congr 1
      field_simp [hne_q]
    · intro r _ hrl
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [Ne.symm hrl]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hl))
  · refine ⟨0, ?_⟩
    have h0 : ∑ r ∈ Finset.range (s + 1),
        (Polynomial.C ((-(((j : ℚ) - (k : ℚ))⁻¹)) ^ r) * Polynomial.X ^ r).coeff l = 0 := by
      refine Finset.sum_eq_zero (fun r hr => ?_)
      rw [Finset.mem_range] at hr
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [show l ≠ r by omega]
    rw [h0, mul_zero, Int.cast_zero]

/- Proposition 3.1: p-adic valuation of consecutive terms in an arithmetic progression -/

lemma consecutive_prod_padic {L q : ℕ} {a b : ℤ} (hq : q.Prime) (hndvd : ¬ ((q : ℤ) ∣ b))
    (hne : (∏ j ∈ Finset.range L, (a + b * (j : ℤ))) ≠ 0) :
    padicValNat q (Nat.factorial L) ≤ padicValInt q (∏ j ∈ Finset.range L, (a + b * (j : ℤ))) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [padicValNat_factorial_eq q L hq]
  have hfac_ne : ∀ j ∈ Finset.range L, a + b * (j : ℤ) ≠ 0 := by
    intro j hj h0
    exact hne (Finset.prod_eq_zero hj h0)
  have hval_prod : padicValInt q (∏ j ∈ Finset.range L, (a + b * (j : ℤ))) =
      ∑ j ∈ Finset.range L, padicValInt q (a + b * (j : ℤ)) := by
    clear hne
    induction L with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have hne1 : (∏ j ∈ Finset.range m, (a + b * (j : ℤ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j hj => hfac_ne j (Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))
      have hne2 : a + b * (m : ℤ) ≠ 0 := hfac_ne m (Finset.mem_range.mpr (Nat.lt_succ_self m))
      rw [padicValInt.mul hne1 hne2, ih (fun j hj => hfac_ne j (Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))]
  rw [hval_prod]
  -- For each x != 0 and K = Nat.log q L, card {i in Icc 1 K | q^i ∣ x} <= padicValInt q x
  set K := Nat.log q L
  have hstep1 : ∀ j ∈ Finset.range L,
      (∑ i ∈ Finset.Icc 1 K, if ((q ^ i : ℕ) : ℤ) ∣ (a + b * (j : ℤ)) then 1 else 0) ≤
        padicValInt q (a + b * (j : ℤ)) := by
    intro j hj
    set v := padicValInt q (a + b * (j : ℤ))
    have hsub : (Finset.Icc 1 K).filter (fun i => ((q ^ i : ℕ) : ℤ) ∣ (a + b * (j : ℤ))) ⊆
        Finset.Icc 1 v := by
      intro i hi
      have ⟨hi1, hdvd⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi1).1, ?_⟩
      have hdvd_nat : q ^ i ∣ (a + b * (j : ℤ)).natAbs := Int.natCast_dvd.mp hdvd
      have hne_nat : (a + b * (j : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hfac_ne j hj)
      have hle : i ≤ multiplicity q (a + b * (j : ℤ)).natAbs :=
        (multiplicity_dvd_iff_le hne_nat).mp hdvd_nat
      simpa [v, padicValInt] using hle
    calc (∑ i ∈ Finset.Icc 1 K, if ((q ^ i : ℕ) : ℤ) ∣ (a + b * (j : ℤ)) then 1 else 0)
        = ((Finset.Icc 1 K).filter (fun i => ((q ^ i : ℕ) : ℤ) ∣ (a + b * (j : ℤ)))).card := by
            simp [Finset.sum_boole]
      _ ≤ (Finset.Icc 1 v).card := Finset.card_le_card hsub
      _ = v := by simp
  refine le_trans ?_ (Finset.sum_le_sum hstep1)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun i hi => ?_)
  set M := q ^ i
  have hM_pos : 0 < M := pow_pos hq.pos i
  have hcop_bM : Nat.Coprime b.natAbs M :=
    (hq.coprime_iff_not_dvd.mpr (fun hd => hndvd (Int.natCast_dvd.mpr hd))).symm.pow_right i
  have hex_mod : ∀ t : ℕ, ∃ r < M, ((M : ℤ) ∣ a + b * ((M * t + r : ℕ) : ℤ)) := by
    intro t
    let f : Fin M → Fin M := fun r =>
      ⟨((a + b * ((M * t + r.val : ℕ) : ℤ)) % (M : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos (a + b * ((M * t + r.val : ℕ) : ℤ)) (by exact_mod_cast hM_pos : (0 : ℤ) < M)
        have hnn := Int.emod_nonneg (a + b * ((M * t + r.val : ℕ) : ℤ)) (by exact_mod_cast hM_pos.ne' : (M : ℤ) ≠ 0)
        omega⟩
    have hinj : Function.Injective f := by
      intro r1 r2 heq
      have hmod : (a + b * ((M * t + r1.val : ℕ) : ℤ)) % (M : ℤ) =
          (a + b * ((M * t + r2.val : ℕ) : ℤ)) % (M : ℤ) := by
        have hv := congrArg Fin.val heq
        dsimp only [f] at hv
        have hnn1 := Int.emod_nonneg (a + b * ((M * t + r1.val : ℕ) : ℤ)) (by exact_mod_cast hM_pos.ne' : (M : ℤ) ≠ 0)
        have hnn2 := Int.emod_nonneg (a + b * ((M * t + r2.val : ℕ) : ℤ)) (by exact_mod_cast hM_pos.ne' : (M : ℤ) ≠ 0)
        omega
      have hdvdM : (M : ℤ) ∣ b * ((r1.val : ℤ) - (r2.val : ℤ)) := by
        have h1 := Int.emod_add_mul_ediv (a + b * ((M * t + r1.val : ℕ) : ℤ)) (M : ℤ)
        have h2 := Int.emod_add_mul_ediv (a + b * ((M * t + r2.val : ℕ) : ℤ)) (M : ℤ)
        have hd : (M : ℤ) ∣ (a + b * ((M * t + r1.val : ℕ) : ℤ)) -
            (a + b * ((M * t + r2.val : ℕ) : ℤ)) :=
          ⟨(a + b * ((M * t + r1.val : ℕ) : ℤ)) / (M : ℤ) -
            (a + b * ((M * t + r2.val : ℕ) : ℤ)) / (M : ℤ), by linarith⟩
        have heq_diff : (a + b * ((M * t + r1.val : ℕ) : ℤ)) -
            (a + b * ((M * t + r2.val : ℕ) : ℤ)) = b * ((r1.val : ℤ) - (r2.val : ℤ)) := by
          push_cast; ring
        rwa [heq_diff] at hd
      have hdvd_abs : M ∣ b.natAbs * ((r1.val : ℤ) - (r2.val : ℤ)).natAbs := by
        have h1 := Int.natCast_dvd.mp hdvdM
        rwa [Int.natAbs_mul] at h1
      have hdvd_diff : M ∣ ((r1.val : ℤ) - (r2.val : ℤ)).natAbs :=
        hcop_bM.symm.dvd_of_dvd_mul_left hdvd_abs
      have hlt_diff : ((r1.val : ℤ) - (r2.val : ℤ)).natAbs < M := by omega
      have hzero : ((r1.val : ℤ) - (r2.val : ℤ)).natAbs = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt_diff
      ext; omega
    have hsurj : Function.Surjective f := (Finite.injective_iff_surjective.mp hinj)
    obtain ⟨r, hr⟩ := hsurj ⟨0, hM_pos⟩
    refine ⟨r.val, r.isLt, ?_⟩
    have hv := congrArg Fin.val hr
    dsimp only [f] at hv
    have hnn := Int.emod_nonneg (a + b * ((M * t + r.val : ℕ) : ℤ)) (by exact_mod_cast hM_pos.ne' : (M : ℤ) ≠ 0)
    exact Int.dvd_of_emod_eq_zero (by omega)
  choose r_of hr_lt hr_dvd using hex_mod
  have hcard : L / M ≤ ((Finset.range L).filter (fun j : ℕ => ((M : ℕ) : ℤ) ∣ (a + b * (j : ℤ)))).card := by
    have hinj : Set.InjOn (fun t : ℕ => M * t + r_of t) (Finset.range (L / M) : Set ℕ) := by
      intro t1 _ t2 _ h
      dsimp only at h
      have h1 : (M * t1 + r_of t1) / M = t1 := by
        rw [Nat.mul_add_div hM_pos, Nat.div_eq_of_lt (hr_lt t1), add_zero]
      have h2 : (M * t2 + r_of t2) / M = t2 := by
        rw [Nat.mul_add_div hM_pos, Nat.div_eq_of_lt (hr_lt t2), add_zero]
      rw [← h1, h, h2]
    have hsub : (Finset.range (L / M)).image (fun t => M * t + r_of t) ⊆
        (Finset.range L).filter (fun j : ℕ => ((M : ℕ) : ℤ) ∣ (a + b * (j : ℤ))) := by
      intro j hj
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_range] at ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hr_dvd t⟩
      have hmul : (t + 1) * M ≤ (L / M) * M := Nat.mul_le_mul_right M ht
      have hdiv : (L / M) * M ≤ L := Nat.div_mul_le_self L M
      have := hr_lt t
      nlinarith
    calc L / M = (Finset.range (L / M)).card := (Finset.card_range _).symm
      _ = ((Finset.range (L / M)).image (fun t => M * t + r_of t)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range L).filter (fun j : ℕ => ((M : ℕ) : ℤ) ∣ (a + b * (j : ℤ)))).card :=
            Finset.card_le_card hsub
  simpa [Finset.sum_boole, M] using hcard

/- Expansion of coefficient of product of linear polynomials -/

lemma prod_linear_coeff_eq {α : Type*} [DecidableEq α] (S : Finset α) (b : ℚ) (c : α → ℚ) (l : ℕ) :
    (∏ j ∈ S, (Polynomial.C b * Polynomial.X + Polynomial.C (c j))).coeff l =
      ∑ T ∈ S.powersetCard l, b ^ l * ∏ j ∈ S \ T, c j := by
  induction S using Finset.induction_on generalizing l with
  | empty =>
    rcases l with _ | l
    · simp
    · simp [Polynomial.coeff_one]
  | insert a U ha ih =>
    rw [Finset.prod_insert ha, add_mul, Polynomial.coeff_add]
    have h1 : ((Polynomial.C b * Polynomial.X) *
        ∏ j ∈ U, (Polynomial.C b * Polynomial.X + Polynomial.C (c j))).coeff l =
        if l = 0 then 0 else b * (∏ j ∈ U, (Polynomial.C b * Polynomial.X + Polynomial.C (c j))).coeff (l - 1) := by
      rcases l with _ | l'
      · simp [mul_assoc]
      · simp [mul_assoc, Polynomial.coeff_C_mul]
    have h2 : (Polynomial.C (c a) *
        ∏ j ∈ U, (Polynomial.C b * Polynomial.X + Polynomial.C (c j))).coeff l =
        c a * (∏ j ∈ U, (Polynomial.C b * Polynomial.X + Polynomial.C (c j))).coeff l :=
      Polynomial.coeff_C_mul _
    rw [h1, h2, ih l]
    rcases l with _ | l'
    · simp only [↓reduceIte, zero_add, Finset.powersetCard_zero, Finset.sum_singleton, pow_zero,
        one_mul, Finset.sdiff_empty, Finset.prod_insert ha]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih l']
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [Finset.mul_sum, Finset.mul_sum, add_comm]
          congr 1
          · refine Finset.sum_congr rfl (fun T hT => ?_)
            have hTsub : T ⊆ U := (Finset.mem_powersetCard.mp hT).1
            have haT : a ∉ T := fun h => ha (hTsub h)
            have hsdiff : insert a U \ T = insert a (U \ T) := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hxU, hxT⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hxU, hxT⟩
              · rintro (rfl | ⟨hxU, hxT⟩)
                · exact ⟨Or.inl rfl, haT⟩
                · exact ⟨Or.inr hxU, hxT⟩
            rw [hsdiff, Finset.prod_insert (by simp [ha])]
            ring
          · refine Finset.sum_congr rfl (fun T hT => ?_)
            have hTsub : T ⊆ U := (Finset.mem_powersetCard.mp hT).1
            have haT : a ∉ T := fun h => ha (hTsub h)
            have hsdiff : insert a U \ insert a T = U \ T := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hxU, hx⟩
                · exact False.elim (hx (Or.inl rfl))
                · exact ⟨hxU, fun hxT => hx (Or.inr hxT)⟩
              · rintro ⟨hxU, hxT⟩
                exact ⟨Or.inr hxU, by rintro (rfl | h); exact ha hxU; exact hxT h⟩
            rw [hsdiff, pow_succ']
            ring
        · intro T1 hT1 T2 hT2 heq
          have ha1 : a ∉ T1 := fun h => ha ((Finset.mem_powersetCard.mp hT1).1 h)
          have ha2 : a ∉ T2 := fun h => ha ((Finset.mem_powersetCard.mp hT2).1 h)
          have := congrArg (fun V => V.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      · rw [Finset.disjoint_left]
        intro V hV1 hV2
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hV2
        exact ha ((Finset.mem_powersetCard.mp hV1).1 (Finset.mem_insert_self a T))

/- Partitioning (Finset.range W) \ T into (|T| + 1) consecutive intervals -/

lemma sdiff_range_blocks (W l : ℕ) (T : Finset ℕ) (hT : T ∈ (Finset.range W).powersetCard l) :
    ∃ (starts lens : Fin (l + 1) → ℕ),
      (∑ i : Fin (l + 1), lens i = W - l) ∧
      (∀ f : ℕ → ℤ, ∏ j ∈ Finset.range W \ T, f j =
        ∏ i : Fin (l + 1), ∏ r ∈ Finset.range (lens i), f (starts i + r)) := by
  have ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
  have hlW : l ≤ W := by
    rw [← hTcard, ← Finset.card_range W]
    exact Finset.card_le_card hTsub
  let emb : Fin l ↪o ℕ := T.orderEmbOfFin hTcard
  have hemb_mem : ∀ i : Fin l, emb i ∈ T := fun i => T.orderEmbOfFin_mem hTcard i
  have hemb_lt : ∀ i : Fin l, emb i < W := fun i => Finset.mem_range.mp (hTsub (hemb_mem i))
  let starts : Fin (l + 1) → ℕ := fun i =>
    if h : i.val = 0 then 0 else emb ⟨i.val - 1, by omega⟩ + 1
  let ends : Fin (l + 1) → ℕ := fun i =>
    if h : i.val < l then emb ⟨i.val, h⟩ else W
  let lens : Fin (l + 1) → ℕ := fun i => ends i - starts i
  have hle : ∀ i : Fin (l + 1), starts i ≤ ends i := by
    intro i
    dsimp only [starts, ends]
    split_ifs with h0 hlt1 hlt2
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · have hlt := emb.strictMono (show (⟨i.val - 1, by omega⟩ : Fin l) < ⟨i.val, hlt2⟩ by
        exact Fin.mk_lt_mk.mpr (by omega))
      omega
    · have := hemb_lt ⟨i.val - 1, by omega⟩
      omega
  have hblocks_eq : Finset.range W \ T =
      Finset.univ.biUnion (fun i : Fin (l + 1) => Finset.Ico (starts i) (ends i)) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_Ico]
    constructor
    · intro ⟨hxW, hxT⟩
      let idx := (Finset.univ.filter (fun j : Fin l => emb j < x)).card
      have hidx_le : idx ≤ l := by
        calc idx ≤ (Finset.univ : Finset (Fin l)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = l := Fintype.card_fin l
      refine ⟨⟨idx, by omega⟩, ?_, ?_⟩
      · dsimp only [starts]
        split_ifs with h0
        · exact Nat.zero_le _
        · have hprev_lt : emb ⟨idx - 1, by omega⟩ < x := by
            by_contra hge
            push Not at hge
            have hsub : Finset.univ.filter (fun j : Fin l => emb j < x) ⊆
                Finset.univ.filter (fun j : Fin l => j.val < idx - 1) := by
              intro j hj
              have hlt := (Finset.mem_filter.mp hj).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              by_contra hjge
              push Not at hjge
              have hmono : emb ⟨idx - 1, by omega⟩ ≤ emb j :=
                emb.monotone (Fin.mk_le_mk.mpr hjge)
              omega
            have hcard_le : idx ≤ (Finset.univ.filter (fun j : Fin l => j.val < idx - 1)).card :=
              Finset.card_le_card hsub
            have hcard_lt : (Finset.univ.filter (fun j : Fin l => j.val < idx - 1)).card ≤ idx - 1 := by
              have hinj : (Finset.univ.filter (fun j : Fin l => j.val < idx - 1)).image Fin.val ⊆
                  Finset.range (idx - 1) := by
                intro y hy
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              calc _ = ((Finset.univ.filter (fun j : Fin l => j.val < idx - 1)).image Fin.val).card :=
                    (Finset.card_image_of_injective _ Fin.val_injective).symm
                _ ≤ (Finset.range (idx - 1)).card := Finset.card_le_card hinj
                _ = idx - 1 := Finset.card_range _
            omega
          omega
      · dsimp only [ends]
        split_ifs with hlt
        · have hne : emb ⟨idx, hlt⟩ ≠ x := fun h => hxT (h ▸ hemb_mem ⟨idx, hlt⟩)
          have hge : x ≤ emb ⟨idx, hlt⟩ := by
            by_contra hlt'
            push Not at hlt'
            have hsup : Finset.univ.filter (fun j : Fin l => j.val ≤ idx) ⊆
                Finset.univ.filter (fun j : Fin l => emb j < x) := by
              intro j hj
              have hjle := (Finset.mem_filter.mp hj).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              exact lt_of_le_of_lt (emb.monotone (Fin.mk_le_mk.mpr hjle)) hlt'
            have hcard_ge : (Finset.univ.filter (fun j : Fin l => j.val ≤ idx)).card ≤ idx :=
              Finset.card_le_card hsup
            have hcard_eq : (Finset.univ.filter (fun j : Fin l => j.val ≤ idx)).card = idx + 1 := by
              have hbij : (Finset.univ.filter (fun j : Fin l => j.val ≤ idx)).image Fin.val =
                  Finset.range (idx + 1) := by
                ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_range]
                constructor
                · rintro ⟨j, hj, rfl⟩; omega
                · intro hy
                  refine ⟨⟨y, by omega⟩, ?_, rfl⟩
                  dsimp only; omega
              rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
            omega
          omega
        · exact hxW
    · rintro ⟨i, hxlo, hxhi⟩
      refine ⟨?_, ?_⟩
      · have hend_le : ends i ≤ W := by
          dsimp only [ends]
          split_ifs with hlt
          · exact le_of_lt (hemb_lt ⟨i.val, hlt⟩)
          · exact le_rfl
        omega
      · intro hxT
        have hmem_range : x ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact hxT
        obtain ⟨j, rfl⟩ := hmem_range
        by_cases hji : j.val < i.val
        · have hi0 : i.val ≠ 0 := by omega
          have hst : starts i = emb ⟨i.val - 1, by omega⟩ + 1 := by
            dsimp only [starts]; simp [hi0]
          have hmono : emb j ≤ emb ⟨i.val - 1, by omega⟩ :=
            emb.monotone (Fin.mk_le_mk.mpr (by omega))
          omega
        · have hlt : i.val < l := by omega
          have hen : ends i = emb ⟨i.val, hlt⟩ := by
            dsimp only [ends]; simp [hlt]
          have hmono : emb ⟨i.val, hlt⟩ ≤ emb j :=
            emb.monotone (Fin.mk_le_mk.mpr (by omega))
          omega
  have hdisj_lt : ∀ a b : Fin (l + 1), a.val < b.val →
      Disjoint (Finset.Ico (starts a) (ends a)) (Finset.Ico (starts b) (ends b)) := by
    intro a b hlt
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_Ico] at hxa hxb
    have hb0 : b.val ≠ 0 := by omega
    have halt : a.val < l := by omega
    have hen : ends a = emb ⟨a.val, halt⟩ := by dsimp only [ends]; simp [halt]
    have hst : starts b = emb ⟨b.val - 1, by omega⟩ + 1 := by dsimp only [starts]; simp [hb0]
    have hmono : emb ⟨a.val, halt⟩ ≤ emb ⟨b.val - 1, by omega⟩ :=
      emb.monotone (Fin.mk_le_mk.mpr (by omega))
    omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (l + 1))) : Set (Fin (l + 1)))
      (fun i => Finset.Ico (starts i) (ends i)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact hdisj_lt i j hlt
    · exact (hdisj_lt j i hlt).symm
  refine ⟨starts, lens, ?_, ?_⟩
  · have hcard1 : (Finset.range W \ T).card = W - l := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, Finset.card_range, hTcard]
    have hdisj' : ∀ i ∈ (Finset.univ : Finset (Fin (l + 1))),
        ∀ j ∈ (Finset.univ : Finset (Fin (l + 1))), i ≠ j →
        Disjoint (Finset.Ico (starts i) (ends i)) (Finset.Ico (starts j) (ends j)) :=
      fun i hi j hj hij => hdisj (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij
    rw [← hcard1, hblocks_eq, Finset.card_biUnion hdisj']
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Nat.card_Ico]
  · intro f
    have hdisj' : ∀ i ∈ (Finset.univ : Finset (Fin (l + 1))),
        ∀ j ∈ (Finset.univ : Finset (Fin (l + 1))), i ≠ j →
        Disjoint (Finset.Ico (starts i) (ends i)) (Finset.Ico (starts j) (ends j)) :=
      fun i hi j hj hij => hdisj (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij
    rw [hblocks_eq, Finset.prod_biUnion hdisj']
    refine Finset.prod_congr rfl (fun i _ => ?_)
    refine Finset.prod_bij (fun x _ => x - starts i) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; dsimp only [lens]; omega
    · intro x1 hx1 x2 hx2 h; rw [Finset.mem_Ico] at hx1 hx2; omega
    · intro r hr; rw [Finset.mem_range] at hr
      refine ⟨starts i + r, Finset.mem_Ico.mpr ⟨by omega, by dsimp only [lens] at hr; omega⟩, by omega⟩
    · intro x hx; rw [Finset.mem_Ico] at hx; congr 1; omega

/- Proposition 3.2 (AriF): IsScaledInt (Nat.lcmUpto n) ((F_tilde q_r p_r n θ).comp (X - C k)) -/

lemma ari_F_poly {F : Finset ℚ} {q_r p_r n k : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n)
    {θ : ℚ} (hθ : θ ∈ F) :
    IsScaledInt (Nat.lcmUpto n) ((F_poly q_r p_r n θ).comp (Polynomial.X - Polynomial.C (k : ℚ))) := by
  have ⟨hq_dvd, _, _, _, _, hpm1⟩ := P_step_F_dvd_props hq hp hn1 hdvd
  set Wn := (2 * p_r + q_r) * (n / q_r)
  set rn := p_r * (n / q_r)
  set b := θ.den
  set a : ℤ := θ.num
  have hb_pos : 0 < b := θ.den_pos
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hθ_eq : θ = (a : ℚ) / (b : ℚ) := (Rat.num_div_den θ).symm
  set facDen : ℕ := (Nat.factorial (n / q_r)) ^ (2 * p_r + q_r)
  set pProd : ℕ := ∏ p ∈ b.primeFactors, p ^ (Wn / (p - 1))
  have hfacDen_pos : 0 < facDen := pow_pos (Nat.factorial_pos _) _
  have hpProd_pos : 0 < pProd :=
    Finset.prod_pos (fun p hp' => pow_pos (Nat.prime_of_mem_primeFactors hp').pos _)
  -- Rewrite (F_poly ...).comp (X - C k)
  let c_int : ℕ → ℤ := fun j => a - (b : ℤ) * ((k + rn : ℕ) : ℤ) + (b : ℤ) * (j : ℤ)
  have hF_rew : (F_poly q_r p_r n θ).comp (Polynomial.X - Polynomial.C (k : ℚ)) =
      Polynomial.C ((pProd : ℚ) / (facDen : ℚ)) *
        ∏ j ∈ Finset.range Wn, (Polynomial.C (b : ℚ) * Polynomial.X + Polynomial.C (c_int j : ℚ)) := by
    unfold F_poly
    dsimp only
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
    have hmul_b : Polynomial.C ((b : ℚ) ^ Wn) *
        ∏ j ∈ Finset.range Wn,
          (Polynomial.X - Polynomial.C (rn : ℚ) + Polynomial.C (j : ℚ) + Polynomial.C θ).comp
            (Polynomial.X - Polynomial.C (k : ℚ)) =
        ∏ j ∈ Finset.range Wn, (Polynomial.C (b : ℚ) * Polynomial.X + Polynomial.C (c_int j : ℚ)) := by
      have hpow : Polynomial.C ((b : ℚ) ^ Wn) = ∏ _j ∈ Finset.range Wn, Polynomial.C (b : ℚ) := by
        rw [Finset.prod_const, Finset.card_range, map_pow]
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hbc : Polynomial.C (b : ℚ) * Polynomial.C θ = Polynomial.C (a : ℚ) := by
        rw [← map_mul, hθ_eq, mul_div_cancel₀ _ hb_ne]
      dsimp only [c_int]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_add,
        map_add, map_sub, map_mul]
      linear_combination hbc
    have hcast_pf : (∏ p ∈ b.primeFactors, (p : ℚ) ^ (Wn / (p - 1))) = (pProd : ℚ) := by
      dsimp only [pProd]; push_cast; rfl
    have hcast_fd : ((Nat.factorial (n / q_r) : ℚ) ^ (2 * p_r + q_r)) = (facDen : ℚ) := by
      dsimp only [facDen]; push_cast; rfl
    rw [hcast_pf, hcast_fd, map_mul, mul_assoc, hmul_b]
  intro l
  rw [hF_rew, Polynomial.coeff_C_mul]
  refine rat_is_int_of_padic (fun q hq_prime => ?_)
  have : Fact q.Prime := ⟨hq_prime⟩
  by_cases hqb : q ∣ b
  · -- Case 1: q ∣ b
    have hq_mem : q ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hqb, hb_pos.ne'⟩
    have hdiv_qm1 : (q - 1) ∣ Wn := dvd_mul_of_dvd_right (hpm1 θ hθ q hq_mem) _
    have hval_fac : padicValNat q facDen ≤ Wn / (q - 1) := by
      dsimp only [facDen]
      rw [Nat.padicValNat_def, ← Nat.factorization_def _ hq_prime, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul, Nat.factorization_def _ hq_prime, ← Nat.padicValNat_def]
      have h1 := sub_one_mul_padicValNat_factorial_le q (n / q_r) hq_prime
      have h2 : (q - 1) * ((2 * p_r + q_r) * padicValNat q (Nat.factorial (n / q_r))) ≤ Wn := by
        dsimp only [Wn]
        calc (q - 1) * ((2 * p_r + q_r) * padicValNat q (Nat.factorial (n / q_r)))
            = (2 * p_r + q_r) * ((q - 1) * padicValNat q (Nat.factorial (n / q_r))) := by ring
          _ ≤ (2 * p_r + q_r) * (n / q_r) := Nat.mul_le_mul_left _ h1
      have hq1 : 0 < q - 1 := by have := hq_prime.two_le; omega
      exact (Nat.le_div_iff_mul_le hq1).mpr (by rw [mul_comm]; exact h2)
    have hval_pProd : Wn / (q - 1) ≤ padicValNat q pProd := by
      have hdvd_p : q ^ (Wn / (q - 1)) ∣ pProd := Finset.dvd_prod_of_mem _ hq_mem
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le hpProd_pos.ne').mp hdvd_p
    have hpi_ratio : IsPadicInt q ((pProd : ℚ) / (facDen : ℚ)) := by
      right
      rw [padicValRat.div (by exact_mod_cast hpProd_pos.ne') (by exact_mod_cast hfacDen_pos.ne'),
        padicValRat.of_nat, padicValRat.of_nat, ← Nat.padicValNat_def, ← Nat.padicValNat_def]
      omega
    have hcoeff_int : ∃ z : ℤ,
        (∏ j ∈ Finset.range Wn, (Polynomial.C (b : ℚ) * Polynomial.X + Polynomial.C (c_int j : ℚ))).coeff l =
          (z : ℚ) := by
      rw [prod_linear_coeff_eq]
      refine ⟨∑ T ∈ (Finset.range Wn).powersetCard l, (b : ℤ) ^ l * ∏ j ∈ Finset.range Wn \ T, c_int j, ?_⟩
      push_cast; rfl
    obtain ⟨z, hz⟩ := hcoeff_int
    rw [hz]
    have hrearr : (Nat.lcmUpto n : ℚ) ^ l * ((pProd : ℚ) / (facDen : ℚ) * (z : ℚ)) =
        ((pProd : ℚ) / (facDen : ℚ)) * ((Nat.lcmUpto n : ℚ) ^ l * (z : ℚ)) := by ring
    rw [hrearr]
    exact isPadicInt_mul hpi_ratio (isPadicInt_mul (by
      simpa using isPadicInt_nat q ((Nat.lcmUpto n) ^ l)) (isPadicInt_int q z))
  · -- Case 2: ¬ (q ∣ b)
    rw [prod_linear_coeff_eq, Finset.mul_sum, Finset.mul_sum]
    refine isPadicInt_sum (fun T hT => ?_)
    set PT : ℤ := ∏ j ∈ Finset.range Wn \ T, c_int j
    by_cases hPT0 : PT = 0
    · left
      have hPT0' : (∏ j ∈ Finset.range Wn \ T, (c_int j : ℚ)) = 0 := by exact_mod_cast hPT0
      rw [hPT0', mul_zero, mul_zero, mul_zero]
    · -- PT != 0: partition range Wn \ T into l + 1 consecutive blocks
      obtain ⟨starts, lens, hsum_lens, hprod_blocks⟩ := sdiff_range_blocks Wn l T hT
      have hPT_eq : PT = ∏ i : Fin (l + 1), ∏ r ∈ Finset.range (lens i),
          ((a - (b : ℤ) * ((k + rn : ℕ) : ℤ) + (b : ℤ) * (starts i : ℤ)) + (b : ℤ) * (r : ℤ)) := by
        dsimp only [PT]
        rw [hprod_blocks c_int]
        refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun r _ => ?_))
        dsimp only [c_int]; push_cast; ring
      have hblock_ne : ∀ i : Fin (l + 1),
          (∏ r ∈ Finset.range (lens i),
            ((a - (b : ℤ) * ((k + rn : ℕ) : ℤ) + (b : ℤ) * (starts i : ℤ)) + (b : ℤ) * (r : ℤ))) ≠ 0 := by
        intro i h0
        exact hPT0 (hPT_eq.trans (Finset.prod_eq_zero (Finset.mem_univ i) h0))
      have hval_PT_sum : padicValInt q PT =
          ∑ i : Fin (l + 1), padicValInt q
            (∏ r ∈ Finset.range (lens i),
              ((a - (b : ℤ) * ((k + rn : ℕ) : ℤ) + (b : ℤ) * (starts i : ℤ)) + (b : ℤ) * (r : ℤ))) := by
        rw [hPT_eq]
        have hprod_fin : ∀ (S : Finset (Fin (l + 1))) (g : Fin (l + 1) → ℤ),
            (∀ i ∈ S, g i ≠ 0) → padicValInt q (∏ i ∈ S, g i) = ∑ i ∈ S, padicValInt q (g i) := by
          intro S g hg
          induction S using Finset.induction_on with
          | empty => simp
          | insert x U hx ih =>
            rw [Finset.prod_insert hx, Finset.sum_insert hx]
            have hxne := hg x (Finset.mem_insert_self x U)
            have hUne : (∏ i ∈ U, g i) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr (fun i hi => hg i (Finset.mem_insert_of_mem hi))
            rw [padicValInt.mul hxne hUne, ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]
        exact hprod_fin Finset.univ _ (fun i _ => hblock_ne i)
      have hndvd_int : ¬ ((q : ℤ) ∣ (b : ℤ)) := fun hd => hqb (Int.natCast_dvd_natCast.mp hd)
      have hval_PT_ge : ∑ i : Fin (l + 1), padicValNat q (Nat.factorial (lens i)) ≤ padicValInt q PT := by
        rw [hval_PT_sum]
        exact Finset.sum_le_sum (fun i _ => consecutive_prod_padic hq_prime hndvd_int (hblock_ne i))
      -- Bound padicValNat q facDen <= padicValInt q PT + l * padicValNat q (Nat.lcmUpto n)
      have hkey : padicValNat q facDen ≤ padicValInt q PT + l * padicValNat q (Nat.lcmUpto n) := by
        rw [padicValNat_lcmUpto q n hq_prime]
        dsimp only [facDen]
        rw [Nat.padicValNat_def, ← Nat.factorization_def _ hq_prime, Nat.factorization_pow,
          Finsupp.smul_apply, smul_eq_mul, Nat.factorization_def _ hq_prime, ← Nat.padicValNat_def,
          padicValNat_factorial_eq q (n / q_r) hq_prime]
        set K := Nat.log q n
        have hlog_le : Nat.log q (n / q_r) ≤ K := Nat.log_mono_right (Nat.div_le_self n q_r)
        have hfac_le_K : (2 * p_r + q_r) * ∑ m ∈ Finset.Icc 1 (Nat.log q (n / q_r)), (n / q_r) / q ^ m ≤
            ∑ m ∈ Finset.Icc 1 K, Wn / q ^ m := by
          rw [Finset.mul_sum]
          have hsub : Finset.Icc 1 (Nat.log q (n / q_r)) ⊆ Finset.Icc 1 K :=
            Finset.Icc_subset_Icc_right hlog_le
          refine le_trans (Finset.sum_le_sum_of_subset hsub) (Finset.sum_le_sum (fun m _ => ?_))
          have h1 : q ^ m * ((n / q_r) / q ^ m) ≤ n / q_r := Nat.mul_div_le _ _
          have h2 : q ^ m * ((2 * p_r + q_r) * ((n / q_r) / q ^ m)) ≤ Wn := by
            dsimp only [Wn]
            calc q ^ m * ((2 * p_r + q_r) * ((n / q_r) / q ^ m))
                = (2 * p_r + q_r) * (q ^ m * ((n / q_r) / q ^ m)) := by ring
              _ ≤ (2 * p_r + q_r) * (n / q_r) := Nat.mul_le_mul_left _ h1
          exact (Nat.le_div_iff_mul_le (pow_pos hq_prime.pos m)).mpr (by rw [mul_comm]; exact h2)
        have hstep_m : ∀ m ∈ Finset.Icc 1 K,
            Wn / q ^ m ≤ (∑ i : Fin (l + 1), lens i / q ^ m) + l := by
          intro m _
          set M := q ^ m
          have hM_pos : 1 ≤ M := Nat.one_le_pow m q hq_prime.pos
          have hrem : ∀ i : Fin (l + 1), lens i ≤ M * (lens i / M) + (M - 1) := by
            intro i
            have h1 := Nat.div_add_mod (lens i) M
            have h2 := Nat.mod_lt (lens i) hM_pos
            omega
          have hsum_rem : Wn - l ≤ M * (∑ i : Fin (l + 1), lens i / M) + (l + 1) * (M - 1) := by
            calc Wn - l = ∑ i : Fin (l + 1), lens i := hsum_lens.symm
              _ ≤ ∑ i : Fin (l + 1), (M * (lens i / M) + (M - 1)) := Finset.sum_le_sum (fun i _ => hrem i)
              _ = M * (∑ i : Fin (l + 1), lens i / M) + (l + 1) * (M - 1) := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          have hQ : M * (Wn / M) ≤ Wn := Nat.mul_div_le Wn M
          have hlW : l ≤ Wn := by
            have := (Finset.mem_powersetCard.mp hT).2
            rw [← this, ← Finset.card_range Wn]
            exact Finset.card_le_card (Finset.mem_powersetCard.mp hT).1
          by_contra hlt
          push Not at hlt
          have hle1 : (∑ i : Fin (l + 1), lens i / M) + l + 1 ≤ Wn / M := by omega
          have hmul_le : M * ((∑ i : Fin (l + 1), lens i / M) + l + 1) ≤ M * (Wn / M) :=
            Nat.mul_le_mul_left M hle1
          have hexp1 : M * ((∑ i : Fin (l + 1), lens i / M) + l + 1) =
              M * (∑ i : Fin (l + 1), lens i / M) + l * M + M := by ring
          have hexp2 : (l + 1) * (M - 1) + l = l * M + M - 1 := by
            have h1 : (l + 1) * (M - 1) + (l + 1) = (l + 1) * M := by
              rw [← mul_add_one, Nat.sub_add_cancel hM_pos]
            have h2 : (l + 1) * M = l * M + M := by ring
            omega
          omega
        have hsum_blocks : ∑ m ∈ Finset.Icc 1 K, (∑ i : Fin (l + 1), lens i / q ^ m) ≤
            ∑ i : Fin (l + 1), padicValNat q (Nat.factorial (lens i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [padicValNat_factorial_eq q (lens i) hq_prime]
          have hle_zero : ∀ m ∈ Finset.Icc 1 K, m ∉ Finset.Icc 1 (Nat.log q (lens i)) →
              lens i / q ^ m = 0 := by
            intro m hm hnot
            rw [Finset.mem_Icc] at hm hnot
            have hgt : Nat.log q (lens i) < m := by omega
            exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hq_prime.one_lt hgt)
          have hinter : (∑ m ∈ Finset.Icc 1 K, lens i / q ^ m) =
              ∑ m ∈ (Finset.Icc 1 K) ∩ (Finset.Icc 1 (Nat.log q (lens i))), lens i / q ^ m := by
            refine (Finset.sum_subset Finset.inter_subset_left (fun m hm hnot => ?_)).symm
            exact hle_zero m hm (fun h => hnot (Finset.mem_inter.mpr ⟨hm, h⟩))
          rw [hinter]
          exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
        calc (2 * p_r + q_r) * ∑ m ∈ Finset.Icc 1 (Nat.log q (n / q_r)), (n / q_r) / q ^ m
            ≤ ∑ m ∈ Finset.Icc 1 K, Wn / q ^ m := hfac_le_K
          _ ≤ ∑ m ∈ Finset.Icc 1 K, ((∑ i : Fin (l + 1), lens i / q ^ m) + l) :=
                Finset.sum_le_sum hstep_m
          _ = (∑ m ∈ Finset.Icc 1 K, ∑ i : Fin (l + 1), lens i / q ^ m) + l * K := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]; simp [Nat.mul_comm]
          _ ≤ (∑ i : Fin (l + 1), padicValNat q (Nat.factorial (lens i))) + l * K :=
                Nat.add_le_add_right hsum_blocks _
          _ ≤ padicValInt q PT + l * K := Nat.add_le_add_right hval_PT_ge _
      -- Conclude PadicInt q
      right
      have hPT_cast : (∏ j ∈ Finset.range Wn \ T, (c_int j : ℚ)) = (PT : ℚ) := by
        dsimp only [PT]; push_cast; rfl
      rw [hPT_cast]
      have hrearr : (Nat.lcmUpto n : ℚ) ^ l * ((pProd : ℚ) / (facDen : ℚ) * ((b : ℚ) ^ l * (PT : ℚ))) =
          ((Nat.lcmUpto n : ℚ) ^ l * (pProd : ℚ) * (b : ℚ) ^ l * (PT : ℚ)) / (facDen : ℚ) := by
        ring
      rw [hrearr]
      have hnum_ne : (Nat.lcmUpto n : ℚ) ^ l * (pProd : ℚ) * (b : ℚ) ^ l * (PT : ℚ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
        · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.lcmUpto_pos n).ne')
        · exact Nat.cast_ne_zero.mpr hpProd_pos.ne'
        · exact pow_ne_zero _ hb_ne
        · exact Int.cast_ne_zero.mpr hPT0
      rw [padicValRat.div hnum_ne (by exact_mod_cast hfacDen_pos.ne')]
      have hne1 : (Nat.lcmUpto n : ℚ) ^ l ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.lcmUpto_pos n).ne')
      have hne2 : (pProd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpProd_pos.ne'
      have hne3 : (b : ℚ) ^ l ≠ 0 := pow_ne_zero _ hb_ne
      have hne4 : (PT : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hPT0
      rw [padicValRat.mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4,
        padicValRat.mul (mul_ne_zero hne1 hne2) hne3,
        padicValRat.mul hne1 hne2,
        padicValRat.pow, padicValRat.pow,
        padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat,
        padicValRat.of_int, padicValRat.of_nat,
        ← Nat.padicValNat_def, ← Nat.padicValNat_def, ← Nat.padicValNat_def, ← Nat.padicValNat_def]
      have hkey_z : (padicValNat q facDen : ℤ) ≤
          (padicValInt q PT : ℤ) + (l : ℤ) * (padicValNat q (Nat.lcmUpto n) : ℤ) := by
        exact_mod_cast hkey
      have hnn1 : (0 : ℤ) ≤ (padicValNat q pProd : ℤ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℤ) ≤ (l : ℤ) * (padicValNat q b : ℤ) := by positivity
      linarith

lemma ari_F_tilde {F : Finset ℚ} {q_r p_r n k : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n)
    {θ : ℚ} (hθ : θ ∈ F) :
    IsScaledInt (Nat.lcmUpto n) ((F_tilde q_r p_r n θ).comp (Polynomial.X - Polynomial.C (k : ℚ))) := by
  unfold F_tilde
  split_ifs with h1
  · rw [Polynomial.mul_comp]
    refine isScaledInt_mul ?_ (ari_F_poly hq hp hn1 hdvd hθ)
    have heq : (Polynomial.X - Polynomial.C ((p_r * (n / q_r) : ℕ) : ℚ)).comp
        (Polynomial.X - Polynomial.C (k : ℚ)) =
        Polynomial.X + Polynomial.C ((-((k + p_r * (n / q_r) : ℕ) : ℤ) : ℤ) : ℚ) := by
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hC : Polynomial.C ((-((k + p_r * (n / q_r) : ℕ) : ℤ) : ℤ) : ℚ) =
          -(Polynomial.C (k : ℚ) + Polynomial.C ((p_r * (n / q_r) : ℕ) : ℚ)) := by
        rw [Int.cast_neg, Int.cast_natCast, Nat.cast_add, map_neg, map_add]
      rw [hC]; ring
    rw [heq]
    exact isScaledInt_X_add_int _ _
  · exact ari_F_poly hq hp hn1 hdvd hθ

/- Product identity for pfConst s n k when s is odd -/

lemma pfConst_eq_fac_pow {s n k : ℕ} (hs_odd : Odd s) (hk : k ≤ n) :
    pfConst s n k = ((Nat.factorial k * Nat.factorial (n - k) : ℕ) : ℚ) ^ (s + 1) := by
  have heven : Even (s + 1) := hs_odd.add_one
  unfold pfConst
  have hsplit : (Finset.range (n + 1)).erase k =
      Finset.range k ∪ Finset.Icc (k + 1) n := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Icc (k + 1) n) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [Finset.mem_range] at hj1; rw [Finset.mem_Icc] at hj2; omega
  rw [hsplit, Finset.prod_union hdisj, Nat.cast_mul, mul_pow]
  congr 1
  · have h1 : (∏ j ∈ Finset.range k, ((j : ℚ) - (k : ℚ)) ^ (s + 1)) =
        (∏ j ∈ Finset.range k, ((k - j : ℕ) : ℚ)) ^ (s + 1) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have hsub : (j : ℚ) - (k : ℚ) = -((k - j : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega : j ≤ k)]; ring
      rw [hsub, heven.neg_pow]
    rw [h1]; congr 1
    have hbij : (∏ j ∈ Finset.range k, ((k - j : ℕ) : ℚ)) =
        ∏ r ∈ Finset.Icc 1 k, (r : ℚ) := by
      refine Finset.prod_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j1 hj1 j2 hj2 h; rw [Finset.mem_range] at hj1 hj2; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hfac : ∀ m : ℕ, (∏ r ∈ Finset.Icc 1 m, (r : ℚ)) = (Nat.factorial m : ℚ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]
    exact hfac k
  · have h2 : (∏ j ∈ Finset.Icc (k + 1) n, ((j : ℚ) - (k : ℚ)) ^ (s + 1)) =
        (∏ j ∈ Finset.Icc (k + 1) n, ((j - k : ℕ) : ℚ)) ^ (s + 1) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun j hj => ?_)
      rw [Finset.mem_Icc] at hj
      rw [Nat.cast_sub (by omega : k ≤ j)]
    rw [h2]; congr 1
    have hbij : (∏ j ∈ Finset.Icc (k + 1) n, ((j - k : ℕ) : ℚ)) =
        ∏ r ∈ Finset.Icc 1 (n - k), (r : ℚ) := by
      refine Finset.prod_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 h; rw [Finset.mem_Icc] at hj1 hj2; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hfac : ∀ m : ℕ, (∏ r ∈ Finset.Icc 1 m, (r : ℚ)) = (Nat.factorial m : ℚ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]
    exact hfac (n - k)

/- LemmaAri part 1: d_n^(s+1-i) * a_{i,k} in Z, and d_n^(s+1-i) * rho_i in Z -/

lemma ari_a_ik {F : Finset ℚ} {q_r p_r s n i k : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hs_odd : Odd s)
    (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n)
    (hk : k ≤ n) :
    ∃ z : ℤ, ((Nat.lcmUpto n : ℚ) ^ (s + 1 - i)) * pfA (P_num F q_r p_r s n) s n i k = (z : ℚ) := by
  unfold pfA pfQ P_num
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
  have hconst : Polynomial.C (pfConst s n k)⁻¹ * Polynomial.C ((Nat.factorial n : ℚ) ^ (s + 1)) =
      Polynomial.C (((Nat.choose n k : ℕ) : ℚ) ^ (s + 1)) := by
    rw [← map_mul, pfConst_eq_fac_pow hs_odd hk]
    congr 1
    rw [← inv_pow, ← mul_pow]
    congr 1
    have hch := Nat.choose_mul_factorial_mul_factorial hk
    have hne : ((Nat.factorial k * Nat.factorial (n - k) : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero (n - k)))
    have hch_q : ((Nat.choose n k : ℕ) : ℚ) * ((Nat.factorial k * Nat.factorial (n - k) : ℕ) : ℚ) =
        (Nat.factorial n : ℚ) := by
      exact_mod_cast (by rw [← mul_assoc]; exact hch)
    field_simp [hne]
    linarith
  have hrearr :
      Polynomial.C (pfConst s n k)⁻¹ *
        (Polynomial.C ((Nat.factorial n : ℚ) ^ (s + 1)) *
          ∏ θ ∈ F, (F_tilde q_r p_r n θ).comp (Polynomial.X - Polynomial.C (k : ℚ))) *
        ∏ j ∈ (Finset.range (n + 1)).erase k,
          geomPoly (((j : ℚ) - (k : ℚ))⁻¹) s ^ (s + 1) =
      Polynomial.C (((Nat.choose n k : ℕ) : ℚ) ^ (s + 1)) *
        ((∏ θ ∈ F, (F_tilde q_r p_r n θ).comp (Polynomial.X - Polynomial.C (k : ℚ))) *
          ∏ j ∈ (Finset.range (n + 1)).erase k,
            geomPoly (((j : ℚ) - (k : ℚ))⁻¹) s ^ (s + 1)) := by
    rw [← hconst]; ring
  rw [hrearr, Polynomial.coeff_C_mul]
  have hscaled : IsScaledInt (Nat.lcmUpto n)
      ((∏ θ ∈ F, (F_tilde q_r p_r n θ).comp (Polynomial.X - Polynomial.C (k : ℚ))) *
        ∏ j ∈ (Finset.range (n + 1)).erase k,
          geomPoly (((j : ℚ) - (k : ℚ))⁻¹) s ^ (s + 1)) := by
    refine isScaledInt_mul (isScaledInt_prod (fun θ hθ => ari_F_tilde hq hp hn1 hdvd hθ))
      (isScaledInt_prod (fun j hj => ?_))
    have ⟨hne, hjr⟩ := Finset.mem_erase.mp hj
    rw [Finset.mem_range] at hjr
    exact isScaledInt_pow (isScaledInt_geomPoly (by omega) hk hne) (s + 1)
  obtain ⟨z0, hz0⟩ := hscaled (s + 1 - i)
  refine ⟨(((Nat.choose n k : ℕ) : ℤ) ^ (s + 1)) * z0, ?_⟩
  push_cast
  linear_combination ((Nat.choose n k : ℕ) : ℚ) ^ (s + 1) * hz0

lemma ari_rho_i {F : Finset ℚ} {q_r p_r s n i : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hs_odd : Odd s)
    (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n) :
    ∃ z : ℤ, ((Nat.lcmUpto n : ℚ) ^ (s + 1 - i)) * rho_i F q_r p_r s n i = (z : ℚ) := by
  unfold rho_i
  rw [Finset.mul_sum]
  refine finset_sum_isInt (fun k hk => ?_)
  exact ari_a_ik (F := F) (i := i) hq hp hs_odd hn1 hdvd (by rw [Finset.mem_range] at hk; omega)

/- Strict ultrametric helper for Sprang's Lemma -/

lemma padicValRat_add_eq_left {q : ℕ} [Fact q.Prime] {x y : ℚ}
    (hx : x ≠ 0) (_hy : y ≠ 0) (hlt : padicValRat q x < padicValRat q y) :
    x + y ≠ 0 ∧ padicValRat q (x + y) = padicValRat q x := by
  have hne : x + y ≠ 0 := by
    intro h0
    have hyx : y = -x := eq_neg_of_add_eq_zero_right h0
    rw [hyx, padicValRat.neg] at hlt
    omega
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hx_eq : x = (x + y) + (-y) := by ring
    have hmin := padicValRat.min_le_padicValRat_add (p := q) (q := x + y) (r := -y) (by rwa [← hx_eq])
    rw [← hx_eq, padicValRat.neg] at hmin
    omega
  · have hmin := padicValRat.min_le_padicValRat_add (p := q) hne
    omega

/- LemmaAri part 2 (Sprang's Lemma): d_{n+1}^(s+1) * rho_{0, theta} in Z -/

lemma ari_rho_0 {F : Finset ℚ} (hF : GoodZeroSet F) {q_r p_r s n : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hs_odd : Odd s)
    (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n)
    (hdeg : 1 + (2 * p_r + q_r) * (n / q_r) * F.card + 2 ≤ (s + 1) * (n + 1))
    {θ : ℚ} (hθ : θ ∈ F) :
    ∃ z : ℤ, ((Nat.lcmUpto (n + 1) : ℚ) ^ (s + 1)) * rho_0 F q_r p_r s n θ = (z : ℚ) := by
  set D := Nat.lcmUpto (n + 1)
  have hD_pos : 0 < D := Nat.lcmUpto_pos (n + 1)
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hdn_dvd_D : Nat.lcmUpto n ∣ D := nat_lcmUpto_dvd_succ n
  set P := P_num F q_r p_r s n
  have hP_deg : P.natDegree < (s + 1) * (n + 1) :=
    lt_of_le_of_lt (P_num_natDegree_le F hF q_r p_r s n) (by omega)
  have hzero : ∀ k ∈ Finset.range (n + 1), P.eval (-(k : ℚ)) = 0 :=
    fun k hk => P_num_eval_neg_nat hF hq hp hn1 hdvd hk
  have ha_D_int : ∀ k ≤ n, ∀ i : ℕ,
      ∃ z : ℤ, (D : ℚ) ^ (s + 1 - i) * pfA P s n i k = (z : ℚ) := by
    intro k hk i
    obtain ⟨z0, hz0⟩ := ari_a_ik (F := F) hq hp hs_odd hn1 hdvd hk
    obtain ⟨m, hm⟩ := hdn_dvd_D
    refine ⟨(m : ℤ) ^ (s + 1 - i) * z0, ?_⟩
    have hm_q : (D : ℚ) = (Nat.lcmUpto n : ℚ) * (m : ℚ) := by exact_mod_cast hm
    rw [hm_q, mul_pow]
    push_cast
    linear_combination (m : ℚ) ^ (s + 1 - i) * hz0
  unfold rho_0
  rw [mul_neg, Finset.mul_sum]
  refine rat_is_int_of_padic (fun q hq_prime => ?_)
  have : Fact q.Prime := ⟨hq_prime⟩
  refine isPadicInt_neg (isPadicInt_sum (fun k hk => ?_))
  rw [Finset.mul_sum]
  refine isPadicInt_sum (fun l hl => ?_)
  rw [Finset.mem_range] at hk hl
  have hkn : k ≤ n := by omega
  have hlk : l ≤ k := by omega
  have hθ_pos : (0 : ℚ) < θ := hF.pos θ hθ
  have hlθ_pos : (0 : ℚ) < (l : ℚ) + θ := by positivity
  have hlθ_ne : (l : ℚ) + θ ≠ 0 := ne_of_gt hlθ_pos
  have hterm_padic : ∀ j ≤ n, ∀ x : ℚ, x ≠ 0 →
      padicValRat q x ≤ (padicValNat q D : ℤ) →
      IsPadicInt q ((D : ℚ) ^ (s + 1) * ∑ i ∈ Finset.Icc 1 s, pfA P s n i j / x ^ i) := by
    intro j hj x hx hle
    rw [Finset.mul_sum]
    refine isPadicInt_sum (fun i hi => ?_)
    rw [Finset.mem_Icc] at hi
    obtain ⟨z, hz⟩ := ha_D_int j hj i
    have hsplit : (D : ℚ) ^ (s + 1) * (pfA P s n i j / x ^ i) =
        ((D : ℚ) ^ (s + 1 - i) * pfA P s n i j) * (((D : ℚ) / x) ^ i) := by
      have hpow : (D : ℚ) ^ (s + 1) = (D : ℚ) ^ (s + 1 - i) * (D : ℚ) ^ i := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, div_pow]; ring
    rw [hsplit, hz]
    refine isPadicInt_mul (isPadicInt_int q z) ?_
    right
    rw [padicValRat.pow, padicValRat.div hD_ne hx, padicValRat.of_nat, ← Nat.padicValNat_def]
    nlinarith
  by_cases hle : padicValRat q ((l : ℚ) + θ) ≤ (padicValNat q D : ℤ)
  · exact hterm_padic k hkn ((l : ℚ) + θ) hlθ_ne hle
  · push Not at hle
    have hθ_ne1 : θ ≠ 1 := by
      intro h1
      subst h1
      have hdvd : l + 1 ∣ D := nat_dvd_lcmUpto (by omega) (by omega)
      have hval_le : padicValNat q (l + 1) ≤ padicValNat q D := by
        rw [Nat.padicValNat_def, Nat.padicValNat_def]
        exact (multiplicity_dvd_iff_le hD_pos.ne').mp (dvd_trans (pow_multiplicity_dvd q (l + 1)) hdvd)
      have hcast : (l : ℚ) + 1 = ((l + 1 : ℕ) : ℚ) := by push_cast; rfl
      rw [hcast, padicValRat.of_nat, ← Nat.padicValNat_def] at hle
      omega
    set t0 : ℚ := (l : ℚ) - (k : ℚ) + θ
    have ht0_ne : ∀ j ∈ Finset.range (n + 1), t0 + (j : ℚ) ≠ 0 := by
      intro j _ h0
      have hθ_int : θ = ((k : ℤ) - (l : ℤ) - (j : ℤ) : ℚ) := by
        dsimp only [t0] at h0; push_cast; linarith
      have hθ_lt1 : θ < 1 := lt_of_le_of_ne (hF.le_one θ hθ) hθ_ne1
      have h1 : (0 : ℤ) < (k : ℤ) - (l : ℤ) - (j : ℤ) := by exact_mod_cast (hθ_int ▸ hθ_pos)
      have h2 : ((k : ℤ) - (l : ℤ) - (j : ℤ)) < 1 := by exact_mod_cast (hθ_int ▸ hθ_lt1)
      omega
    have hP_zero : P.eval t0 = 0 := P_num_eval_sprang_zero hF hq hp hn1 hdvd hθ hθ_ne1 hlk hkn
    have hpf0 : ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 s,
        pfA P s n i j / (t0 + (j : ℚ)) ^ i = 0 := by
      rw [← pf_eval_rat P s n hP_deg hzero t0 ht0_ne, hP_zero, zero_div]
    have hsplit_k : (∑ i ∈ Finset.Icc 1 s, pfA P s n i k / ((l : ℚ) + θ) ^ i) =
        - ∑ j ∈ (Finset.range (n + 1)).erase k, ∑ i ∈ Finset.Icc 1 s,
            pfA P s n i j / (t0 + (j : ℚ)) ^ i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : k < n + 1))] at hpf0
      have htk : t0 + (k : ℚ) = (l : ℚ) + θ := by dsimp only [t0]; ring
      rw [htk] at hpf0
      exact eq_neg_of_add_eq_zero_left hpf0
    rw [hsplit_k, mul_neg, Finset.mul_sum]
    refine isPadicInt_neg (isPadicInt_sum (fun j hj => ?_))
    have ⟨hjk, hjr⟩ := Finset.mem_erase.mp hj
    rw [Finset.mem_range] at hjr
    have hjn : j ≤ n := by omega
    have hjk_ne : ((j : ℚ) - (k : ℚ)) ≠ 0 := by
      intro h; exact hjk (Nat.cast_injective (sub_eq_zero.mp h))
    have hval_jk_le : padicValRat q ((j : ℚ) - (k : ℚ)) ≤ (padicValNat q D : ℤ) := by
      have hdist1 : 1 ≤ j.dist k := by
        unfold Nat.dist; omega
      have hdistn : j.dist k ≤ n + 1 := by unfold Nat.dist; omega
      have hdvd : j.dist k ∣ D := nat_dvd_lcmUpto hdist1 hdistn
      have hval_nat : padicValNat q (j.dist k) ≤ padicValNat q D := by
        rw [Nat.padicValNat_def, Nat.padicValNat_def]
        exact (multiplicity_dvd_iff_le hD_pos.ne').mp (dvd_trans (pow_multiplicity_dvd q (j.dist k)) hdvd)
      have heq_abs : padicValRat q ((j : ℚ) - (k : ℚ)) = (padicValNat q (j.dist k) : ℤ) := by
        by_cases hkj : k ≤ j
        · have hsub : (j : ℚ) - (k : ℚ) = ((j.dist k : ℕ) : ℚ) := by
            have hd : j.dist k = j - k := by unfold Nat.dist; omega
            rw [hd, Nat.cast_sub hkj]
          rw [hsub, padicValRat.of_nat, ← Nat.padicValNat_def]
        · have hsub : (j : ℚ) - (k : ℚ) = -((j.dist k : ℕ) : ℚ) := by
            have hd : j.dist k = k - j := by unfold Nat.dist; omega
            rw [hd, Nat.cast_sub (by omega : j ≤ k)]; ring
          rw [hsub, padicValRat.neg, padicValRat.of_nat, ← Nat.padicValNat_def]
      rw [heq_abs]; exact_mod_cast hval_nat
    have ht0j_eq : t0 + (j : ℚ) = ((j : ℚ) - (k : ℚ)) + ((l : ℚ) + θ) := by
      dsimp only [t0]; ring
    have hultra := padicValRat_add_eq_left hjk_ne hlθ_ne (lt_of_le_of_lt hval_jk_le hle)
    rw [← ht0j_eq] at hultra
    exact hterm_padic j hjn (t0 + (j : ℚ)) hultra.1 (hultra.2.symm ▸ hval_jk_le)

/-
  Stage 3 (Parts 5 & 6) of Audit.A1638.claim_1:
  Part 5: Elementary Stirling, Proposition 4.2(1), rising-factorial bounds, and LemmaAna.
  Part 6: Generalized Vandermonde invertibility via Rolle's theorem and integer weights.
-/

/- Part 5A: Elementary Stirling bounds and rising-factorial estimates -/

lemma prod_le_prod_real {α : Type*} {s : Finset α} {f g : α → ℝ}
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hle : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := h0 a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ x ∈ t, f x := Finset.prod_nonneg (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
    have hga : 0 ≤ g a := le_trans hfa (hle a (Finset.mem_insert_self a t))
    exact mul_le_mul (hle a (Finset.mem_insert_self a t))
      (ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx)) (fun x hx => hle x (Finset.mem_insert_of_mem hx)))
      hft hga

lemma elem_stirling_bounds (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) / Real.exp 1) ^ N ≤ (Nat.factorial N : ℝ) ∧
    (Nat.factorial N : ℝ) ≤ Real.exp 1 * (N : ℝ) * ((N : ℝ) / Real.exp 1) ^ N := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · constructor
      · simp only [zero_add, Nat.cast_one, pow_one, Nat.factorial_one]
        rw [div_le_one (Real.exp_pos 1)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      · simp only [zero_add, Nat.cast_one, pow_one, Nat.factorial_one, mul_one]
        rw [mul_div_cancel₀ _ (Real.exp_pos 1).ne']
    · set k := m' + 1
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have ⟨hlo, hhi⟩ := ih hk1
      have hpow_le_e : (1 + (k : ℝ)⁻¹) ^ k ≤ Real.exp 1 := by
        have h1 : 1 + (k : ℝ)⁻¹ ≤ Real.exp ((k : ℝ)⁻¹) := by
          linarith [Real.add_one_le_exp ((k : ℝ)⁻¹)]
        calc (1 + (k : ℝ)⁻¹) ^ k
            ≤ (Real.exp ((k : ℝ)⁻¹)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
          _ = Real.exp ((k : ℝ) * (k : ℝ)⁻¹) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by rw [mul_inv_cancel₀ hk_pos.ne']
      have he_le_pow : Real.exp 1 ≤ (1 + (k : ℝ)⁻¹) ^ (k + 1) := by
        have hratio_pos : 0 < (k : ℝ) / ((k : ℝ) + 1) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(((k : ℝ) + 1)⁻¹) := by
          field_simp [hk1_pos.ne']; ring
        rw [hsub] at hlog
        have h1 : 1 ≤ ((k : ℝ) + 1) * (-Real.log ((k : ℝ) / ((k : ℝ) + 1))) := by
          have := mul_le_mul_of_nonneg_left (neg_le_neg hlog) (le_of_lt hk1_pos)
          rw [neg_neg, mul_inv_cancel₀ hk1_pos.ne'] at this
          exact this
        have hlog_inv : -Real.log ((k : ℝ) / ((k : ℝ) + 1)) = Real.log (1 + (k : ℝ)⁻¹) := by
          rw [← Real.log_inv, inv_div]
          congr 1
          field_simp [hk_pos.ne']
        rw [hlog_inv] at h1
        have h2 : Real.exp 1 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * Real.log (1 + (k : ℝ)⁻¹)) := by
          rw [Nat.cast_add, Nat.cast_one]
          exact Real.exp_le_exp.mpr h1
        rwa [Real.exp_nat_mul, Real.exp_log (by positivity)] at h2
      have hratio_eq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + (k : ℝ)⁻¹ := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp [hk_pos.ne']
      constructor
      · have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [hfac, pow_succ']
        have hstep : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k =
            (1 + (k : ℝ)⁻¹) ^ k * ((k : ℝ) / Real.exp 1) ^ k := by
          rw [← mul_pow, ← hratio_eq]
          congr 1; field_simp [hk_pos.ne', he_pos.ne']
        rw [hstep]
        calc (((k + 1 : ℕ) : ℝ) / Real.exp 1) * ((1 + (k : ℝ)⁻¹) ^ k * ((k : ℝ) / Real.exp 1) ^ k)
            = ((k + 1 : ℕ) : ℝ) * (((1 + (k : ℝ)⁻¹) ^ k / Real.exp 1) * ((k : ℝ) / Real.exp 1) ^ k) := by
                ring
          _ ≤ ((k + 1 : ℕ) : ℝ) * (1 * (Nat.factorial k : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                refine mul_le_mul ((div_le_one he_pos).mpr hpow_le_e) hlo (by positivity) (by norm_num)
          _ = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by ring
      · have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [hfac]
        have hstep : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) =
            (1 + (k : ℝ)⁻¹) ^ (k + 1) * (((k : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / Real.exp 1)) := by
          rw [← pow_succ, ← mul_pow, ← hratio_eq]
          congr 1; field_simp [hk_pos.ne', he_pos.ne']
        calc ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)
            ≤ ((k + 1 : ℕ) : ℝ) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
                mul_le_mul_of_nonneg_left hhi (by positivity)
          _ = Real.exp 1 * ((k + 1 : ℕ) : ℝ) *
                (Real.exp 1 * (((k : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / Real.exp 1))) := by
                field_simp [he_pos.ne']
          _ ≤ Real.exp 1 * ((k + 1 : ℕ) : ℝ) *
                ((1 + (k : ℝ)⁻¹) ^ (k + 1) * (((k : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / Real.exp 1))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_right he_le_pow (by positivity)
          _ = Real.exp 1 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
                rw [hstep]

lemma prod_shift_ratio_bounds {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {α δ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.exp (-3 / (k : ℝ)) * (((k + M : ℕ) : ℝ) / (k : ℝ)) ^ δ ≤
      (∏ j ∈ Finset.range M, (((k + j : ℕ) : ℝ) + α + δ) / (((k + j : ℕ) : ℝ) + α)) ∧
    (∏ j ∈ Finset.range M, (((k + j : ℕ) : ℝ) + α + δ) / (((k + j : ℕ) : ℝ) + α)) ≤
      Real.exp (1 / (k : ℝ)) * (((k + M : ℕ) : ℝ) / (k : ℝ)) ^ δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkM_pos : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + M)
  have hprod_pos : ∀ j ∈ Finset.range M,
      0 < (((k + j : ℕ) : ℝ) + α + δ) / (((k + j : ℕ) : ℝ) + α) := by
    intro j _; positivity
  -- Take logs: log (prod) = sum log (1 + δ / (k + j + α))
  have hlog_eq : Real.log (∏ j ∈ Finset.range M,
        (((k + j : ℕ) : ℝ) + α + δ) / (((k + j : ℕ) : ℝ) + α)) =
      ∑ j ∈ Finset.range M, Real.log ((((k + j : ℕ) : ℝ) + α + δ) / (((k + j : ℕ) : ℝ) + α)) :=
    Real.log_prod (fun j hj => (hprod_pos j hj).ne')
  -- Bound each log term: δ / (k + j + 3) <= log (1 + δ / (k + j + α)) <= δ / (k + j)
  have hterm_lo : ∀ j ∈ Finset.range M,
      δ / ((k + j + 3 : ℕ) : ℝ) ≤
        Real.log ((((k + j : ℕ) : ℝ) + α + δ) / (((k + j : ℕ) : ℝ) + α)) := by
    intro j _
    set x := (((k + j : ℕ) : ℝ) + α)
    have hx_pos : 0 < x := by positivity
    have hinv_pos : 0 < x / (x + δ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hinv_pos
    have hneg : -Real.log (x / (x + δ)) = Real.log ((x + δ) / x) := by
      rw [← Real.log_inv, inv_div]
    have h1 : δ / (x + δ) ≤ Real.log ((x + δ) / x) := by
      have hsub : 1 - x / (x + δ) = δ / (x + δ) := by
        field_simp [(by positivity : x + δ ≠ 0)]; ring
      linarith [neg_le_neg hlog]
    refine le_trans ?_ h1
    have hx3 : x + δ ≤ ((k + j + 3 : ℕ) : ℝ) := by
      dsimp only [x]; push_cast; linarith
    exact div_le_div_of_nonneg_left hδ0 (by positivity) hx3
  have hterm_hi : ∀ j ∈ Finset.range M,
      Real.log ((((k + j : ℕ) : ℝ) + α + δ) / (((k + j : ℕ) : ℝ) + α)) ≤
        δ / ((k + j : ℕ) : ℝ) := by
    intro j _
    set x := (((k + j : ℕ) : ℝ) + α)
    have hx_pos : 0 < x := by positivity
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (x + δ) / x by positivity)
    have hsub : (x + δ) / x - 1 = δ / x := by field_simp [hx_pos.ne']; ring
    rw [hsub] at h1
    refine le_trans h1 ?_
    have hkj_pos : (0 : ℝ) < ((k + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + j)
    exact div_le_div_of_nonneg_left hδ0 hkj_pos (by dsimp only [x]; linarith)
  -- Compare harmonic sums with log via telescoping:
  -- 1/(m+1) <= log(m+1) - log(m) <= 1/m for m >= 1
  have htele_lo : ∀ a : ℕ, 1 ≤ a →
      Real.log (((a + M : ℕ) : ℝ) / (a : ℝ)) ≤ ∑ j ∈ Finset.range M, ((a + j : ℕ) : ℝ)⁻¹ := by
    intro a ha
    have hsum_log : Real.log (((a + M : ℕ) : ℝ) / (a : ℝ)) =
        ∑ j ∈ Finset.range M, (Real.log ((a + (j + 1) : ℕ) : ℝ) - Real.log ((a + j : ℕ) : ℝ)) := by
      rw [Finset.sum_range_sub (fun j => Real.log ((a + j : ℕ) : ℝ)) M]
      rw [add_zero, Real.log_div (by exact_mod_cast (by omega : a + M ≠ 0))
        (by exact_mod_cast (by omega : a ≠ 0))]
    rw [hsum_log]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have haj_pos : (0 : ℝ) < ((a + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a + j)
    rw [← Real.log_div (by exact_mod_cast (by omega : a + (j + 1) ≠ 0)) haj_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (show 0 < ((a + (j + 1) : ℕ) : ℝ) / ((a + j : ℕ) : ℝ) by positivity)
    have hsub : ((a + (j + 1) : ℕ) : ℝ) / ((a + j : ℕ) : ℝ) - 1 = ((a + j : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp [haj_pos.ne']; ring
    linarith
  have htele_hi : ∀ a : ℕ, 1 ≤ a →
      (∑ j ∈ Finset.range M, ((a + j : ℕ) : ℝ)⁻¹) ≤
        ((a : ℝ)⁻¹) + Real.log (((a + M : ℕ) : ℝ) / (a : ℝ)) := by
    intro a ha
    rcases M with _ | M'
    · omega
    · rw [Finset.sum_range_succ']
      simp only [add_zero]
      rw [add_comm]
      have hsum_log : Real.log (((a + M' : ℕ) : ℝ) / (a : ℝ)) =
          ∑ j ∈ Finset.range M', (Real.log ((a + (j + 1) : ℕ) : ℝ) - Real.log ((a + j : ℕ) : ℝ)) := by
        rw [Finset.sum_range_sub (fun j => Real.log ((a + j : ℕ) : ℝ)) M']
        rw [add_zero, Real.log_div (by exact_mod_cast (by omega : a + M' ≠ 0))
          (by exact_mod_cast (by omega : a ≠ 0))]
      have hle1 : (∑ j ∈ Finset.range M', ((a + (j + 1) : ℕ) : ℝ)⁻¹) ≤
          Real.log (((a + M' : ℕ) : ℝ) / (a : ℝ)) := by
        rw [hsum_log]
        refine Finset.sum_le_sum (fun j _ => ?_)
        have haj_pos : (0 : ℝ) < ((a + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a + j)
        have haj1_pos : (0 : ℝ) < ((a + (j + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < a + (j + 1))
        have h1 := Real.log_le_sub_one_of_pos (show 0 < ((a + j : ℕ) : ℝ) / ((a + (j + 1) : ℕ) : ℝ) by positivity)
        have hsub : 1 - ((a + j : ℕ) : ℝ) / ((a + (j + 1) : ℕ) : ℝ) = ((a + (j + 1) : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [haj1_pos.ne']; ring
        have hlog_neg : -Real.log (((a + j : ℕ) : ℝ) / ((a + (j + 1) : ℕ) : ℝ)) =
            Real.log ((a + (j + 1) : ℕ) : ℝ) - Real.log ((a + j : ℕ) : ℝ) := by
          rw [Real.log_div haj_pos.ne' haj1_pos.ne']; ring
        linarith [neg_le_neg h1]
      have hle2 : Real.log (((a + M' : ℕ) : ℝ) / (a : ℝ)) ≤
          Real.log (((a + (M' + 1) : ℕ) : ℝ) / (a : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : a + M' ≤ a + (M' + 1))) (by positivity)
      linarith
  have hsum_lo : -3 / (k : ℝ) + δ * Real.log (((k + M : ℕ) : ℝ) / (k : ℝ)) ≤
      ∑ j ∈ Finset.range M, Real.log ((((k + j : ℕ) : ℝ) + α + δ) / (((k + j : ℕ) : ℝ) + α)) := by
    have h1 : δ * Real.log (((k + 3 + M : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ)) ≤
        ∑ j ∈ Finset.range M, Real.log ((((k + j : ℕ) : ℝ) + α + δ) / (((k + j : ℕ) : ℝ) + α)) := by
      calc δ * Real.log (((k + 3 + M : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ))
          ≤ δ * ∑ j ∈ Finset.range M, ((k + 3 + j : ℕ) : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left (htele_lo (k + 3) (by omega)) hδ0
        _ = ∑ j ∈ Finset.range M, δ / ((k + j + 3 : ℕ) : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [div_eq_mul_inv]; congr 2; exact_mod_cast (by omega : k + 3 + j = k + j + 3)
        _ ≤ _ := Finset.sum_le_sum hterm_lo
    refine le_trans ?_ h1
    have hlog_diff : Real.log (((k + M : ℕ) : ℝ) / (k : ℝ)) - 3 / (k : ℝ) ≤
        Real.log (((k + 3 + M : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ)) := by
      have hdiv_eq : (((k + 3 + M : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ)) / (((k + M : ℕ) : ℝ) / (k : ℝ)) =
          (((k + 3 + M : ℕ) : ℝ) / ((k + M : ℕ) : ℝ)) / (((k + 3 : ℕ) : ℝ) / (k : ℝ)) := by
        field_simp [hk_pos.ne', hkM_pos.ne',
          (by exact_mod_cast (by omega : k + 3 ≠ 0) : ((k + 3 : ℕ) : ℝ) ≠ 0)]
      have hge1 : 1 ≤ ((k + 3 + M : ℕ) : ℝ) / ((k + M : ℕ) : ℝ) := by
        rw [one_le_div hkM_pos]; exact_mod_cast (by omega : k + M ≤ k + 3 + M)
      have hlog1 : 0 ≤ Real.log (((k + 3 + M : ℕ) : ℝ) / ((k + M : ℕ) : ℝ)) :=
        Real.log_nonneg hge1
      have hlog2 : Real.log (((k + 3 : ℕ) : ℝ) / (k : ℝ)) ≤ 3 / (k : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < ((k + 3 : ℕ) : ℝ) / (k : ℝ) by positivity)
        have hsub : ((k + 3 : ℕ) : ℝ) / (k : ℝ) - 1 = 3 / (k : ℝ) := by
          push_cast; field_simp [hk_pos.ne']; ring
        linarith
      have hrew : Real.log (((k + 3 + M : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ)) -
          Real.log (((k + M : ℕ) : ℝ) / (k : ℝ)) =
          Real.log (((k + 3 + M : ℕ) : ℝ) / ((k + M : ℕ) : ℝ)) -
          Real.log (((k + 3 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [← Real.log_div (by positivity) (by positivity), hdiv_eq,
          Real.log_div (by positivity) (by positivity)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_diff hδ0
    have hδ3 : δ * (3 / (k : ℝ)) ≤ 3 / (k : ℝ) := by
      have hpos : 0 ≤ 3 / (k : ℝ) := by positivity
      nlinarith
    have hexp : δ * (Real.log (((k + M : ℕ) : ℝ) / (k : ℝ)) - 3 / (k : ℝ)) =
        δ * Real.log (((k + M : ℕ) : ℝ) / (k : ℝ)) - δ * (3 / (k : ℝ)) := by ring
    have hneg : -3 / (k : ℝ) = -(3 / (k : ℝ)) := by ring
    linarith
  have hsum_hi : (∑ j ∈ Finset.range M,
        Real.log ((((k + j : ℕ) : ℝ) + α + δ) / (((k + j : ℕ) : ℝ) + α))) ≤
      1 / (k : ℝ) + δ * Real.log (((k + M : ℕ) : ℝ) / (k : ℝ)) := by
    have h1 : (∑ j ∈ Finset.range M,
          Real.log ((((k + j : ℕ) : ℝ) + α + δ) / (((k + j : ℕ) : ℝ) + α))) ≤
        δ * ((k : ℝ)⁻¹ + Real.log (((k + M : ℕ) : ℝ) / (k : ℝ))) := by
      calc _ ≤ ∑ j ∈ Finset.range M, δ / ((k + j : ℕ) : ℝ) := Finset.sum_le_sum hterm_hi
        _ = δ * ∑ j ∈ Finset.range M, ((k + j : ℕ) : ℝ)⁻¹ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => div_eq_mul_inv _ _)
        _ ≤ δ * ((k : ℝ)⁻¹ + Real.log (((k + M : ℕ) : ℝ) / (k : ℝ))) :=
              mul_le_mul_of_nonneg_left (htele_hi k hk) hδ0
    have hδ1' : δ * (k : ℝ)⁻¹ ≤ 1 / (k : ℝ) := by
      rw [one_div]; exact mul_le_of_le_one_left (by positivity) hδ1
    linarith
  have hprod_gt0 : 0 < ∏ j ∈ Finset.range M,
      (((k + j : ℕ) : ℝ) + α + δ) / (((k + j : ℕ) : ℝ) + α) :=
    Finset.prod_pos hprod_pos
  have hrpow_eq : Real.exp (δ * Real.log (((k + M : ℕ) : ℝ) / (k : ℝ))) =
      (((k + M : ℕ) : ℝ) / (k : ℝ)) ^ δ := by
    rw [Real.rpow_def_of_pos (by positivity), mul_comm]
  constructor
  · rw [← Real.exp_log hprod_gt0, hlog_eq, ← hrpow_eq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hsum_lo
  · rw [← Real.exp_log hprod_gt0, hlog_eq, ← hrpow_eq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hsum_hi

lemma prod_range_nat_eq_fac_div (a M : ℕ) (ha : 1 ≤ a) :
    (∏ j ∈ Finset.range M, ((a + j : ℕ) : ℝ)) =
      (Nat.factorial (a + M - 1) : ℝ) / (Nat.factorial (a - 1) : ℝ) := by
  induction M with
  | zero =>
    simp only [Finset.prod_range_zero, add_zero]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a - 1)))).symm
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have hnat : a + (m + 1) - 1 = (a + m - 1) + 1 := by omega
    rw [hnat, Nat.factorial_succ, Nat.cast_mul]
    have hcast : ((a + m - 1 + 1 : ℕ) : ℝ) = ((a + m : ℕ) : ℝ) := by
      congr 1; omega
    rw [hcast]; ring

lemma prod_shift_fac_sandwich {k M : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    (Nat.factorial (k + M - 1) : ℝ) / (Nat.factorial (k - 1) : ℝ) ≤
      (∏ j ∈ Finset.range M, (((k + j : ℕ) : ℝ) + α)) ∧
    (∏ j ∈ Finset.range M, (((k + j : ℕ) : ℝ) + α)) ≤
      (Nat.factorial (k + M + 1) : ℝ) / (Nat.factorial (k + 1) : ℝ) := by
  constructor
  · rw [← prod_range_nat_eq_fac_div k M (by omega)]
    exact prod_le_prod_real (fun j _ => by positivity) (fun j _ => by linarith)
  · have hrew : (Nat.factorial (k + M + 1) : ℝ) / (Nat.factorial (k + 1) : ℝ) =
        ∏ j ∈ Finset.range M, ((k + 2 + j : ℕ) : ℝ) := by
      rw [prod_range_nat_eq_fac_div (k + 2) M (by omega)]
      have h1 : k + 2 + M - 1 = k + M + 1 := by omega
      have h2 : k + 2 - 1 = k + 1 := by omega
      rw [h1, h2]
    rw [hrew]
    exact prod_le_prod_real (fun j _ => by positivity) (fun j _ => by push_cast; linarith)

/- Part 5B: Proposition 4.2(1) — properties of f(x), g(x), h(x) and unique root x_0 -/

noncomputable def fFun (w r : ℝ) (Fcard s : ℕ) (x : ℝ) : ℝ :=
  ((x + w) / x) ^ Fcard * ((x + r) / (x + r + 1)) ^ (s + 1)

noncomputable def gFun (A1A2 q_r_real w r : ℝ) (Fcard s : ℕ) (x : ℝ) : ℝ :=
  A1A2 * (q_r_real * (x + w)) ^ (w * (Fcard : ℝ)) *
    ((x + r) ^ r / (x + r + 1) ^ (r + 1)) ^ (s + 1)

noncomputable def hFun (A1A2 q_r_real w r : ℝ) (Fcard s : ℕ) (x : ℝ) : ℝ :=
  (fFun w r Fcard s x) ^ x * gFun A1A2 q_r_real w r Fcard s x

noncomputable def log_fFun (w r : ℝ) (Fcard s : ℕ) (x : ℝ) : ℝ :=
  (Fcard : ℝ) * (Real.log (x + w) - Real.log x) +
    ((s + 1 : ℕ) : ℝ) * (Real.log (x + r) - Real.log (x + r + 1))

lemma fFun_pos {w r x : ℝ} (hw : 0 < w) (hr : 0 < r) (hx : 0 < x) (Fcard s : ℕ) :
    0 < fFun w r Fcard s x := by
  unfold fFun; positivity

lemma gFun_pos {A1A2 q_r_real w r x : ℝ} (hA : 0 < A1A2) (hq : 0 < q_r_real)
    (hw : 0 < w) (hr : 0 < r) (hx : 0 < x) (Fcard s : ℕ) :
    0 < gFun A1A2 q_r_real w r Fcard s x := by
  unfold gFun; positivity

lemma hFun_pos {A1A2 q_r_real w r x : ℝ} (hA : 0 < A1A2) (hq : 0 < q_r_real)
    (hw : 0 < w) (hr : 0 < r) (hx : 0 < x) (Fcard s : ℕ) :
    0 < hFun A1A2 q_r_real w r Fcard s x := by
  unfold hFun
  exact mul_pos (Real.rpow_pos_of_pos (fFun_pos hw hr hx Fcard s) x)
    (gFun_pos hA hq hw hr hx Fcard s)

lemma log_fFun_eq {w r x : ℝ} (hw : 0 < w) (hr : 0 < r) (hx : 0 < x) (Fcard s : ℕ) :
    Real.log (fFun w r Fcard s x) = log_fFun w r Fcard s x := by
  unfold fFun log_fFun
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div (by positivity) hx.ne', Real.log_div (by positivity) (by positivity)]

lemma hasDerivAt_log_fFun {w r x : ℝ} (hw : 0 < w) (hr : 0 < r) (hx : 0 < x) (Fcard s : ℕ) :
    HasDerivAt (log_fFun w r Fcard s)
      (((s + 1 : ℕ) : ℝ) / ((x + r) * (x + r + 1)) - (Fcard : ℝ) * w / (x * (x + w))) x := by
  have hd1 : HasDerivAt (fun t : ℝ => Real.log (t + w)) ((x + w)⁻¹) x := by
    have h := (hasDerivAt_id x).add_const w
    simpa using h.log (by positivity : x + w ≠ 0)
  have hd2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hd3 : HasDerivAt (fun t : ℝ => Real.log (t + r)) ((x + r)⁻¹) x := by
    have h := (hasDerivAt_id x).add_const r
    simpa using h.log (by positivity : x + r ≠ 0)
  have hd4 : HasDerivAt (fun t : ℝ => Real.log (t + r + 1)) ((x + r + 1)⁻¹) x := by
    have h := ((hasDerivAt_id x).add_const r).add_const 1
    simpa using h.log (by positivity : x + r + 1 ≠ 0)
  have hcomb := ((hd1.sub hd2).const_mul (Fcard : ℝ)).add
    ((hd3.sub hd4).const_mul ((s + 1 : ℕ) : ℝ))
  refine hcomb.congr_deriv ?_
  field_simp [hx.ne', (by positivity : x + w ≠ 0), (by positivity : x + r ≠ 0),
    (by positivity : x + r + 1 ≠ 0)]
  ring

lemma log_hFun_eq {A1A2 q_r_real w r x : ℝ} (hA : 0 < A1A2) (hq : 0 < q_r_real)
    (hw : 0 < w) (hr : 0 < r) (hx : 0 < x) (Fcard s : ℕ) :
    Real.log (hFun A1A2 q_r_real w r Fcard s x) =
      Real.log A1A2 + w * (Fcard : ℝ) * Real.log q_r_real +
      (Fcard : ℝ) * ((x + w) * Real.log (x + w) - x * Real.log x) +
      ((s + 1 : ℕ) : ℝ) * ((x + r) * Real.log (x + r) - (x + r + 1) * Real.log (x + r + 1)) := by
  unfold hFun
  rw [Real.log_mul (Real.rpow_pos_of_pos (fFun_pos hw hr hx Fcard s) x).ne'
      (gFun_pos hA hq hw hr hx Fcard s).ne',
    Real.log_rpow (fFun_pos hw hr hx Fcard s),
    log_fFun_eq hw hr hx Fcard s]
  unfold log_fFun gFun
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul hA.ne' (by positivity),
    Real.log_rpow (by positivity),
    Real.log_mul hq.ne' (by positivity),
    Real.log_pow,
    Real.log_div (by positivity) (by positivity),
    Real.log_rpow (by positivity),
    Real.log_rpow (by positivity)]
  ring

lemma hasDerivAt_log_hFun {A1A2 q_r_real w r x : ℝ} (hA : 0 < A1A2) (hq : 0 < q_r_real)
    (hw : 0 < w) (hr : 0 < r) (hx : 0 < x) (Fcard s : ℕ) :
    HasDerivAt (fun t => Real.log (hFun A1A2 q_r_real w r Fcard s t))
      (log_fFun w r Fcard s x) x := by
  let L : ℝ → ℝ := fun t =>
    Real.log A1A2 + w * (Fcard : ℝ) * Real.log q_r_real +
    (Fcard : ℝ) * ((t + w) * Real.log (t + w) - t * Real.log t) +
    ((s + 1 : ℕ) : ℝ) * ((t + r) * Real.log (t + r) - (t + r + 1) * Real.log (t + r + 1))
  have hmul_log : ∀ c : ℝ, 0 < x + c →
      HasDerivAt (fun t : ℝ => (t + c) * Real.log (t + c)) (Real.log (x + c) + 1) x := by
    intro c hc
    have h1 : HasDerivAt (fun t : ℝ => t + c) 1 x := (hasDerivAt_id x).add_const c
    have h2 : HasDerivAt (fun t : ℝ => Real.log (t + c)) (1 / (x + c)) x := h1.log hc.ne'
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    field_simp [hc.ne']
  have hd_x : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
    simpa using hmul_log 0 (by simpa using hx)
  have hd_w := hmul_log w (by positivity)
  have hd_r := hmul_log r (by positivity)
  have hd_r1 : HasDerivAt (fun t : ℝ => (t + r + 1) * Real.log (t + r + 1))
      (Real.log (x + r + 1) + 1) x := by
    simpa [add_assoc] using hmul_log (r + 1) (by linarith)
  have hdL : HasDerivAt L (log_fFun w r Fcard s x) x := by
    have h1 := ((hasDerivAt_const x (Real.log A1A2 + w * (Fcard : ℝ) * Real.log q_r_real)).add
      ((hd_w.sub hd_x).const_mul (Fcard : ℝ))).add
      ((hd_r.sub hd_r1).const_mul ((s + 1 : ℕ) : ℝ))
    refine h1.congr_deriv ?_
    unfold log_fFun; ring
  refine hdL.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with t ht
  exact log_hFun_eq hA hq hw hr ht Fcard s

lemma prop_4_2_part1 {A1A2 q_r_real w r : ℝ} {Fcard s : ℕ}
    (hA : 0 < A1A2) (hq : 0 < q_r_real) (hr : 0 < r) (hw : w = 2 * r + 1)
    (hF1 : 1 ≤ Fcard) (hs_big : w * (Fcard : ℝ) < ((s + 1 : ℕ) : ℝ)) :
    ∃ x0 : ℝ,
      0 < x0 ∧
      x0 < r * (r + 1) * (Fcard : ℝ) / (((s + 1 : ℕ) : ℝ) - w * (Fcard : ℝ)) ∧
      fFun w r Fcard s x0 = 1 ∧
      (∀ x : ℝ, 0 < x → x < x0 → 1 < fFun w r Fcard s x) ∧
      (∀ x : ℝ, x0 < x → fFun w r Fcard s x < 1) ∧
      hFun A1A2 q_r_real w r Fcard s x0 = gFun A1A2 q_r_real w r Fcard s x0 ∧
      (∀ x : ℝ, 0 < x → hFun A1A2 q_r_real w r Fcard s x ≤ gFun A1A2 q_r_real w r Fcard s x0) ∧
      StrictMonoOn (hFun A1A2 q_r_real w r Fcard s) (Set.Ioc 0 x0) ∧
      StrictAntiOn (hFun A1A2 q_r_real w r Fcard s) (Set.Ici x0) := by
  have hw_pos : 0 < w := by linarith
  have hF_pos : (0 : ℝ) < (Fcard : ℝ) := by exact_mod_cast hF1
  set A : ℝ := ((s + 1 : ℕ) : ℝ) - w * (Fcard : ℝ)
  have hA_pos : 0 < A := sub_pos.mpr hs_big
  set C : ℝ := r * (r + 1) * w * (Fcard : ℝ)
  have hC_pos : 0 < C := by positivity
  -- Unique positive root x1 of Q(x) = A * x^2 + w * A * x - C
  set disc : ℝ := (w * A) ^ 2 + 4 * A * C
  have hdisc_pos : 0 < disc := by positivity
  set x1 : ℝ := (-w * A + Real.sqrt disc) / (2 * A)
  have hsqrt_gt : w * A < Real.sqrt disc := by
    rw [Real.lt_sqrt (by positivity)]
    dsimp only [disc]; linarith [mul_pos hA_pos hC_pos]
  have hx1_pos : 0 < x1 := by
    dsimp only [x1]; exact div_pos (by linarith) (by positivity)
  have hQ_eq : ∀ x : ℝ,
      ((s + 1 : ℕ) : ℝ) * (x * (x + w)) - (Fcard : ℝ) * w * ((x + r) * (x + r + 1)) =
        A * x ^ 2 + w * A * x - C := by
    intro x; dsimp only [A, C]; rw [hw]; ring
  have hQ_x1 : A * x1 ^ 2 + w * A * x1 - C = 0 := by
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt (le_of_lt hdisc_pos)
    dsimp only [x1]
    field_simp [hA_pos.ne']
    nlinarith [hsq]
  have hx1_lt_bound : x1 < r * (r + 1) * (Fcard : ℝ) / A := by
    have h1 : w * A * x1 < C := by nlinarith [sq_pos_of_pos hx1_pos]
    rw [lt_div_iff₀ hA_pos]
    have h2 : w * (x1 * A) < w * (r * (r + 1) * (Fcard : ℝ)) := by
      dsimp only [C] at h1; linarith
    exact (mul_lt_mul_iff_right₀ hw_pos).mp h2
  -- Derivative sign of log_fFun
  have hderiv_eq : ∀ x : ℝ, 0 < x →
      deriv (log_fFun w r Fcard s) x =
        (A * x ^ 2 + w * A * x - C) / (x * (x + w) * (x + r) * (x + r + 1)) := by
    intro x hx
    rw [(hasDerivAt_log_fFun hw_pos hr hx Fcard s).deriv, ← hQ_eq x]
    field_simp [hx.ne', (by positivity : x + w ≠ 0), (by positivity : x + r ≠ 0),
      (by positivity : x + r + 1 ≠ 0)]
  have hcont_lf : ContinuousOn (log_fFun w r Fcard s) (Set.Ioi 0) := by
    intro x hx
    exact (hasDerivAt_log_fFun hw_pos hr hx Fcard s).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (log_fFun w r Fcard s) (Set.Ioc 0 x1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 x1)
      (hcont_lf.mono (fun x hx => hx.1)) (fun x hx => ?_)
    rw [interior_Ioc] at hx
    have hx_pos : 0 < x := hx.1
    have hxx1 : x < x1 := hx.2
    rw [hderiv_eq x hx_pos]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have hlt : A * x ^ 2 + w * A * x < A * x1 ^ 2 + w * A * x1 := by
      have hsq : x ^ 2 < x1 ^ 2 := by nlinarith
      have h1 : A * x ^ 2 < A * x1 ^ 2 := mul_lt_mul_of_pos_left hsq hA_pos
      have h2 : w * A * x < w * A * x1 := mul_lt_mul_of_pos_left hxx1 (mul_pos hw_pos hA_pos)
      linarith
    linarith
  have hmono : StrictMonoOn (log_fFun w r Fcard s) (Set.Ici x1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x1)
      (hcont_lf.mono (fun x hx => lt_of_lt_of_le hx1_pos hx)) (fun x hx => ?_)
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx_pos : 0 < x := lt_trans hx1_pos hx
    rw [hderiv_eq x hx_pos]
    refine div_pos ?_ (by positivity)
    have hgt : A * x1 ^ 2 + w * A * x1 < A * x ^ 2 + w * A * x := by
      have hsq : x1 ^ 2 < x ^ 2 := by nlinarith
      have h1 : A * x1 ^ 2 < A * x ^ 2 := mul_lt_mul_of_pos_left hsq hA_pos
      have h2 : w * A * x1 < w * A * x := mul_lt_mul_of_pos_left hx (mul_pos hw_pos hA_pos)
      linarith
    linarith
  -- Limit of log_fFun at +infinity is 0
  have htend_inf : Filter.Tendsto (log_fFun w r Fcard s) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log (x + w) - Real.log x) Filter.atTop (nhds 0) := by
      have hev : (fun x : ℝ => Real.log (x + w) - Real.log x) =ᶠ[Filter.atTop]
          (fun x : ℝ => Real.log (1 + w * x⁻¹)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        rw [← Real.log_div (by positivity) hx.ne']
        congr 1; field_simp [hx.ne']
      refine Filter.Tendsto.congr' hev.symm ?_
      have harg : Filter.Tendsto (fun x : ℝ => 1 + w * x⁻¹) Filter.atTop (nhds (1 + w * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
      rw [mul_zero, add_zero] at harg
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
      simpa [Function.comp_def, Real.log_one] using hcomp
    have h2 : Filter.Tendsto (fun x : ℝ => Real.log (x + r) - Real.log (x + r + 1))
        Filter.atTop (nhds 0) := by
      have hev : (fun x : ℝ => Real.log (x + r) - Real.log (x + r + 1)) =ᶠ[Filter.atTop]
          (fun x : ℝ => -Real.log (1 + (x + r)⁻¹)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        have hxr : 0 < x + r := by positivity
        rw [← Real.log_div hxr.ne' (by positivity), ← Real.log_inv]
        congr 1
        have hinv : (x + r + 1) / (x + r) = 1 + (x + r)⁻¹ := by field_simp [hxr.ne']
        rw [← hinv, inv_div]
      refine Filter.Tendsto.congr' hev.symm ?_
      have harg : Filter.Tendsto (fun x : ℝ => 1 + (x + r)⁻¹) Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp (Filter.tendsto_id.atTop_add tendsto_const_nhds))
      rw [add_zero] at harg
      have hcomp := ((Real.continuousAt_log one_ne_zero).tendsto.comp harg).neg
      simpa [Function.comp_def, Real.log_one] using hcomp
    have hsum := (h1.const_mul (Fcard : ℝ)).add (h2.const_mul ((s + 1 : ℕ) : ℝ))
    have h0 : (Fcard : ℝ) * 0 + ((s + 1 : ℕ) : ℝ) * 0 = 0 := by ring
    rw [h0] at hsum
    exact hsum
  -- Hence for all x >= x1, log_fFun x < 0
  have hneg_ge_x1 : ∀ x : ℝ, x1 ≤ x → log_fFun w r Fcard s x < 0 := by
    intro x hx
    have hx1_mem : x ∈ Set.Ici x1 := hx
    have hx1_mem' : x + 1 ∈ Set.Ici x1 := by show x1 ≤ x + 1; linarith
    have hlt_next : log_fFun w r Fcard s x < log_fFun w r Fcard s (x + 1) :=
      hmono hx1_mem hx1_mem' (by linarith)
    have hle_zero : log_fFun w r Fcard s (x + 1) ≤ 0 := by
      refine ge_of_tendsto htend_inf ?_
      filter_upwards [Filter.eventually_ge_atTop (x + 1)] with y hy
      rcases eq_or_lt_of_le hy with rfl | hgt
      · exact le_rfl
      · exact le_of_lt (hmono hx1_mem' (by show x1 ≤ y; linarith) hgt)
    linarith
  have hlfx1_neg : log_fFun w r Fcard s x1 < 0 := hneg_ge_x1 x1 le_rfl
  -- Choose small x_lo in (0, x1) with log_fFun x_lo > 0
  set K_lo : ℝ := ((s + 1 : ℕ) : ℝ) * Real.log ((r + 1) / r)
  set x_lo : ℝ := min (x1 / 2) (w / Real.exp (K_lo / (Fcard : ℝ) + 1))
  have hxlo_pos : 0 < x_lo := lt_min (by positivity) (by positivity)
  have hxlo_lt_x1 : x_lo < x1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlfxlo_pos : 0 < log_fFun w r Fcard s x_lo := by
    unfold log_fFun
    have h1 : K_lo / (Fcard : ℝ) + 1 ≤ Real.log (x_lo + w) - Real.log x_lo := by
      rw [← Real.log_div (by positivity) hxlo_pos.ne']
      have hge : Real.exp (K_lo / (Fcard : ℝ) + 1) ≤ (x_lo + w) / x_lo := by
        have hle_x : x_lo ≤ w / Real.exp (K_lo / (Fcard : ℝ) + 1) := min_le_right _ _
        have hmul : x_lo * Real.exp (K_lo / (Fcard : ℝ) + 1) ≤ w :=
          (le_div_iff₀ (Real.exp_pos _)).mp hle_x
        rw [le_div_iff₀ hxlo_pos]
        linarith
      calc K_lo / (Fcard : ℝ) + 1 = Real.log (Real.exp (K_lo / (Fcard : ℝ) + 1)) :=
            (Real.log_exp _).symm
        _ ≤ Real.log ((x_lo + w) / x_lo) := Real.log_le_log (Real.exp_pos _) hge
    have h2 : -Real.log ((r + 1) / r) ≤ Real.log (x_lo + r) - Real.log (x_lo + r + 1) := by
      rw [← Real.log_div (by positivity) (by positivity), ← Real.log_inv, inv_div]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmul1 : K_lo + (Fcard : ℝ) ≤ (Fcard : ℝ) * (Real.log (x_lo + w) - Real.log x_lo) := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hF_pos)
      have hcancel : (Fcard : ℝ) * (K_lo / (Fcard : ℝ) + 1) = K_lo + (Fcard : ℝ) := by
        field_simp [hF_pos.ne']
      linarith
    have hmul2 : -K_lo ≤ ((s + 1 : ℕ) : ℝ) * (Real.log (x_lo + r) - Real.log (x_lo + r + 1)) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ))
      dsimp only [K_lo]; linarith
    linarith
  -- Apply IVT on [x_lo, x1] to get x0
  have h0_mem : (0 : ℝ) ∈ Set.Icc (log_fFun w r Fcard s x1) (log_fFun w r Fcard s x_lo) :=
    ⟨le_of_lt hlfx1_neg, le_of_lt hlfxlo_pos⟩
  obtain ⟨x0, hx0_mem, hlfx0⟩ := intermediate_value_Icc' (le_of_lt hxlo_lt_x1)
    (hcont_lf.mono (fun x hx => lt_of_lt_of_le hxlo_pos hx.1)) h0_mem
  have hx0_pos : 0 < x0 := lt_of_lt_of_le hxlo_pos hx0_mem.1
  have hx0_lt_x1 : x0 < x1 := lt_of_le_of_ne hx0_mem.2 (fun h => by rw [h] at hlfx0; linarith)
  have hf_x0 : fFun w r Fcard s x0 = 1 := by
    have := log_fFun_eq hw_pos hr hx0_pos Fcard s
    rw [hlfx0] at this
    exact (Real.log_eq_zero.mp this).resolve_left (fFun_pos hw_pos hr hx0_pos Fcard s).ne' |>.resolve_right
      (by linarith [fFun_pos hw_pos hr hx0_pos Fcard s])
  have hlf_pos_lt : ∀ x : ℝ, 0 < x → x < x0 → 0 < log_fFun w r Fcard s x := by
    intro x hx hxx0
    have := hanti ⟨hx, le_of_lt (lt_trans hxx0 hx0_lt_x1)⟩ ⟨hx0_pos, le_of_lt hx0_lt_x1⟩ hxx0
    linarith
  have hlf_neg_gt : ∀ x : ℝ, x0 < x → log_fFun w r Fcard s x < 0 := by
    intro x hx
    by_cases hle : x ≤ x1
    · have := hanti ⟨hx0_pos, le_of_lt hx0_lt_x1⟩ ⟨lt_trans hx0_pos hx, hle⟩ hx
      linarith
    · exact hneg_ge_x1 x (le_of_not_ge hle)
  have hf_gt_lt : ∀ x : ℝ, 0 < x → x < x0 → 1 < fFun w r Fcard s x := by
    intro x hx hxx0
    have hpos := hlf_pos_lt x hx hxx0
    rw [← log_fFun_eq hw_pos hr hx Fcard s] at hpos
    exact (Real.log_pos_iff (le_of_lt (fFun_pos hw_pos hr hx Fcard s))).mp hpos
  have hf_lt_gt : ∀ x : ℝ, x0 < x → fFun w r Fcard s x < 1 := by
    intro x hx
    have hx_pos := lt_trans hx0_pos hx
    have hneg := hlf_neg_gt x hx
    rw [← log_fFun_eq hw_pos hr hx_pos Fcard s] at hneg
    exact (Real.log_neg_iff (fFun_pos hw_pos hr hx_pos Fcard s)).mp hneg
  have hh_x0 : hFun A1A2 q_r_real w r Fcard s x0 = gFun A1A2 q_r_real w r Fcard s x0 := by
    unfold hFun; rw [hf_x0, Real.one_rpow, one_mul]
  -- Monotonicity of log(hFun) hence hFun
  have hcont_lh : ContinuousOn (fun t => Real.log (hFun A1A2 q_r_real w r Fcard s t)) (Set.Ioi 0) := by
    intro x hx
    exact (hasDerivAt_log_hFun hA hq hw_pos hr hx Fcard s).continuousAt.continuousWithinAt
  have hmono_lh : StrictMonoOn (fun t => Real.log (hFun A1A2 q_r_real w r Fcard s t)) (Set.Ioc 0 x0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 x0) (hcont_lh.mono (fun x hx => hx.1)) (fun x hx => ?_)
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_log_hFun hA hq hw_pos hr hx.1 Fcard s).deriv]
    exact hlf_pos_lt x hx.1 hx.2
  have hanti_lh : StrictAntiOn (fun t => Real.log (hFun A1A2 q_r_real w r Fcard s t)) (Set.Ici x0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici x0)
      (hcont_lh.mono (fun x hx => lt_of_lt_of_le hx0_pos hx)) (fun x hx => ?_)
    rw [interior_Ici] at hx
    have hx_pos := lt_trans hx0_pos hx
    rw [(hasDerivAt_log_hFun hA hq hw_pos hr hx_pos Fcard s).deriv]
    exact hlf_neg_gt x hx
  have hmono_h : StrictMonoOn (hFun A1A2 q_r_real w r Fcard s) (Set.Ioc 0 x0) := by
    intro a ha b hb hab
    have hlt := hmono_lh ha hb hab
    have ha_pos := hFun_pos hA hq hw_pos hr ha.1 Fcard s
    have hb_pos := hFun_pos hA hq hw_pos hr hb.1 Fcard s
    rw [← Real.exp_log ha_pos, ← Real.exp_log hb_pos]
    exact Real.exp_lt_exp.mpr hlt
  have hanti_h : StrictAntiOn (hFun A1A2 q_r_real w r Fcard s) (Set.Ici x0) := by
    intro a ha b hb hab
    have hlt := hanti_lh ha hb hab
    have ha_pos := hFun_pos hA hq hw_pos hr (lt_of_lt_of_le hx0_pos ha) Fcard s
    have hb_pos := hFun_pos hA hq hw_pos hr (lt_of_lt_of_le hx0_pos hb) Fcard s
    rw [← Real.exp_log ha_pos, ← Real.exp_log hb_pos]
    exact Real.exp_lt_exp.mpr hlt
  have hh_max : ∀ x : ℝ, 0 < x →
      hFun A1A2 q_r_real w r Fcard s x ≤ gFun A1A2 q_r_real w r Fcard s x0 := by
    intro x hx
    rw [← hh_x0]
    rcases le_or_gt x x0 with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hmono_h ⟨hx, hle⟩ ⟨hx0_pos, le_rfl⟩ hlt)
    · exact le_of_lt (hanti_h (show x0 ≤ x0 from le_rfl) (show x0 ≤ x from le_of_lt hgt) hgt)
  exact ⟨x0, hx0_pos, lt_trans hx0_lt_x1 hx1_lt_bound, hf_x0, hf_gt_lt, hf_lt_gt,
    hh_x0, hh_max, hmono_h, hanti_h⟩

/- Part 5C: Shifted auxiliary function Rhat_fun and LemmaAna -/

noncomputable def Rhat_fun (A1A2 : ℝ) (F : Finset ℚ) (q_r p_r s n : ℕ) (t : ℝ) : ℝ :=
  let Wn := (2 * p_r + q_r) * (n / q_r)
  let rn := p_r * (n / q_r)
  A1A2 ^ n *
  ((Nat.factorial n : ℝ) ^ (s + 1) /
    ((Nat.factorial (n / q_r) : ℝ) ^ ((2 * p_r + q_r) * F.card))) *
  (t * ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (t + (j : ℝ) + (θ' : ℝ))) /
  (∏ j ∈ Finset.range (n + 1), (t + (rn : ℝ) + (j : ℝ)) ^ (s + 1))

lemma Rhat_fun_pos {A1A2 : ℝ} {F : Finset ℚ} {q_r p_r s n : ℕ} {t : ℝ}
    (hA : 0 < A1A2) (hFpos : ∀ θ ∈ F, (0 : ℚ) < θ) (ht : 0 < t) :
    0 < Rhat_fun A1A2 F q_r p_r s n t := by
  unfold Rhat_fun
  dsimp only
  have hnum_pos : 0 < ∏ θ' ∈ F, ∏ j ∈ Finset.range ((2 * p_r + q_r) * (n / q_r)),
      (t + (j : ℝ) + (θ' : ℝ)) := by
    refine Finset.prod_pos (fun θ' hθ' => Finset.prod_pos (fun j _ => ?_))
    have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
    positivity
  have hden_pos : 0 < ∏ j ∈ Finset.range (n + 1),
      (t + ((p_r * (n / q_r) : ℕ) : ℝ) + (j : ℝ)) ^ (s + 1) :=
    Finset.prod_pos (fun j _ => by positivity)
  have hfac1 : (0 : ℝ) < (Nat.factorial n : ℝ) ^ (s + 1) := by
    exact_mod_cast pow_pos (Nat.factorial_pos n) (s + 1)
  have hfac2 : (0 : ℝ) < (Nat.factorial (n / q_r) : ℝ) ^ ((2 * p_r + q_r) * F.card) := by
    exact_mod_cast pow_pos (Nat.factorial_pos (n / q_r)) _
  exact div_pos (mul_pos (mul_pos (pow_pos hA n) (div_pos hfac1 hfac2)) (mul_pos ht hnum_pos))
    hden_pos

lemma pow_rpow_comm_real {a b : ℝ} (ha : 0 ≤ a) (m : ℕ) : (a ^ m) ^ b = (a ^ b) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha, Real.rpow_natCast]

lemma poly_pow_comb_two {a M : ℝ} {E : ℕ} (ha : a ≤ M) (hM : 2 ≤ M) :
    a * M ^ E + 2 ≤ M ^ (E + 2) := by
  have hM1 : 1 ≤ M := by linarith
  have h1 : a * M ^ E ≤ M ^ (E + 1) := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_right ha (by positivity)
  have h2 : 2 ≤ M ^ (E + 1) := le_trans hM (le_self_pow₀ hM1 (by omega))
  have h3 : M ^ (E + 2) = M * M ^ (E + 1) := pow_succ' M (E + 1)
  nlinarith

lemma poly_pow_comb_three {a M : ℝ} {E : ℕ} (ha : a ≤ M) (hM : 2 ≤ M) :
    a * M ^ E + M ^ (E + 2) ≤ M ^ (E + 3) := by
  have hM1 : 1 ≤ M := by linarith
  have h1 : a * M ^ E ≤ M ^ (E + 1) := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_right ha (by positivity)
  have h2 : M ^ (E + 1) ≤ M ^ (E + 2) := pow_le_pow_right₀ hM1 (by omega)
  have h3 : M ^ (E + 3) = M * M ^ (E + 2) := pow_succ' M (E + 2)
  have hnn : 0 ≤ M ^ (E + 2) := by positivity
  nlinarith

lemma floor_div_dist_le {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : 1 ≤ n) :
    |(⌊x * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - x| ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlo : x * (n : ℝ) - 1 < (⌊x * (n : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x * (n : ℝ))]
  have hhi : (⌊x * (n : ℝ)⌋₊ : ℝ) ≤ x * (n : ℝ) := Nat.floor_le (by positivity)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hn_pos]; nlinarith [div_mul_cancel₀ (1 : ℝ) hn_pos.ne']
  · rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]; nlinarith [div_mul_cancel₀ (1 : ℝ) hn_pos.ne']

lemma Rhat_fun_hFun_pow_eq {A1A2 : ℝ} {F : Finset ℚ} {q_r p_r s n k : ℕ}
    (hA : 0 < A1A2) (hq : 1 ≤ q_r) (hp : 1 ≤ p_r)
    (hq_dvd : q_r ∣ n) (hn_q : 1 ≤ n / q_r) (hk2 : 2 ≤ k) :
    let r : ℝ := (p_r : ℝ) / (q_r : ℝ)
    let w : ℝ := 2 * r + 1
    let nq : ℕ := n / q_r
    let rn : ℕ := p_r * nq
    let Wn : ℕ := (2 * p_r + q_r) * nq
    let κ : ℝ := (k : ℝ) / (n : ℝ)
    (hFun A1A2 (q_r : ℝ) w r F.card s κ) ^ n =
      A1A2 ^ n *
      (((n : ℝ) / Real.exp 1) ^ n) ^ (s + 1) /
      (((nq : ℝ) / Real.exp 1) ^ nq) ^ ((2 * p_r + q_r) * F.card) *
      ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) /
        (((k : ℝ) / Real.exp 1) ^ k)) ^ F.card *
      ((((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn) /
        ((((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n))) ^ (s + 1) := by
  dsimp only
  set r : ℝ := (p_r : ℝ) / (q_r : ℝ)
  set w : ℝ := 2 * r + 1
  set nq : ℕ := n / q_r
  have hqn : q_r * nq = n := Nat.mul_div_cancel' hq_dvd
  have hn1 : 1 ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hq_pos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq
  have hr_pos : 0 < r := by positivity
  have hw_pos : 0 < w := by positivity
  set rn : ℕ := p_r * nq
  set Wn : ℕ := (2 * p_r + q_r) * nq
  have hrn_real : (rn : ℝ) = r * (n : ℝ) := by
    dsimp only [rn, r]
    have hqn_r : (q_r : ℝ) * (nq : ℝ) = (n : ℝ) := by exact_mod_cast hqn
    push_cast; field_simp [hq_pos.ne']; linarith
  have hWn_real : (Wn : ℝ) = w * (n : ℝ) := by
    dsimp only [Wn, w, r]
    have hqn_r : (q_r : ℝ) * (nq : ℝ) = (n : ℝ) := by exact_mod_cast hqn
    push_cast; field_simp [hq_pos.ne']; linarith
  have hnq_real : (nq : ℝ) = (n : ℝ) / (q_r : ℝ) := by
    have hqn_r : (q_r : ℝ) * (nq : ℝ) = (n : ℝ) := by exact_mod_cast hqn
    field_simp [hq_pos.ne']; linarith
  set κ : ℝ := (k : ℝ) / (n : ℝ)
  have hκ_pos : 0 < κ := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact div_pos this hn_pos
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hpos_lhs : 0 < (hFun A1A2 (q_r : ℝ) w r F.card s κ) ^ n :=
    pow_pos (hFun_pos hA hq_pos hw_pos hr_pos hκ_pos F.card s) n
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnq_pos : (0 : ℝ) < (nq : ℝ) := by exact_mod_cast hn_q
  have hpos_rhs : 0 < A1A2 ^ n *
      (((n : ℝ) / Real.exp 1) ^ n) ^ (s + 1) /
      (((nq : ℝ) / Real.exp 1) ^ nq) ^ ((2 * p_r + q_r) * F.card) *
      ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) /
        (((k : ℝ) / Real.exp 1) ^ k)) ^ F.card *
      ((((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn) /
        ((((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n))) ^ (s + 1) := by
    positivity
  rw [← Real.exp_log hpos_lhs, ← Real.exp_log hpos_rhs]
  congr 1
  rw [Real.log_pow, log_hFun_eq hA hq_pos hw_pos hr_pos hκ_pos F.card s]
  have hkw_eq : κ + w = ((k + Wn : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [κ]; rw [Nat.cast_add, hWn_real]; field_simp [hn_pos.ne']
  have hkr_eq : κ + r = ((k + rn : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [κ]; rw [Nat.cast_add, hrn_real]; field_simp [hn_pos.ne']
  have hkr1_eq : κ + r + 1 = ((k + rn + n : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [κ]; rw [Nat.cast_add, Nat.cast_add, hrn_real]; field_simp [hn_pos.ne']
  rw [hkr1_eq, hkr_eq, hkw_eq]
  have hlog_kWn : Real.log (((k + Wn : ℕ) : ℝ) / (n : ℝ)) =
      Real.log ((k + Wn : ℕ) : ℝ) - Real.log (n : ℝ) :=
    Real.log_div (by positivity) hn_pos.ne'
  have hlog_k : Real.log κ = Real.log (k : ℝ) - Real.log (n : ℝ) :=
    Real.log_div hk_pos.ne' hn_pos.ne'
  have hlog_krn : Real.log (((k + rn : ℕ) : ℝ) / (n : ℝ)) =
      Real.log ((k + rn : ℕ) : ℝ) - Real.log (n : ℝ) :=
    Real.log_div (by positivity) hn_pos.ne'
  have hlog_krnn : Real.log (((k + rn + n : ℕ) : ℝ) / (n : ℝ)) =
      Real.log ((k + rn + n : ℕ) : ℝ) - Real.log (n : ℝ) :=
    Real.log_div (by positivity) hn_pos.ne'
  rw [hlog_kWn, hlog_k, hlog_krn, hlog_krnn]
  have hlog_div_e : ∀ (m : ℕ), 0 < m →
      Real.log (((m : ℝ) / Real.exp 1) ^ m) = (m : ℝ) * (Real.log (m : ℝ) - 1) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [Real.log_pow, Real.log_div hm_pos.ne' he_pos.ne', Real.log_exp]
  have hL1 : Real.log ((((n : ℝ) / Real.exp 1) ^ n) ^ (s + 1)) =
      ((s + 1 : ℕ) : ℝ) * ((n : ℝ) * (Real.log (n : ℝ) - 1)) := by
    rw [Real.log_pow, hlog_div_e n hn1]
  have hL2 : Real.log ((((nq : ℝ) / Real.exp 1) ^ nq) ^ ((2 * p_r + q_r) * F.card)) =
      (((2 * p_r + q_r) * F.card : ℕ) : ℝ) * ((nq : ℝ) * (Real.log (nq : ℝ) - 1)) := by
    rw [Real.log_pow, hlog_div_e nq hn_q]
  have hL3 : Real.log (((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) /
        (((k : ℝ) / Real.exp 1) ^ k)) ^ F.card) =
      (F.card : ℝ) * (((k + Wn : ℕ) : ℝ) * (Real.log ((k + Wn : ℕ) : ℝ) - 1) -
        (k : ℝ) * (Real.log (k : ℝ) - 1)) := by
    rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
      hlog_div_e (k + Wn) (by omega), hlog_div_e k (by omega)]
  have hL4 : Real.log (((((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn) /
        ((((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n))) ^ (s + 1)) =
      ((s + 1 : ℕ) : ℝ) * (((k + rn : ℕ) : ℝ) * (Real.log ((k + rn : ℕ) : ℝ) - 1) -
        ((k + rn + n : ℕ) : ℝ) * (Real.log ((k + rn + n : ℕ) : ℝ) - 1)) := by
    rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
      hlog_div_e (k + rn) (by omega), hlog_div_e (k + rn + n) (by omega)]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow A1A2 n, hL1, hL2, hL3, hL4]
  have hlog_nq : Real.log (nq : ℝ) = Real.log (n : ℝ) - Real.log (q_r : ℝ) := by
    rw [hnq_real, Real.log_div hn_pos.ne' hq_pos.ne']
  rw [hlog_nq]
  have hcast_w : w * (n : ℝ) = (Wn : ℝ) := hWn_real.symm
  have hcast_M : ((2 * p_r + q_r : ℕ) : ℝ) * (nq : ℝ) = (Wn : ℝ) := by
    dsimp only [Wn]; push_cast; rfl
  have hκn : κ * (n : ℝ) = (k : ℝ) := div_mul_cancel₀ (k : ℝ) hn_pos.ne'
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have h4 : (n : ℝ) * ((2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) * (F.card : ℝ)) = (Wn : ℝ) * (F.card : ℝ) := by
    change (n : ℝ) * (w * (F.card : ℝ)) = (Wn : ℝ) * (F.card : ℝ)
    rw [← hcast_w]; ring
  have h5 : (2 * (p_r : ℝ) + (q_r : ℝ)) * (F.card : ℝ) * (nq : ℝ) = (Wn : ℝ) * (F.card : ℝ) := by
    have hM' : (2 * (p_r : ℝ) + (q_r : ℝ)) * (nq : ℝ) = (Wn : ℝ) := by
      push_cast at hcast_M; exact hcast_M
    rw [← hM']; ring
  have h6 : (n : ℝ) * (((k : ℝ) + (Wn : ℝ)) / (n : ℝ)) = (k : ℝ) + (Wn : ℝ) :=
    mul_div_cancel₀ _ hn_pos.ne'
  have h7 : (n : ℝ) * (((k : ℝ) + (rn : ℝ)) / (n : ℝ)) = (k : ℝ) + (rn : ℝ) :=
    mul_div_cancel₀ _ hn_pos.ne'
  have h8 : (n : ℝ) * (((k : ℝ) + (rn : ℝ) + (n : ℝ)) / (n : ℝ)) = (k : ℝ) + (rn : ℝ) + (n : ℝ) :=
    mul_div_cancel₀ _ hn_pos.ne'
  have h9 : (n : ℝ) * κ = (k : ℝ) := by rw [mul_comm, hκn]
  change (n : ℝ) *
      (Real.log A1A2 + (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) * (F.card : ℝ) * Real.log (q_r : ℝ) +
          (F.card : ℝ) * (((k : ℝ) + (Wn : ℝ)) / (n : ℝ) * (Real.log ((k : ℝ) + (Wn : ℝ)) - Real.log (n : ℝ)) -
            κ * (Real.log (k : ℝ) - Real.log (n : ℝ))) +
        ((s : ℝ) + 1) * (((k : ℝ) + (rn : ℝ)) / (n : ℝ) * (Real.log ((k : ℝ) + (rn : ℝ)) - Real.log (n : ℝ)) -
          ((k : ℝ) + (rn : ℝ) + (n : ℝ)) / (n : ℝ) * (Real.log ((k : ℝ) + (rn : ℝ) + (n : ℝ)) - Real.log (n : ℝ)))) = _
  linear_combination
    (Real.log (q_r : ℝ)) * (h4 - h5)
    + (Real.log ((k : ℝ) + (Wn : ℝ)) - Real.log (n : ℝ)) * (F.card : ℝ) * h6
    - (Real.log (k : ℝ) - Real.log (n : ℝ)) * (F.card : ℝ) * h9
    + (Real.log ((k : ℝ) + (rn : ℝ)) - Real.log (n : ℝ)) * ((s : ℝ) + 1) * h7
    - (Real.log ((k : ℝ) + (rn : ℝ) + (n : ℝ)) - Real.log (n : ℝ)) * ((s : ℝ) + 1) * h8
    + (Real.log (n : ℝ) - 1) * h5

lemma Rhat_fun_stirling_den_one {q_r p_r n k : ℕ} {θ : ℚ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hq_dvd : q_r ∣ n) (hn_q : 1 ≤ n / q_r) (hk2 : 2 ≤ k)
    (hθ_pos : (0 : ℝ) < (θ : ℝ)) (hθ_le1 : (θ : ℝ) ≤ 1) :
    let nq : ℕ := n / q_r
    let rn : ℕ := p_r * nq
    let Wn : ℕ := (2 * p_r + q_r) * nq
    let M_big : ℝ := Real.exp 1 * ((k + Wn + 1 : ℕ) : ℝ)
    M_big⁻¹ ^ 2 * ((((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n) /
        (((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn)) ≤
      (∏ j ∈ Finset.range (n + 1), (((k : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ))) ∧
    (∏ j ∈ Finset.range (n + 1), (((k : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ))) ≤
      M_big ^ 3 * ((((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n) /
        (((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn)) := by
  dsimp only
  set nq : ℕ := n / q_r
  set rn : ℕ := p_r * nq
  set Wn : ℕ := (2 * p_r + q_r) * nq
  have hqn : q_r * nq = n := Nat.mul_div_cancel' hq_dvd
  have hrn_n_le_Wn : rn + n ≤ Wn := by dsimp only [rn, Wn]; nlinarith
  set M_big : ℝ := Real.exp 1 * ((k + Wn + 1 : ℕ) : ℝ)
  have hM_ge1 : 1 ≤ M_big := by
    have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hk1 : (1 : ℝ) ≤ ((k + Wn + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + Wn + 1)
    dsimp only [M_big]; nlinarith
  have hM_pos : 0 < M_big := by linarith
  have hfac_ratio : ∀ m : ℕ, 1 ≤ m → m ≤ k + Wn + 1 →
      ((m : ℝ) / Real.exp 1) ^ m ≤ (Nat.factorial m : ℝ) ∧
      (Nat.factorial m : ℝ) ≤ M_big * ((m : ℝ) / Real.exp 1) ^ m := by
    intro m hm1 hmle
    have ⟨hlo, hhi⟩ := elem_stirling_bounds m hm1
    refine ⟨hlo, le_trans hhi (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmle) (Real.exp_pos 1).le
  have hrew : (∏ j ∈ Finset.range (n + 1), (((k : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ))) =
      ∏ j ∈ Finset.range (n + 1), (((k + rn + j : ℕ) : ℝ) + (θ : ℝ)) := by
    refine Finset.prod_congr rfl (fun j _ => by push_cast; ring)
  rw [hrew]
  have hlo_sw : (Nat.factorial (k + rn + n) : ℝ) / (Nat.factorial (k + rn - 1) : ℝ) ≤
      ∏ j ∈ Finset.range (n + 1), (((k + rn + j : ℕ) : ℝ) + (θ : ℝ)) := by
    have h1 := (prod_shift_fac_sandwich (k := k + rn) (M := n + 1) (by omega) hθ_pos (by linarith)).1
    have heq : k + rn + (n + 1) - 1 = k + rn + n := by omega
    rwa [heq] at h1
  have hhi_sw : (∏ j ∈ Finset.range (n + 1), (((k + rn + j : ℕ) : ℝ) + (θ : ℝ))) ≤
      (Nat.factorial (k + rn + n + 1) : ℝ) / (Nat.factorial (k + rn) : ℝ) := by
    have h1 : (∏ j ∈ Finset.range (n + 1), (((k + rn + j : ℕ) : ℝ) + (θ : ℝ))) ≤
        ∏ j ∈ Finset.range (n + 1), ((k + rn + 1 + j : ℕ) : ℝ) := by
      exact prod_le_prod_real (fun j _ => by positivity) (fun j _ => by push_cast; linarith)
    rw [prod_range_nat_eq_fac_div (k + rn + 1) (n + 1) (by omega)] at h1
    have heq1 : k + rn + 1 + (n + 1) - 1 = k + rn + n + 1 := by omega
    have heq2 : k + rn + 1 - 1 = k + rn := by omega
    rwa [heq1, heq2] at h1
  have hfac_top := hfac_ratio (k + rn + n) (by omega) (by omega)
  have hfac_bot := hfac_ratio (k + rn) (by omega) (by omega)
  have hlo_eq : (Nat.factorial (k + rn + n) : ℝ) / (Nat.factorial (k + rn - 1) : ℝ) =
      ((k + rn : ℕ) : ℝ) * ((Nat.factorial (k + rn + n) : ℝ) / (Nat.factorial (k + rn) : ℝ)) := by
    have h2 : (Nat.factorial (k + rn) : ℝ) = ((k + rn : ℕ) : ℝ) * (Nat.factorial (k + rn - 1) : ℝ) := by
      have hnat : k + rn = (k + rn - 1) + 1 := by omega
      conv_lhs => rw [hnat, Nat.factorial_succ, Nat.cast_mul]
      congr 1; exact_mod_cast hnat.symm
    rw [h2]
    have hne : ((k + rn : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k + rn ≠ 0)
    field_simp [hne]
  have hhi_eq : (Nat.factorial (k + rn + n + 1) : ℝ) / (Nat.factorial (k + rn) : ℝ) =
      ((k + rn + n + 1 : ℕ) : ℝ) * ((Nat.factorial (k + rn + n) : ℝ) / (Nat.factorial (k + rn) : ℝ)) := by
    rw [Nat.factorial_succ (k + rn + n), Nat.cast_mul]; ring
  have hkrn_ge1 : (1 : ℝ) ≤ ((k + rn : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + rn)
  have htop_le : ((k + rn + n + 1 : ℕ) : ℝ) ≤ M_big := by
    have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : ((k + rn + n + 1 : ℕ) : ℝ) ≤ ((k + Wn + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + rn + n + 1 ≤ k + Wn + 1)
    dsimp only [M_big]
    calc ((k + rn + n + 1 : ℕ) : ℝ) = 1 * ((k + rn + n + 1 : ℕ) : ℝ) := (one_mul _).symm
      _ ≤ Real.exp 1 * ((k + Wn + 1 : ℕ) : ℝ) := mul_le_mul he1 hle (Nat.cast_nonneg _) (Real.exp_pos 1).le
  have hdiv_lo : M_big⁻¹ * ((((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n) /
        (((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn)) ≤
      (Nat.factorial (k + rn + n) : ℝ) / (Nat.factorial (k + rn) : ℝ) := by
    calc _ = ((((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n)) /
            (M_big * (((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn)) := by field_simp [hM_pos.ne']
      _ ≤ _ := div_le_div₀ (by positivity) hfac_top.1 (by positivity) hfac_bot.2
  have hdiv_hi : (Nat.factorial (k + rn + n) : ℝ) / (Nat.factorial (k + rn) : ℝ) ≤
      M_big * ((((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n) /
        (((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn)) := by
    calc _ ≤ (M_big * (((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n)) /
            (((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn) :=
          div_le_div₀ (by positivity) hfac_top.2 (by positivity) hfac_bot.1
      _ = _ := by ring
  constructor
  · refine le_trans ?_ hlo_sw
    rw [hlo_eq]
    have hM2 : M_big⁻¹ ^ 2 ≤ M_big⁻¹ := by
      rw [sq]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hM_pos.le) (inv_le_one_of_one_le₀ hM_ge1)
    calc M_big⁻¹ ^ 2 * _ ≤ M_big⁻¹ * _ := mul_le_mul_of_nonneg_right hM2 (by positivity)
      _ ≤ 1 * ((Nat.factorial (k + rn + n) : ℝ) / (Nat.factorial (k + rn) : ℝ)) := by
            rw [one_mul]; exact hdiv_lo
      _ ≤ ((k + rn : ℕ) : ℝ) * ((Nat.factorial (k + rn + n) : ℝ) / (Nat.factorial (k + rn) : ℝ)) :=
            mul_le_mul_of_nonneg_right hkrn_ge1 (by positivity)
  · refine le_trans hhi_sw ?_
    rw [hhi_eq]
    have hM2_le : M_big * M_big ≤ M_big ^ 3 := by
      have h1 : M_big ^ 2 ≤ M_big ^ 3 := pow_le_pow_right₀ hM_ge1 (by decide)
      rwa [sq] at h1
    calc _ ≤ M_big * (M_big * _) := mul_le_mul htop_le hdiv_hi (by positivity) (by positivity)
      _ = (M_big * M_big) * _ := by ring
      _ ≤ M_big ^ 3 * _ := mul_le_mul_of_nonneg_right hM2_le (by positivity)

lemma Rhat_fun_stirling_bounds {A1A2 : ℝ} {F : Finset ℚ} {q_r p_r s n k : ℕ} {θ : ℚ}
    (hA : 0 < A1A2) (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (_hF1 : 1 ≤ F.card)
    (hFpos : ∀ θ' ∈ F, (0 : ℚ) < θ') (hFle1 : ∀ θ' ∈ F, θ' ≤ 1)
    (hθ : θ ∈ F) (hq_dvd : q_r ∣ n) (hn_q : 1 ≤ n / q_r)
    (hk2 : 2 ≤ k) :
    let r : ℝ := (p_r : ℝ) / (q_r : ℝ)
    let w : ℝ := 2 * r + 1
    let κ : ℝ := (k : ℝ) / (n : ℝ)
    let K_hi : ℝ := (Real.exp 1 * ((k + (2 * p_r + q_r) * (n / q_r) + 1 : ℕ) : ℝ)) ^
      ((2 * p_r + q_r + 3) * (F.card + s + 2))
    let K_lo : ℝ := K_hi⁻¹
    K_lo * (hFun A1A2 (q_r : ℝ) w r F.card s κ) ^ n ≤
      Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) ∧
    Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) ≤
      K_hi * (hFun A1A2 (q_r : ℝ) w r F.card s κ) ^ n := by
  dsimp only
  set r : ℝ := (p_r : ℝ) / (q_r : ℝ)
  set w : ℝ := 2 * r + 1
  set nq : ℕ := n / q_r
  have hqn : q_r * nq = n := Nat.mul_div_cancel' hq_dvd
  have hn1 : 1 ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hq_pos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq
  have hr_pos : 0 < r := by positivity
  have hw_pos : 0 < w := by positivity
  set rn : ℕ := p_r * nq
  set Wn : ℕ := (2 * p_r + q_r) * nq
  set κ : ℝ := (k : ℝ) / (n : ℝ)
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hFpos θ hθ
  have hθ_le1 : (θ : ℝ) ≤ 1 := by exact_mod_cast hFle1 θ hθ
  have hh_pow := Rhat_fun_hFun_pow_eq (A1A2 := A1A2) (F := F) (s := s) hA hq hp hq_dvd hn_q hk2
  -- Now compare every factorial / rising-factorial block in Rhat_fun with the Stirling powers in hh_pow!
  set M_big : ℝ := Real.exp 1 * ((k + Wn + 1 : ℕ) : ℝ)
  have hM_ge1 : 1 ≤ M_big := by
    have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hk1 : (1 : ℝ) ≤ ((k + Wn + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + Wn + 1)
    nlinarith
  have hM_pos : 0 < M_big := by linarith
  have hfac_ratio : ∀ m : ℕ, 1 ≤ m → m ≤ k + Wn + 1 →
      ((m : ℝ) / Real.exp 1) ^ m ≤ (Nat.factorial m : ℝ) ∧
      (Nat.factorial m : ℝ) ≤ M_big * ((m : ℝ) / Real.exp 1) ^ m := by
    intro m hm1 hmle
    have ⟨hlo, hhi⟩ := elem_stirling_bounds m hm1
    refine ⟨hlo, le_trans hhi ?_⟩
    have hm_le : (m : ℝ) ≤ ((k + Wn + 1 : ℕ) : ℝ) := by exact_mod_cast hmle
    have h1 : Real.exp 1 * (m : ℝ) ≤ M_big := mul_le_mul_of_nonneg_left hm_le (Real.exp_pos 1).le
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hWn_ge_rn_n : rn + n ≤ Wn := by
    dsimp only [Wn, rn]; nlinarith
  -- Sandwich each of the 4 pieces:
  -- Piece 1: n!^(s+1)
  have hP1 := hfac_ratio n hn1 (by omega)
  -- Piece 2: (nq)!^((2*p_r + q_r) * Fcard)
  have hnq_le : nq ≤ k + Wn + 1 := by dsimp only [Wn]; nlinarith
  have hP2 := hfac_ratio nq hn_q hnq_le
  -- Piece 3: prod_{θ' ∈ F} prod_{j=0}^{Wn-1} (k + j + θ + θ')
  have hnum_each : ∀ θ' ∈ F,
      M_big⁻¹ ^ 3 * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k)) ≤
        (∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) ∧
      (∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) ≤
        M_big ^ 3 * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k)) := by
    intro θ' hθ'
    have hα0 : 0 < (θ : ℝ) + (θ' : ℝ) := by
      have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
      linarith
    have hα2 : (θ : ℝ) + (θ' : ℝ) ≤ 2 := by
      have : (θ' : ℝ) ≤ 1 := by exact_mod_cast hFle1 θ' hθ'
      linarith
    have hrew : (∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) =
        ∏ j ∈ Finset.range Wn, (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ))) := by
      refine Finset.prod_congr rfl (fun j _ => by push_cast; ring)
    rw [hrew]
    have ⟨hsw_lo, hsw_hi⟩ := prod_shift_fac_sandwich (M := Wn) hk2 hα0 hα2
    -- Note: (k + Wn - 1)! = (k + Wn)! / (k + Wn), (k - 1)! = k! / k, (k + Wn + 1)! = (k + Wn + 1) * (k + Wn)!, (k + 1)! = (k + 1) * k!
    have hfac_kWn := hfac_ratio (k + Wn) (by omega) (by omega)
    have hfac_k := hfac_ratio k (by omega) (by omega)
    have hlo_eq : (Nat.factorial (k + Wn - 1) : ℝ) / (Nat.factorial (k - 1) : ℝ) =
        ((k : ℝ) / ((k + Wn : ℕ) : ℝ)) * ((Nat.factorial (k + Wn) : ℝ) / (Nat.factorial k : ℝ)) := by
      have h1 : (Nat.factorial (k + Wn) : ℝ) = ((k + Wn : ℕ) : ℝ) * (Nat.factorial (k + Wn - 1) : ℝ) := by
        have hnat : k + Wn = (k + Wn - 1) + 1 := by omega
        conv_lhs => rw [hnat, Nat.factorial_succ, Nat.cast_mul]
        congr 1; exact_mod_cast hnat.symm
      have h2 : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
        have hnat : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hnat, Nat.factorial_succ, Nat.cast_mul]
        congr 1; exact_mod_cast hnat.symm
      rw [h1, h2]
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hkWn_ne : ((k + Wn : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k + Wn ≠ 0)
      field_simp [hk_ne, hkWn_ne]
    have hhi_eq : (Nat.factorial (k + Wn + 1) : ℝ) / (Nat.factorial (k + 1) : ℝ) =
        (((k + Wn + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          ((Nat.factorial (k + Wn) : ℝ) / (Nat.factorial k : ℝ)) := by
      rw [Nat.factorial_succ (k + Wn), Nat.factorial_succ k, Nat.cast_mul, Nat.cast_mul]
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have hge_M1 : M_big⁻¹ ≤ (k : ℝ) / ((k + Wn : ℕ) : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hM_pos (by positivity)]
      have h1 : ((k + Wn : ℕ) : ℝ) ≤ M_big := by
        have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hle : ((k + Wn : ℕ) : ℝ) ≤ ((k + Wn + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + Wn ≤ k + Wn + 1)
        dsimp only [M_big]
        calc ((k + Wn : ℕ) : ℝ) = 1 * ((k + Wn : ℕ) : ℝ) := (one_mul _).symm
          _ ≤ Real.exp 1 * ((k + Wn + 1 : ℕ) : ℝ) := mul_le_mul he1 hle (Nat.cast_nonneg _) (Real.exp_pos 1).le
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      calc 1 * ((k + Wn : ℕ) : ℝ) = ((k + Wn : ℕ) : ℝ) := one_mul _
        _ ≤ M_big := h1
        _ = 1 * M_big := (one_mul _).symm
        _ ≤ (k : ℝ) * M_big := mul_le_mul_of_nonneg_right hk1 hM_pos.le
    have hle_M1 : ((k + Wn + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ M_big := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have hle : ((k + Wn + 1 : ℕ) : ℝ) ≤ M_big := by
        have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        dsimp only [M_big]
        calc ((k + Wn + 1 : ℕ) : ℝ) = 1 * ((k + Wn + 1 : ℕ) : ℝ) := (one_mul _).symm
          _ ≤ Real.exp 1 * ((k + Wn + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right he1 (Nat.cast_nonneg _)
      exact le_trans (div_le_self (by positivity) hk1) hle
    have hdiv_lo : M_big⁻¹ * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k)) ≤
        (Nat.factorial (k + Wn) : ℝ) / (Nat.factorial k : ℝ) := by
      calc M_big⁻¹ * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k))
          = ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn)) / (M_big * (((k : ℝ) / Real.exp 1) ^ k)) := by
              field_simp [hM_pos.ne']
        _ ≤ (Nat.factorial (k + Wn) : ℝ) / (Nat.factorial k : ℝ) :=
              div_le_div₀ (by positivity) hfac_kWn.1 (by positivity) hfac_k.2
    have hdiv_hi : (Nat.factorial (k + Wn) : ℝ) / (Nat.factorial k : ℝ) ≤
        M_big * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k)) := by
      calc (Nat.factorial (k + Wn) : ℝ) / (Nat.factorial k : ℝ)
          ≤ (M_big * (((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn)) / (((k : ℝ) / Real.exp 1) ^ k) :=
              div_le_div₀ (by positivity) hfac_kWn.2 (by positivity) hfac_k.1
        _ = M_big * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k)) := by
              ring
    constructor
    · refine le_trans ?_ hsw_lo
      rw [hlo_eq]
      have hM3 : M_big⁻¹ ^ 3 ≤ M_big⁻¹ * M_big⁻¹ := by
        have hinv_le1 : M_big⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM_ge1
        have hinv_nn : 0 ≤ M_big⁻¹ := by positivity
        nlinarith [sq_nonneg M_big⁻¹]
      calc M_big⁻¹ ^ 3 * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k))
          ≤ (M_big⁻¹ * M_big⁻¹) * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k)) :=
              mul_le_mul_of_nonneg_right hM3 (by positivity)
        _ = M_big⁻¹ * (M_big⁻¹ * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k))) := by
              ring
        _ ≤ ((k : ℝ) / ((k + Wn : ℕ) : ℝ)) * ((Nat.factorial (k + Wn) : ℝ) / (Nat.factorial k : ℝ)) :=
              mul_le_mul hge_M1 hdiv_lo (by positivity) (by positivity)
    · refine le_trans hsw_hi ?_
      rw [hhi_eq]
      have hM2_le : M_big * M_big ≤ M_big ^ 3 := by nlinarith
      calc (((k + Wn + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((Nat.factorial (k + Wn) : ℝ) / (Nat.factorial k : ℝ))
          ≤ M_big * (M_big * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k))) :=
              mul_le_mul hle_M1 hdiv_hi (by positivity) (by positivity)
        _ = (M_big * M_big) * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k)) := by
              ring
        _ ≤ M_big ^ 3 * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k)) :=
              mul_le_mul_of_nonneg_right hM2_le (by positivity)
  -- Piece 4: denominator prod_{j=0}^n (k + rn + j + θ)
  have hden_one := Rhat_fun_stirling_den_one hq hp hq_dvd hn_q hk2 hθ_pos hθ_le1
  -- Combine all pieces cleanly!
  set E_big : ℕ := (2 * p_r + q_r + 3) * (F.card + s + 2)
  have hnum_prod_lo : M_big⁻¹ ^ (3 * F.card) *
      ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k)) ^ F.card ≤
      ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ)) := by
    calc _ = ∏ _θ' ∈ F, (M_big⁻¹ ^ 3 * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) /
              (((k : ℝ) / Real.exp 1) ^ k))) := by
            rw [Finset.prod_const, mul_pow, ← pow_mul]
      _ ≤ _ := prod_le_prod_real (fun _ _ => by positivity) (fun θ' hθ' => (hnum_each θ' hθ').1)
  have hnum_prod_hi : (∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) ≤
      M_big ^ (3 * F.card) *
      ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k)) ^ F.card := by
    calc _ ≤ ∏ _θ' ∈ F, (M_big ^ 3 * ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) /
              (((k : ℝ) / Real.exp 1) ^ k))) :=
            prod_le_prod_real (fun θ' hθ' => Finset.prod_nonneg (fun j _ => by
              have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
              positivity)) (fun θ' hθ' => (hnum_each θ' hθ').2)
      _ = _ := by rw [Finset.prod_const, mul_pow, ← pow_mul]
  have hden_pow_eq : (∏ j ∈ Finset.range (n + 1), (((k : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ)) ^ (s + 1)) =
      (∏ j ∈ Finset.range (n + 1), (((k : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ))) ^ (s + 1) :=
    Finset.prod_pow _ _ _
  have hden_pow_lo : M_big⁻¹ ^ (2 * (s + 1)) *
      ((((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n) /
          (((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn)) ^ (s + 1) ≤
      ∏ j ∈ Finset.range (n + 1), (((k : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ)) ^ (s + 1) := by
    rw [hden_pow_eq, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hden_one.1 (s + 1)
  have hden_pow_hi : (∏ j ∈ Finset.range (n + 1), (((k : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ)) ^ (s + 1)) ≤
      M_big ^ (3 * (s + 1)) *
      ((((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n) /
          (((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn)) ^ (s + 1) := by
    rw [hden_pow_eq, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (Finset.prod_nonneg (fun j _ => by positivity)) hden_one.2 (s + 1)
  have hP1_lo : (((n : ℝ) / Real.exp 1) ^ n) ^ (s + 1) ≤ (Nat.factorial n : ℝ) ^ (s + 1) :=
    pow_le_pow_left₀ (by positivity) hP1.1 (s + 1)
  have hP1_hi : (Nat.factorial n : ℝ) ^ (s + 1) ≤
      M_big ^ (s + 1) * (((n : ℝ) / Real.exp 1) ^ n) ^ (s + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hP1.2 (s + 1)
  have hP2_lo : (((nq : ℝ) / Real.exp 1) ^ nq) ^ ((2 * p_r + q_r) * F.card) ≤
      (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card) :=
    pow_le_pow_left₀ (by positivity) hP2.1 _
  have hP2_hi : (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card) ≤
      M_big ^ ((2 * p_r + q_r) * F.card) *
        (((nq : ℝ) / Real.exp 1) ^ nq) ^ ((2 * p_r + q_r) * F.card) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hP2.2 _
  have hfac_div_lo : M_big⁻¹ ^ ((2 * p_r + q_r) * F.card) *
      ((((n : ℝ) / Real.exp 1) ^ n) ^ (s + 1) /
        (((nq : ℝ) / Real.exp 1) ^ nq) ^ ((2 * p_r + q_r) * F.card)) ≤
      (Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card) := by
    have hfac_nq_pos : (0 : ℝ) < (Nat.factorial nq : ℝ) := by exact_mod_cast Nat.factorial_pos nq
    have h1 : ((((n : ℝ) / Real.exp 1) ^ n) ^ (s + 1)) /
        (M_big ^ ((2 * p_r + q_r) * F.card) * (((nq : ℝ) / Real.exp 1) ^ nq) ^ ((2 * p_r + q_r) * F.card)) ≤
        (Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card) :=
      div_le_div₀ (by positivity) hP1_lo (by positivity) hP2_hi
    refine le_trans (le_of_eq ?_) h1
    rw [inv_pow]; field_simp [hM_pos.ne']
  have hfac_div_hi : (Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card) ≤
      M_big ^ (s + 1) * ((((n : ℝ) / Real.exp 1) ^ n) ^ (s + 1) /
        (((nq : ℝ) / Real.exp 1) ^ nq) ^ ((2 * p_r + q_r) * F.card)) := by
    have hnq_pos' : (0 : ℝ) < (nq : ℝ) := by exact_mod_cast hn_q
    have h1 : (Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card) ≤
        (M_big ^ (s + 1) * (((n : ℝ) / Real.exp 1) ^ n) ^ (s + 1)) /
          (((nq : ℝ) / Real.exp 1) ^ nq) ^ ((2 * p_r + q_r) * F.card) :=
      div_le_div₀ (by positivity) hP1_hi (by positivity) hP2_lo
    refine le_trans h1 (le_of_eq (by ring))
  have hE_lo : (2 * p_r + q_r) * F.card + 3 * F.card + 3 * (s + 1) ≤ E_big := by
    dsimp only [E_big]
    have h3 : 3 ≤ 2 * p_r + q_r + 3 := Nat.le_add_left 3 _
    calc (2 * p_r + q_r) * F.card + 3 * F.card + 3 * (s + 1)
        = (2 * p_r + q_r + 3) * F.card + 3 * (s + 1) := by ring
      _ ≤ (2 * p_r + q_r + 3) * F.card + (2 * p_r + q_r + 3) * (s + 2) :=
          Nat.add_le_add_left (Nat.mul_le_mul h3 (by omega)) _
      _ = (2 * p_r + q_r + 3) * (F.card + s + 2) := by ring
  have hE_hi : (s + 1) + 1 + 3 * F.card + 2 * (s + 1) ≤ E_big := by
    dsimp only [E_big]
    have h3 : 3 ≤ 2 * p_r + q_r + 3 := Nat.le_add_left 3 _
    calc (s + 1) + 1 + 3 * F.card + 2 * (s + 1)
        = 3 * F.card + (3 * (s + 1) + 1) := by ring
      _ ≤ (2 * p_r + q_r + 3) * F.card + (2 * p_r + q_r + 3) * (s + 2) := by
          have h1 : 3 * F.card ≤ (2 * p_r + q_r + 3) * F.card := Nat.mul_le_mul_right _ h3
          have h2 : 3 * (s + 1) + 1 ≤ 3 * (s + 2) := by omega
          have h4 : 3 * (s + 2) ≤ (2 * p_r + q_r + 3) * (s + 2) := Nat.mul_le_mul_right _ h3
          omega
      _ = (2 * p_r + q_r + 3) * (F.card + s + 2) := by ring
  have hMpow_lo : (M_big ^ E_big)⁻¹ ≤
      M_big⁻¹ ^ ((2 * p_r + q_r) * F.card + 3 * F.card + 3 * (s + 1)) := by
    rw [← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hM_ge1) hE_lo
  have hMpow_hi : M_big ^ ((s + 1) + 1 + 3 * F.card + 2 * (s + 1)) ≤ M_big ^ E_big :=
    pow_le_pow_right₀ hM_ge1 hE_hi
  -- Assemble Rhat_fun bounds
  set S_A := A1A2 ^ n
  set S_fac := (((n : ℝ) / Real.exp 1) ^ n) ^ (s + 1) /
      (((nq : ℝ) / Real.exp 1) ^ nq) ^ ((2 * p_r + q_r) * F.card)
  set S_num := ((((k + Wn : ℕ) : ℝ) / Real.exp 1) ^ (k + Wn) / (((k : ℝ) / Real.exp 1) ^ k)) ^ F.card
  set S_den := ((((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n) /
      (((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn)) ^ (s + 1)
  have hS_pos : 0 < S_A ∧ 0 < S_fac ∧ 0 < S_num ∧ 0 < S_den := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hnq_pos : (0 : ℝ) < (nq : ℝ) := by exact_mod_cast hn_q
    exact ⟨by positivity, by positivity, by positivity, by positivity⟩
  have hkt_ge1 : 1 ≤ (k : ℝ) + (θ : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hkt_le_M : (k : ℝ) + (θ : ℝ) ≤ M_big := by
    have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : (k : ℝ) + (θ : ℝ) ≤ ((k + Wn + 1 : ℕ) : ℝ) := by
      push_cast; linarith only [hθ_le1, Nat.cast_nonneg (α := ℝ) Wn]
    dsimp only [M_big]
    calc (k : ℝ) + (θ : ℝ) ≤ ((k + Wn + 1 : ℕ) : ℝ) := hle
      _ = 1 * ((k + Wn + 1 : ℕ) : ℝ) := (one_mul _).symm
      _ ≤ Real.exp 1 * ((k + Wn + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right he1 (Nat.cast_nonneg _)
  have hh_S : (hFun A1A2 (q_r : ℝ) w r F.card s κ) ^ n = S_A * S_fac * S_num / S_den := by
    rw [hh_pow]
    dsimp only [S_A, S_fac, S_num, S_den]
    have h1 : ((((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn) /
          (((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n)) =
        ((((k + rn + n : ℕ) : ℝ) / Real.exp 1) ^ (k + rn + n) /
          (((k + rn : ℕ) : ℝ) / Real.exp 1) ^ (k + rn))⁻¹ := (inv_div _ _).symm
    rw [h1, inv_pow, div_eq_mul_inv]
    ring
  rw [hh_S]
  unfold Rhat_fun
  dsimp only
  have hA_nn : 0 ≤ S_A := le_of_lt hS_pos.1
  constructor
  · have hnum_lo : (M_big⁻¹ ^ ((2 * p_r + q_r) * F.card) * M_big⁻¹ ^ (3 * F.card)) * (S_A * S_fac * S_num) ≤
        S_A * ((Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card)) *
          (((k : ℝ) + (θ : ℝ)) * ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) := by
      have h1 : (M_big⁻¹ ^ ((2 * p_r + q_r) * F.card) * S_fac) * (1 * (M_big⁻¹ ^ (3 * F.card) * S_num)) ≤
          ((Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card)) *
            (((k : ℝ) + (θ : ℝ)) * ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) :=
        mul_le_mul hfac_div_lo (mul_le_mul hkt_ge1 hnum_prod_lo (by positivity) (by positivity))
          (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 hA_nn
      refine le_trans (le_of_eq (by ring)) (le_trans h2 (le_of_eq (by ring)))
    have hnum_nn : 0 ≤ S_A * ((Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card)) *
        (((k : ℝ) + (θ : ℝ)) * ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) :=
      mul_nonneg (mul_nonneg hA_nn (by positivity))
        (mul_nonneg (by positivity)
          (Finset.prod_nonneg (fun θ' hθ' => Finset.prod_nonneg (fun j _ => by
            have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
            positivity))))
    have hdiv : ((M_big⁻¹ ^ ((2 * p_r + q_r) * F.card) * M_big⁻¹ ^ (3 * F.card)) * (S_A * S_fac * S_num)) /
        (M_big ^ (3 * (s + 1)) * S_den) ≤
        S_A * ((Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card)) *
          (((k : ℝ) + (θ : ℝ)) * ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) /
        (∏ j ∈ Finset.range (n + 1), (((k : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ)) ^ (s + 1)) :=
      div_le_div₀ hnum_nn hnum_lo
        (Finset.prod_pos (fun j _ => by positivity)) hden_pow_hi
    refine le_trans ?_ hdiv
    have hpow_combine : (M_big⁻¹ ^ ((2 * p_r + q_r) * F.card) * M_big⁻¹ ^ (3 * F.card)) * (S_A * S_fac * S_num) /
        (M_big ^ (3 * (s + 1)) * S_den) =
        M_big⁻¹ ^ ((2 * p_r + q_r) * F.card + 3 * F.card + 3 * (s + 1)) * (S_A * S_fac * S_num / S_den) := by
      simp only [pow_add, inv_pow]
      field_simp [hM_pos.ne', hS_pos.2.2.2.ne']
    rw [hpow_combine]
    exact mul_le_mul_of_nonneg_right hMpow_lo (by positivity)
  · have hnum_hi :
        S_A * ((Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card)) *
          (((k : ℝ) + (θ : ℝ)) * ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) ≤
        (M_big ^ (s + 1) * M_big * M_big ^ (3 * F.card)) * (S_A * S_fac * S_num) := by
      have h1 :
          ((Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card)) *
            (((k : ℝ) + (θ : ℝ)) * ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) ≤
          (M_big ^ (s + 1) * S_fac) * (M_big * (M_big ^ (3 * F.card) * S_num)) :=
        mul_le_mul hfac_div_hi
          (mul_le_mul hkt_le_M hnum_prod_hi
            (Finset.prod_nonneg (fun θ' hθ' => Finset.prod_nonneg (fun j _ => by
              have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
              positivity))) (by positivity))
          (mul_nonneg (by positivity)
            (Finset.prod_nonneg (fun θ' hθ' => Finset.prod_nonneg (fun j _ => by
              have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
              positivity)))) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 hA_nn
      refine le_trans (le_of_eq (by ring)) (le_trans h2 (le_of_eq (by ring)))
    have hdiv :
        S_A * ((Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card)) *
          (((k : ℝ) + (θ : ℝ)) * ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) /
        (∏ j ∈ Finset.range (n + 1), (((k : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ)) ^ (s + 1)) ≤
        ((M_big ^ (s + 1) * M_big * M_big ^ (3 * F.card)) * (S_A * S_fac * S_num)) /
        (M_big⁻¹ ^ (2 * (s + 1)) * S_den) :=
      div_le_div₀ (by positivity) hnum_hi (by positivity) hden_pow_lo
    refine le_trans hdiv ?_
    have hpow_combine : (M_big ^ (s + 1) * M_big * M_big ^ (3 * F.card)) * (S_A * S_fac * S_num) /
        (M_big⁻¹ ^ (2 * (s + 1)) * S_den) =
        M_big ^ ((s + 1) + 1 + 3 * F.card + 2 * (s + 1)) * (S_A * S_fac * S_num / S_den) := by
      simp only [pow_add, pow_one, inv_pow]
      field_simp [hM_pos.ne', hS_pos.2.2.2.ne']
    rw [hpow_combine]
    exact mul_le_mul_of_nonneg_right hMpow_hi (by positivity)

lemma Rhat_fun_step_ratio {A1A2 : ℝ} {F : Finset ℚ} {q_r p_r s n : ℕ} {t : ℝ}
    (hA : 0 < A1A2) (hFpos : ∀ θ' ∈ F, (0 : ℚ) < θ') (ht : 0 < t)
    (hWn : 1 ≤ (2 * p_r + q_r) * (n / q_r)) :
    Rhat_fun A1A2 F q_r p_r s n (t + 1) / Rhat_fun A1A2 F q_r p_r s n t =
      ((t + 1) / t) *
      (∏ θ' ∈ F, (t + (((2 * p_r + q_r) * (n / q_r) : ℕ) : ℝ) + (θ' : ℝ)) / (t + (θ' : ℝ))) *
      ((t + ((p_r * (n / q_r) : ℕ) : ℝ)) /
        (t + ((p_r * (n / q_r) : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ))) ^ (s + 1) := by
  set Wn := (2 * p_r + q_r) * (n / q_r)
  set rn := p_r * (n / q_r)
  have hshift_prod : ∀ (M : ℕ) (a : ℝ), 1 ≤ M → (∀ j ≤ M, 0 < a + (j : ℝ)) →
      (∏ j ∈ Finset.range M, (a + 1 + (j : ℝ))) / (∏ j ∈ Finset.range M, (a + (j : ℝ))) =
        (a + (M : ℝ)) / a := by
    intro M a hM ha
    rcases M with _ | M'
    · omega
    · have hnum : (∏ j ∈ Finset.range (M' + 1), (a + 1 + (j : ℝ))) =
          (∏ j ∈ Finset.range M', (a + ((j + 1 : ℕ) : ℝ))) * (a + ((M' + 1 : ℕ) : ℝ)) := by
        rw [Finset.prod_range_succ]
        congr 1
        · refine Finset.prod_congr rfl (fun j _ => by push_cast; ring)
        · push_cast; ring
      have hden : (∏ j ∈ Finset.range (M' + 1), (a + (j : ℝ))) =
          a * ∏ j ∈ Finset.range M', (a + ((j + 1 : ℕ) : ℝ)) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.cast_zero, add_zero, mul_comm]
      have hmid_ne : (∏ j ∈ Finset.range M', (a + ((j + 1 : ℕ) : ℝ))) ≠ 0 :=
        (Finset.prod_pos (fun j hj => ha (j + 1) (by rw [Finset.mem_range] at hj; omega))).ne'
      rw [hnum, hden, mul_comm a _, mul_div_mul_left _ _ hmid_ne]
  have hnum_ratio :
      (∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (t + 1 + (j : ℝ) + (θ' : ℝ))) /
      (∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (t + (j : ℝ) + (θ' : ℝ))) =
      ∏ θ' ∈ F, (t + (Wn : ℝ) + (θ' : ℝ)) / (t + (θ' : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun θ' hθ' => ?_)
    have hθ'_pos : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
    have h1 : (∏ j ∈ Finset.range Wn, (t + 1 + (j : ℝ) + (θ' : ℝ))) =
        ∏ j ∈ Finset.range Wn, ((t + (θ' : ℝ)) + 1 + (j : ℝ)) :=
      Finset.prod_congr rfl (fun j _ => by ring)
    have h2 : (∏ j ∈ Finset.range Wn, (t + (j : ℝ) + (θ' : ℝ))) =
        ∏ j ∈ Finset.range Wn, ((t + (θ' : ℝ)) + (j : ℝ)) :=
      Finset.prod_congr rfl (fun j _ => by ring)
    rw [h1, h2, hshift_prod Wn (t + (θ' : ℝ)) hWn (fun j _ => by positivity)]
    congr 1; ring
  have hden_ratio :
      (∏ j ∈ Finset.range (n + 1), (t + (rn : ℝ) + (j : ℝ)) ^ (s + 1)) /
      (∏ j ∈ Finset.range (n + 1), (t + 1 + (rn : ℝ) + (j : ℝ)) ^ (s + 1)) =
      ((t + (rn : ℝ)) / (t + (rn : ℝ) + ((n + 1 : ℕ) : ℝ))) ^ (s + 1) := by
    rw [Finset.prod_pow, Finset.prod_pow, ← div_pow]
    congr 1
    have h1 : (∏ j ∈ Finset.range (n + 1), (t + 1 + (rn : ℝ) + (j : ℝ))) =
        ∏ j ∈ Finset.range (n + 1), ((t + (rn : ℝ)) + 1 + (j : ℝ)) :=
      Finset.prod_congr rfl (fun j _ => by ring)
    rw [h1, ← inv_div, hshift_prod (n + 1) (t + (rn : ℝ)) (by omega) (fun j _ => by positivity), inv_div]
  unfold Rhat_fun
  dsimp only
  set C0 := A1A2 ^ n * ((Nat.factorial n : ℝ) ^ (s + 1) /
      ((Nat.factorial (n / q_r) : ℝ) ^ ((2 * p_r + q_r) * F.card)))
  have hC0_ne : C0 ≠ 0 := by
    dsimp only [C0]
    have h1 : (Nat.factorial n : ℝ) ^ (s + 1) ≠ 0 := by exact_mod_cast (pow_pos (Nat.factorial_pos n) _).ne'
    have h2 : (Nat.factorial (n / q_r) : ℝ) ^ ((2 * p_r + q_r) * F.card) ≠ 0 := by
      exact_mod_cast (pow_pos (Nat.factorial_pos (n / q_r)) _).ne'
    exact mul_ne_zero (pow_pos hA n).ne' (div_ne_zero h1 h2)
  set N1 := ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (t + 1 + (j : ℝ) + (θ' : ℝ))
  set N0 := ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (t + (j : ℝ) + (θ' : ℝ))
  set D1 := ∏ j ∈ Finset.range (n + 1), (t + 1 + (rn : ℝ) + (j : ℝ)) ^ (s + 1)
  set D0 := ∏ j ∈ Finset.range (n + 1), (t + (rn : ℝ) + (j : ℝ)) ^ (s + 1)
  have hN0_ne : N0 ≠ 0 := by
    refine (Finset.prod_pos (fun θ' hθ' => Finset.prod_pos (fun j _ => ?_))).ne'
    have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
    positivity
  have hD1_ne : D1 ≠ 0 := (Finset.prod_pos (fun j _ => by positivity)).ne'
  have hD0_ne : D0 ≠ 0 := (Finset.prod_pos (fun j _ => by positivity)).ne'
  rw [← hnum_ratio, ← hden_ratio]
  field_simp [hC0_ne, ht.ne', hN0_ne, hD1_ne, hD0_ne]

lemma Rhat_fun_small_mono {A1A2 : ℝ} {F : Finset ℚ} {q_r p_r s n : ℕ}
    (hA : 0 < A1A2) (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hF1 : 1 ≤ F.card)
    (hFpos : ∀ θ' ∈ F, (0 : ℚ) < θ') (hFle1 : ∀ θ' ∈ F, θ' ≤ 1)
    (hq_dvd : q_r ∣ n) (_hn_q : 1 ≤ n / q_r)
    {c1 : ℝ} (hc1_pos : 0 < c1) (hc1_le : c1 ≤ min (1 / 2) (1 / (4 * (((p_r : ℝ) / (q_r : ℝ) + 2) / ((p_r : ℝ) / (q_r : ℝ))) ^ (s + 1))))
    (hn_big : 1 / c1 ≤ (n : ℝ)) (hn2 : 2 ≤ n)
    {θ : ℚ} (hθ : θ ∈ F) {k : ℕ} (hk : (k : ℝ) ≤ c1 * (n : ℝ)) :
    Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) ≤
      Rhat_fun A1A2 F q_r p_r s n (((k + 1 : ℕ) : ℝ) + (θ : ℝ)) := by
  set r : ℝ := (p_r : ℝ) / (q_r : ℝ)
  set w : ℝ := 2 * r + 1
  set Wn := (2 * p_r + q_r) * (n / q_r)
  set rn := p_r * (n / q_r)
  have hq_pos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq
  have hr_pos : 0 < r := by positivity
  have hqn : (q_r : ℝ) * ((n / q_r : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hq_dvd
  have hWn_real : (Wn : ℝ) = w * (n : ℝ) := by
    dsimp only [Wn, w, r]; push_cast; field_simp [hq_pos.ne']; linarith
  have hrn_real : (rn : ℝ) = r * (n : ℝ) := by
    dsimp only [rn, r]; push_cast; field_simp [hq_pos.ne']; linarith
  have hWn1 : 1 ≤ Wn := by dsimp only [Wn]; nlinarith
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hFpos θ hθ
  have hθ_le1 : (θ : ℝ) ≤ 1 := by exact_mod_cast hFle1 θ hθ
  set t : ℝ := (k : ℝ) + (θ : ℝ)
  have ht_pos : 0 < t := by positivity
  have hR_pos : 0 < Rhat_fun A1A2 F q_r p_r s n t := Rhat_fun_pos hA hFpos ht_pos
  have hcast : ((k + 1 : ℕ) : ℝ) + (θ : ℝ) = t + 1 := by dsimp only [t]; push_cast; ring
  rw [hcast, ← one_le_div hR_pos, Rhat_fun_step_ratio hA hFpos ht_pos hWn1]
  have hc1_half : c1 ≤ 1 / 2 := le_trans hc1_le (min_le_left _ _)
  have hc1_bound : c1 ≤ 1 / (4 * ((r + 2) / r) ^ (s + 1)) := le_trans hc1_le (min_le_right _ _)
  have hc1n_ge1 : 1 ≤ c1 * (n : ℝ) := by
    have := (div_le_iff₀ hc1_pos).mp hn_big
    linarith
  have ht_le : t + 1 ≤ 3 * c1 * (n : ℝ) := by
    dsimp only [t]; linarith
  have hfac_num : ∀ θ' ∈ F, 1 / (3 * c1) ≤ (t + (Wn : ℝ) + (θ' : ℝ)) / (t + (θ' : ℝ)) := by
    intro θ' hθ'
    have hθ'_pos : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
    have hθ'_le1 : (θ' : ℝ) ≤ 1 := by exact_mod_cast hFle1 θ' hθ'
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hw_ge1 : 1 ≤ w := by dsimp only [w]; linarith
    have h1 : t + (θ' : ℝ) ≤ 3 * c1 * (n : ℝ) := by linarith
    have h2 : (n : ℝ) ≤ (Wn : ℝ) := by rw [hWn_real]; nlinarith
    nlinarith
  have hprod_ge : 1 / (3 * c1) ≤ ∏ θ' ∈ F, (t + (Wn : ℝ) + (θ' : ℝ)) / (t + (θ' : ℝ)) := by
    have hge1 : 1 ≤ 1 / (3 * c1) := by
      rw [one_le_div (by positivity)]
      have h1 : 1 ≤ ((r + 2) / r) ^ (s + 1) := one_le_pow₀ (by rw [one_le_div hr_pos]; linarith)
      have h2 : c1 * (4 * ((r + 2) / r) ^ (s + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hc1_bound
      nlinarith
    have hpow : (1 / (3 * c1)) ^ F.card ≤ ∏ θ' ∈ F, (t + (Wn : ℝ) + (θ' : ℝ)) / (t + (θ' : ℝ)) := by
      rw [← Finset.prod_const]
      exact prod_le_prod_real (fun _ _ => by positivity) hfac_num
    exact le_trans (le_self_pow₀ hge1 (by omega : F.card ≠ 0)) hpow
  have hden_ge : r / (r + 2) ≤ (t + (rn : ℝ)) / (t + (rn : ℝ) + ((n + 1 : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hrn_r : (rn : ℝ) = r * (n : ℝ) := hrn_real
    have hnat1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [hrn_r, hnat1]
    nlinarith
  have hden_pow : (r / (r + 2)) ^ (s + 1) ≤
      ((t + (rn : ℝ)) / (t + (rn : ℝ) + ((n + 1 : ℕ) : ℝ))) ^ (s + 1) :=
    pow_le_pow_left₀ (by positivity) hden_ge (s + 1)
  have ht1_ge1 : 1 ≤ (t + 1) / t := by rw [one_le_div ht_pos]; linarith
  have hprod_ge1 : 1 ≤ (1 / (3 * c1)) * (r / (r + 2)) ^ (s + 1) := by
    have hinv : (r / (r + 2)) ^ (s + 1) = (((r + 2) / r) ^ (s + 1))⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv]
    have h2 : c1 * (4 * ((r + 2) / r) ^ (s + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hc1_bound
    have hpos_p : 0 < ((r + 2) / r) ^ (s + 1) := by positivity
    rw [one_div, ← mul_inv, le_inv_comm₀ (by norm_num) (by positivity), inv_one]
    nlinarith
  have hprod_nn : 0 ≤ ∏ θ' ∈ F, (t + (Wn : ℝ) + (θ' : ℝ)) / (t + (θ' : ℝ)) := by
    refine Finset.prod_nonneg (fun θ' hθ' => ?_)
    have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
    positivity
  calc (1 : ℝ) ≤ 1 * ((1 / (3 * c1)) * (r / (r + 2)) ^ (s + 1)) := by linarith
    _ ≤ ((t + 1) / t) * ((∏ θ' ∈ F, (t + (Wn : ℝ) + (θ' : ℝ)) / (t + (θ' : ℝ))) *
          ((t + (rn : ℝ)) / (t + (rn : ℝ) + ((n + 1 : ℕ) : ℝ))) ^ (s + 1)) :=
        mul_le_mul ht1_ge1 (mul_le_mul hprod_ge hden_pow (by positivity) hprod_nn)
          (by positivity) (by positivity)
    _ = _ := by ring

lemma Rhat_fun_tail_bound {A1A2 : ℝ} {F : Finset ℚ} {q_r p_r s n k : ℕ}
    (hA : 0 < A1A2) (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hF1 : 1 ≤ F.card)
    (hFpos : ∀ θ' ∈ F, (0 : ℚ) < θ') (hFle1 : ∀ θ' ∈ F, θ' ≤ 1)
    (hq_dvd : q_r ∣ n) (_hn_q : 1 ≤ n / q_r)
    (hs_big : 10 * (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (F.card : ℝ) ≤ (s : ℝ))
    {g0 : ℝ} (hg0 : 0 < g0)
    (hn_large : max (2 * p_r + q_r + 3) (⌈(A1A2 * 2 ^ (s + 1) * 4 / g0)⌉₊ + 2) ≤ n)
    {θ : ℚ} (hθ : θ ∈ F) (hk : n ^ 10 < k) :
    Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) ≤ (g0 / 4) ^ n * ((k : ℝ) ^ 2)⁻¹ := by
  set Wn := (2 * p_r + q_r) * (n / q_r)
  set rn := p_r * (n / q_r)
  have hn_ge3 : 3 ≤ n := le_trans (by omega) (le_trans (le_max_left _ _) hn_large)
  have hqn : q_r * (n / q_r) = n := Nat.mul_div_cancel' hq_dvd
  have hWnF_le : 2 * (Wn * F.card) ≤ s * n := by
    have hq_pos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq
    have hqn_r : (q_r : ℝ) * ((n / q_r : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hqn
    have h1 : 10 * (Wn : ℝ) * (F.card : ℝ) ≤ (s : ℝ) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hs_big (by positivity : (0 : ℝ) ≤ (n : ℝ))
      have hrew : 10 * (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (F.card : ℝ) * (n : ℝ) =
          10 * (Wn : ℝ) * (F.card : ℝ) := by
        dsimp only [Wn]; push_cast; field_simp [hq_pos.ne']; linarith
      linarith
    have hnat : 10 * (Wn * F.card) ≤ s * n := by
      have h1' : ((10 * (Wn * F.card) : ℕ) : ℝ) ≤ ((s * n : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h1'
    omega
  have hs3 : 3 ≤ s := by
    have h1 : 1 ≤ ((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ) := by
      rw [one_le_div (by exact_mod_cast hq : (0 : ℝ) < (q_r : ℝ))]
      exact_mod_cast (by omega : q_r ≤ 2 * p_r + q_r)
    have hF : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF1
    have hs10 : (10 : ℝ) ≤ (s : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (3 : ℝ) ≤ (s : ℝ))
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hFpos θ hθ
  have hθ_le1 : (θ : ℝ) ≤ 1 := by exact_mod_cast hFle1 θ hθ
  have hWn_lt_k : Wn + 2 ≤ k := by
    have h1 : 2 * p_r + q_r + 3 ≤ n := le_trans (le_max_left _ _) hn_large
    have h2 : Wn ≤ (2 * p_r + q_r) * n := Nat.mul_le_mul_left _ (Nat.div_le_self n q_r)
    have h3 : n ^ 2 ≤ n ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- Numerator product <= (2 * k)^(1 + Wn * F.card)
  have hnum_le : ((k : ℝ) + (θ : ℝ)) *
      ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ)) ≤
      (2 * (k : ℝ)) ^ (1 + Wn * F.card) := by
    have h1 : (k : ℝ) + (θ : ℝ) ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    have h2 : (∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) ≤
        (2 * (k : ℝ)) ^ (Wn * F.card) := by
      have hinner : ∀ θ' ∈ F, (∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) ≤
          (2 * (k : ℝ)) ^ Wn := by
        intro θ' hθ'
        have hθ'_le1 : (θ' : ℝ) ≤ 1 := by exact_mod_cast hFle1 θ' hθ'
        have hθ'_pos : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
        calc _ ≤ ∏ _j ∈ Finset.range Wn, (2 * (k : ℝ)) := by
              refine prod_le_prod_real (fun j _ => by positivity) (fun j hj => ?_)
              rw [Finset.mem_range] at hj
              have hjk : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ k)
              linarith
          _ = (2 * (k : ℝ)) ^ Wn := by rw [Finset.prod_const, Finset.card_range]
      calc _ ≤ ∏ _θ' ∈ F, (2 * (k : ℝ)) ^ Wn :=
            prod_le_prod_real (fun θ' hθ' => Finset.prod_nonneg (fun j _ => by
              have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
              positivity)) hinner
        _ = (2 * (k : ℝ)) ^ (Wn * F.card) := by rw [Finset.prod_const, ← pow_mul]
    rw [pow_add, pow_one]
    exact mul_le_mul h1 h2 (Finset.prod_nonneg (fun θ' hθ' => Finset.prod_nonneg (fun j _ => by
      have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
      positivity))) (by positivity)
  -- Denominator >= k^((s+1)*(n+1))
  have hden_ge : (k : ℝ) ^ ((s + 1) * (n + 1)) ≤
      ∏ j ∈ Finset.range (n + 1), (((k : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ)) ^ (s + 1) := by
    calc (k : ℝ) ^ ((s + 1) * (n + 1))
        = ∏ _j ∈ Finset.range (n + 1), (k : ℝ) ^ (s + 1) := by
            rw [Finset.prod_const, Finset.card_range, ← pow_mul]
      _ ≤ _ := prod_le_prod_real (fun _ _ => by positivity) (fun j _ =>
            pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) rn, Nat.cast_nonneg (α := ℝ) j]) _)
  -- Factorials: n! <= n^n, (n/q_r)! >= 1
  have hfac_le : (Nat.factorial n : ℝ) ^ (s + 1) /
      ((Nat.factorial (n / q_r) : ℝ) ^ ((2 * p_r + q_r) * F.card)) ≤
      ((n : ℝ) ^ (s + 1)) ^ n := by
    have h1 : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have h2 : (1 : ℝ) ≤ (Nat.factorial (n / q_r) : ℝ) ^ ((2 * p_r + q_r) * F.card) :=
      one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (n / q_r))
    calc _ ≤ (Nat.factorial n : ℝ) ^ (s + 1) := div_le_self (by positivity) h2
      _ ≤ ((n : ℝ) ^ n) ^ (s + 1) := pow_le_pow_left₀ (by positivity) h1 (s + 1)
      _ = ((n : ℝ) ^ (s + 1)) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
  -- Exponent slack: (s + 1) * (n + 1) - (1 + Wn * F.card) >= ((s + 1) * n) / 2 + 2 >= n + 2
  have hexp_ge : (s + 1) * n / 2 + 2 + (1 + Wn * F.card) ≤ (s + 1) * (n + 1) := by
    have h1 : (s + 1) * (n + 1) = (s + 1) * n + s + 1 := by ring
    have h2 : 2 * (Wn * F.card) ≤ (s + 1) * n := by nlinarith
    omega
  -- Combine Rhat_fun <= A1A2^n * (n^(s+1))^n * 2^(1 + Wn*F.card) / k^((s+1)*n/2 + 2)
  have hstep1 : Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) ≤
      (A1A2 ^ n * ((n : ℝ) ^ (s + 1)) ^ n * (2 : ℝ) ^ (1 + Wn * F.card)) /
        (k : ℝ) ^ ((s + 1) * n / 2 + 2) := by
    unfold Rhat_fun
    dsimp only
    have hnum_nn : 0 ≤ ((k : ℝ) + (θ : ℝ)) *
        ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ)) := by
      refine mul_nonneg (by positivity) (Finset.prod_nonneg (fun θ' hθ' => Finset.prod_nonneg (fun j _ => ?_)))
      have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
      positivity
    have hnum_all :
        A1A2 ^ n *
          ((Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial (n / q_r) : ℝ) ^ ((2 * p_r + q_r) * F.card)) *
          (((k : ℝ) + (θ : ℝ)) * ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) ≤
        (A1A2 ^ n * ((n : ℝ) ^ (s + 1)) ^ n) * (2 * (k : ℝ)) ^ (1 + Wn * F.card) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfac_le (by positivity)) hnum_le hnum_nn (by positivity)
    have hdiv := div_le_div₀ (by positivity) hnum_all (by positivity) hden_ge
    refine le_trans hdiv ?_
    rw [mul_pow]
    have hpow_k : (k : ℝ) ^ ((s + 1) * n / 2 + 2) * (k : ℝ) ^ (1 + Wn * F.card) ≤
        (k : ℝ) ^ ((s + 1) * (n + 1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k)) hexp_ge
    have hdiv2 : (A1A2 ^ n * ((n : ℝ) ^ (s + 1)) ^ n * (2 : ℝ) ^ (1 + Wn * F.card)) * (k : ℝ) ^ (1 + Wn * F.card) /
        (k : ℝ) ^ ((s + 1) * (n + 1)) ≤
        (A1A2 ^ n * ((n : ℝ) ^ (s + 1)) ^ n * (2 : ℝ) ^ (1 + Wn * F.card)) * (k : ℝ) ^ (1 + Wn * F.card) /
        ((k : ℝ) ^ ((s + 1) * n / 2 + 2) * (k : ℝ) ^ (1 + Wn * F.card)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_k
    have hrearr : A1A2 ^ n * ((n : ℝ) ^ (s + 1)) ^ n * ((2 : ℝ) ^ (1 + Wn * F.card) * (k : ℝ) ^ (1 + Wn * F.card)) =
        (A1A2 ^ n * ((n : ℝ) ^ (s + 1)) ^ n * (2 : ℝ) ^ (1 + Wn * F.card)) * (k : ℝ) ^ (1 + Wn * F.card) := by
      ring
    rw [hrearr]
    refine le_trans hdiv2 ?_
    rw [mul_div_mul_right _ _ (pow_pos hk_pos _).ne']
  refine le_trans hstep1 ?_
  rw [pow_add (k : ℝ) ((s + 1) * n / 2) 2, ← div_div, div_eq_mul_inv _ ((k : ℝ) ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h2pow : (2 : ℝ) ^ (1 + Wn * F.card) ≤ ((2 : ℝ) ^ (s + 1)) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hk_pow : ((n : ℝ) ^ (s + 1) * (n : ℝ)) ^ n ≤ (k : ℝ) ^ ((s + 1) * n / 2) := by
    have hk_ge : (n : ℝ) ^ 10 ≤ (k : ℝ) := by exact_mod_cast le_of_lt hk
    have hpow_le : (n : ℝ) ^ (10 * ((s + 1) * n / 2)) ≤ (k : ℝ) ^ ((s + 1) * n / 2) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hk_ge _
    refine le_trans ?_ hpow_le
    rw [← pow_succ, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by
      have h1 : (s + 1) * n ≤ 2 * ((s + 1) * n / 2) + 1 := by omega
      nlinarith)
  have hratio_le : A1A2 * (2 : ℝ) ^ (s + 1) / (n : ℝ) ≤ g0 / 4 := by
    have hn_ge : A1A2 * (2 : ℝ) ^ (s + 1) * 4 / g0 ≤ (n : ℝ) := by
      have h1 : ⌈A1A2 * (2 : ℝ) ^ (s + 1) * 4 / g0⌉₊ ≤ n :=
        le_trans (by omega) (le_trans (le_max_right _ _) hn_large)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have hmul := (div_le_iff₀ hg0).mp hn_ge
    linarith
  calc (A1A2 ^ n * ((n : ℝ) ^ (s + 1)) ^ n * (2 : ℝ) ^ (1 + Wn * F.card)) /
        (k : ℝ) ^ ((s + 1) * n / 2)
      ≤ (A1A2 ^ n * ((n : ℝ) ^ (s + 1)) ^ n * ((2 : ℝ) ^ (s + 1)) ^ n) /
          ((n : ℝ) ^ (s + 1) * (n : ℝ)) ^ n :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2pow (by positivity))
          (by positivity) hk_pow
    _ = (A1A2 * (2 : ℝ) ^ (s + 1) / (n : ℝ)) ^ n := by
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        rw [div_pow, mul_pow, mul_pow]
        have hns_ne : ((n : ℝ) ^ (s + 1)) ^ n ≠ 0 := by positivity
        field_simp [hn_ne, hns_ne]
    _ ≤ (g0 / 4) ^ n := pow_le_pow_left₀ (by positivity) hratio_le n

lemma Rhat_fun_ratio_eq {A1A2 : ℝ} {F : Finset ℚ} {q_r p_r s n k : ℕ} {θ : ℚ}
    (hA : 0 < A1A2) (hFpos : ∀ θ' ∈ F, (0 : ℚ) < θ') (hθ : θ ∈ F) :
    let nq : ℕ := n / q_r
    let rn : ℕ := p_r * nq
    let Wn : ℕ := (2 * p_r + q_r) * nq
    let δ : ℝ := 1 - (θ : ℝ)
    Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1) /
      Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) =
    (((k : ℝ) + 1) / ((k : ℝ) + (θ : ℝ))) *
    (∏ θ' ∈ F, ∏ j ∈ Finset.range Wn,
      (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ)) + δ) /
        (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ)))) /
    (∏ j ∈ Finset.range (n + 1),
      (((k + rn + j : ℕ) : ℝ) + (θ : ℝ) + δ) /
        (((k + rn + j : ℕ) : ℝ) + (θ : ℝ))) ^ (s + 1) := by
  dsimp only
  set nq : ℕ := n / q_r
  set rn : ℕ := p_r * nq
  set Wn : ℕ := (2 * p_r + q_r) * nq
  set δ : ℝ := 1 - (θ : ℝ)
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hFpos θ hθ
  unfold Rhat_fun
  dsimp only
  set C0 := A1A2 ^ n * ((Nat.factorial n : ℝ) ^ (s + 1) /
      ((Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card)))
  have hC0_ne : C0 ≠ 0 := by
    dsimp only [C0]
    have h1 : (Nat.factorial n : ℝ) ^ (s + 1) ≠ 0 := by exact_mod_cast (pow_pos (Nat.factorial_pos n) _).ne'
    have h2 : (Nat.factorial nq : ℝ) ^ ((2 * p_r + q_r) * F.card) ≠ 0 := by
      exact_mod_cast (pow_pos (Nat.factorial_pos nq) _).ne'
    exact mul_ne_zero (pow_pos hA n).ne' (div_ne_zero h1 h2)
  have hnum_div :
      (∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + 1) + (j : ℝ) + (θ' : ℝ))) /
      (∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) =
      ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn,
        (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ)) + δ) /
          (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ))) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun θ' _ => ?_)
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    dsimp only [δ]; push_cast; ring
  have hden_div :
      (∏ j ∈ Finset.range (n + 1), (((k : ℝ) + 1) + (rn : ℝ) + (j : ℝ)) ^ (s + 1)) /
      (∏ j ∈ Finset.range (n + 1), (((k : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ)) ^ (s + 1)) =
      (∏ j ∈ Finset.range (n + 1),
        (((k + rn + j : ℕ) : ℝ) + (θ : ℝ) + δ) /
          (((k + rn + j : ℕ) : ℝ) + (θ : ℝ))) ^ (s + 1) := by
    rw [Finset.prod_pow, Finset.prod_pow, ← div_pow, ← Finset.prod_div_distrib]
    congr 1; refine Finset.prod_congr rfl (fun j _ => ?_)
    dsimp only [δ]; push_cast; ring
  rw [← hnum_div, ← hden_div]
  have hN0_ne : (∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) ≠ 0 := by
    refine (Finset.prod_pos (fun θ' hθ' => Finset.prod_pos (fun j _ => ?_))).ne'
    have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
    positivity
  have hD1_ne : (∏ j ∈ Finset.range (n + 1), (((k : ℝ) + 1) + (rn : ℝ) + (j : ℝ)) ^ (s + 1)) ≠ 0 :=
    (Finset.prod_pos (fun j _ => by positivity)).ne'
  have hD0_ne : (∏ j ∈ Finset.range (n + 1), (((k : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ)) ^ (s + 1)) ≠ 0 :=
    (Finset.prod_pos (fun j _ => by positivity)).ne'
  set N1 := ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + 1) + (j : ℝ) + (θ' : ℝ))
  set N0 := ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((k : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))
  set D1 := ∏ j ∈ Finset.range (n + 1), (((k : ℝ) + 1) + (rn : ℝ) + (j : ℝ)) ^ (s + 1)
  set D0 := ∏ j ∈ Finset.range (n + 1), (((k : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ)) ^ (s + 1)
  have hkt_ne : (k : ℝ) + (θ : ℝ) ≠ 0 := by positivity
  field_simp [hC0_ne, hkt_ne, hN0_ne, hD1_ne, hD0_ne]

lemma Rhat_fun_ratio_bounds {A1A2 : ℝ} {F : Finset ℚ} {q_r p_r s n k : ℕ} {θ : ℚ}
    (hA : 0 < A1A2) (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (_hF1 : 1 ≤ F.card)
    (hFpos : ∀ θ' ∈ F, (0 : ℚ) < θ') (hFle1 : ∀ θ' ∈ F, θ' ≤ 1)
    (hθ : θ ∈ F) (hq_dvd : q_r ∣ n) (hn_q : 1 ≤ n / q_r)
    (hk1 : 1 ≤ k) :
    let r : ℝ := (p_r : ℝ) / (q_r : ℝ)
    let w : ℝ := 2 * r + 1
    let κ : ℝ := (k : ℝ) / (n : ℝ)
    let δ : ℝ := 1 - (θ : ℝ)
    Real.exp (-((3 * F.card + 2 * (s + 1) : ℕ) : ℝ) / (k : ℝ)) * (fFun w r F.card s κ) ^ δ ≤
      Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1) /
        Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) ∧
    Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1) /
        Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) ≤
      Real.exp (((F.card + 3 * (s + 1) + 1 : ℕ) : ℝ) / (k : ℝ)) * (fFun w r F.card s κ) ^ δ := by
  dsimp only
  set r : ℝ := (p_r : ℝ) / (q_r : ℝ)
  set w : ℝ := 2 * r + 1
  set nq : ℕ := n / q_r
  set rn : ℕ := p_r * nq
  set Wn : ℕ := (2 * p_r + q_r) * nq
  set κ : ℝ := (k : ℝ) / (n : ℝ)
  set δ : ℝ := 1 - (θ : ℝ)
  have hqn : q_r * nq = n := Nat.mul_div_cancel' hq_dvd
  have hn1 : 1 ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hq_pos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hFpos θ hθ
  have hθ_le1 : (θ : ℝ) ≤ 1 := by exact_mod_cast hFle1 θ hθ
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
  have hWn1 : 1 ≤ Wn := by dsimp only [Wn]; nlinarith
  have hrn_real : (rn : ℝ) = r * (n : ℝ) := by
    dsimp only [rn, r]; have hqn_r : (q_r : ℝ) * (nq : ℝ) = (n : ℝ) := by exact_mod_cast hqn
    push_cast; field_simp [hq_pos.ne']; linarith
  have hWn_real : (Wn : ℝ) = w * (n : ℝ) := by
    dsimp only [Wn, w, r]; have hqn_r : (q_r : ℝ) * (nq : ℝ) = (n : ℝ) := by exact_mod_cast hqn
    push_cast; field_simp [hq_pos.ne']; linarith
  rw [Rhat_fun_ratio_eq hA hFpos hθ]
  -- Bound each of the 3 pieces using prod_shift_ratio_bounds!
  -- Piece 1: 1 <= (k + 1) / (k + θ) <= exp(1 / k)
  have hP1_lo : 1 ≤ ((k : ℝ) + 1) / ((k : ℝ) + (θ : ℝ)) := by
    rw [one_le_div (by positivity)]; linarith
  have hP1_hi : ((k : ℝ) + 1) / ((k : ℝ) + (θ : ℝ)) ≤ Real.exp (1 / (k : ℝ)) := by
    calc ((k : ℝ) + 1) / ((k : ℝ) + (θ : ℝ))
        ≤ ((k : ℝ) + 1) / (k : ℝ) := div_le_div_of_nonneg_left (by positivity) hk_pos (by linarith)
      _ = 1 + 1 / (k : ℝ) := by field_simp [hk_pos.ne']
      _ ≤ Real.exp (1 / (k : ℝ)) := by linarith [Real.add_one_le_exp (1 / (k : ℝ))]
  -- Piece 2: numerator product over F
  have hkw_eq : ((k + Wn : ℕ) : ℝ) / (k : ℝ) = (κ + w) / κ := by
    dsimp only [κ]; rw [Nat.cast_add, hWn_real]; field_simp [hn_pos.ne', hk_pos.ne']
  have hP2_lo : Real.exp (-(3 * (F.card : ℝ)) / (k : ℝ)) * (((κ + w) / κ) ^ F.card) ^ δ ≤
      ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn,
        (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ)) + δ) / (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ))) := by
    have hpow_eq : Real.exp (-(3 * (F.card : ℝ)) / (k : ℝ)) * (((κ + w) / κ) ^ F.card) ^ δ =
        ∏ _θ' ∈ F, (Real.exp (-3 / (k : ℝ)) * (((k + Wn : ℕ) : ℝ) / (k : ℝ)) ^ δ) := by
      rw [Finset.prod_const, mul_pow, ← Real.exp_nat_mul, hkw_eq, ← pow_rpow_comm_real (by positivity)]
      congr 2; ring
    rw [hpow_eq]
    refine prod_le_prod_real (fun _ _ => by positivity) (fun θ' hθ' => ?_)
    have hθ'_pos : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
    have hθ'_le1 : (θ' : ℝ) ≤ 1 := by exact_mod_cast hFle1 θ' hθ'
    exact (prod_shift_ratio_bounds hk1 hWn1 (by linarith) (by linarith) hδ0 hδ1).1
  have hP2_hi : (∏ θ' ∈ F, ∏ j ∈ Finset.range Wn,
        (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ)) + δ) / (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ)))) ≤
      Real.exp ((F.card : ℝ) / (k : ℝ)) * (((κ + w) / κ) ^ F.card) ^ δ := by
    have hpow_eq : Real.exp ((F.card : ℝ) / (k : ℝ)) * (((κ + w) / κ) ^ F.card) ^ δ =
        ∏ _θ' ∈ F, (Real.exp (1 / (k : ℝ)) * (((k + Wn : ℕ) : ℝ) / (k : ℝ)) ^ δ) := by
      rw [Finset.prod_const, mul_pow, ← Real.exp_nat_mul, hkw_eq, ← pow_rpow_comm_real (by positivity)]
      congr 2; ring
    rw [hpow_eq]
    refine prod_le_prod_real (fun θ' hθ' => Finset.prod_nonneg (fun j _ => ?_)) (fun θ' hθ' => ?_)
    · have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
      positivity
    · have hθ'_pos : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
      have hθ'_le1 : (θ' : ℝ) ≤ 1 := by exact_mod_cast hFle1 θ' hθ'
      exact (prod_shift_ratio_bounds hk1 hWn1 (by linarith) (by linarith) hδ0 hδ1).2
  -- Piece 3: denominator product (k + rn + j + θ) over range (n + 1)
  have hden_step := prod_shift_ratio_bounds (k := k + rn) (M := n + 1) (by omega) (by omega)
    hθ_pos (by linarith) hδ0 hδ1
  have hkr1_ge : ((κ + r + 1) / (κ + r)) ^ δ ≤ (((k + rn + (n + 1) : ℕ) : ℝ) / ((k + rn : ℕ) : ℝ)) ^ δ := by
    refine Real.rpow_le_rpow (by positivity) ?_ hδ0
    have heq : (κ + r + 1) / (κ + r) = ((k + rn + n : ℕ) : ℝ) / ((k + rn : ℕ) : ℝ) := by
      dsimp only [κ]; rw [Nat.cast_add, Nat.cast_add, hrn_real]; field_simp [hn_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k + rn + n ≤ k + rn + (n + 1))) (by positivity)
  have hkr1_le : (((k + rn + (n + 1) : ℕ) : ℝ) / ((k + rn : ℕ) : ℝ)) ^ δ ≤
      Real.exp (1 / (k : ℝ)) * ((κ + r + 1) / (κ + r)) ^ δ := by
    have heq : ((k + rn + (n + 1) : ℕ) : ℝ) / ((k + rn : ℕ) : ℝ) =
        (((k + rn + n + 1 : ℕ) : ℝ) / ((k + rn + n : ℕ) : ℝ)) * ((κ + r + 1) / (κ + r)) := by
      have h1 : (κ + r + 1) / (κ + r) = ((k + rn + n : ℕ) : ℝ) / ((k + rn : ℕ) : ℝ) := by
        dsimp only [κ]; rw [Nat.cast_add, Nat.cast_add, hrn_real]; field_simp [hn_pos.ne']
      rw [h1]
      have hne1 : ((k + rn + n : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((k + rn : ℕ) : ℝ) ≠ 0 := by positivity
      have hnat : k + rn + (n + 1) = k + rn + n + 1 := by omega
      rw [hnat]; field_simp [hne1, hne2]
    rw [heq, Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hpos_kn : (0 : ℝ) < ((k + rn + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + rn + n)
    have hge1 : 1 ≤ ((k + rn + n + 1 : ℕ) : ℝ) / ((k + rn + n : ℕ) : ℝ) := by
      rw [one_le_div hpos_kn]
      exact_mod_cast (by omega : k + rn + n ≤ k + rn + n + 1)
    have h1 : (((k + rn + n + 1 : ℕ) : ℝ) / ((k + rn + n : ℕ) : ℝ)) ^ δ ≤
        (((k + rn + n + 1 : ℕ) : ℝ) / ((k + rn + n : ℕ) : ℝ)) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hge1 hδ1
    rw [Real.rpow_one] at h1
    refine le_trans h1 ?_
    have hle : ((k + rn + n + 1 : ℕ) : ℝ) / ((k + rn + n : ℕ) : ℝ) ≤ 1 + 1 / (k : ℝ) := by
      have hne : ((k + rn + n : ℕ) : ℝ) ≠ 0 := by positivity
      have hsub : ((k + rn + n + 1 : ℕ) : ℝ) / ((k + rn + n : ℕ) : ℝ) =
          1 + 1 / ((k + rn + n : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp [hne]
      rw [hsub]
      have hdiv : 1 / ((k + rn + n : ℕ) : ℝ) ≤ 1 / (k : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hk_pos
          (by exact_mod_cast (by omega : k ≤ k + rn + n))
      linarith
    exact le_trans hle (by linarith [Real.add_one_le_exp (1 / (k : ℝ))])
  have hP3_lo : Real.exp (-(3 * ((s + 1 : ℕ) : ℝ)) / (k : ℝ)) * (((κ + r + 1) / (κ + r)) ^ (s + 1)) ^ δ ≤
      (∏ j ∈ Finset.range (n + 1),
        (((k + rn + j : ℕ) : ℝ) + (θ : ℝ) + δ) / (((k + rn + j : ℕ) : ℝ) + (θ : ℝ))) ^ (s + 1) := by
    have hbase : Real.exp (-3 / (k : ℝ)) * ((κ + r + 1) / (κ + r)) ^ δ ≤
        ∏ j ∈ Finset.range (n + 1),
          (((k + rn + j : ℕ) : ℝ) + (θ : ℝ) + δ) / (((k + rn + j : ℕ) : ℝ) + (θ : ℝ)) := by
      refine le_trans ?_ hden_step.1
      refine mul_le_mul (Real.exp_le_exp.mpr ?_) hkr1_ge (by positivity) (by positivity)
      have h1 : 3 / ((k + rn : ℕ) : ℝ) ≤ 3 / (k : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hk_pos (by exact_mod_cast (by omega : k ≤ k + rn))
      rw [neg_div, neg_div]
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase (s + 1)
    have hrew_lhs : Real.exp (-(3 * ((s + 1 : ℕ) : ℝ)) / (k : ℝ)) * (((κ + r + 1) / (κ + r)) ^ (s + 1)) ^ δ =
        (Real.exp (-3 / (k : ℝ)) * ((κ + r + 1) / (κ + r)) ^ δ) ^ (s + 1) := by
      rw [mul_pow, ← Real.exp_nat_mul, pow_rpow_comm_real (by positivity)]
      congr 2; ring
    rw [hrew_lhs]
    exact hpow
  have hP3_hi : (∏ j ∈ Finset.range (n + 1),
        (((k + rn + j : ℕ) : ℝ) + (θ : ℝ) + δ) / (((k + rn + j : ℕ) : ℝ) + (θ : ℝ))) ^ (s + 1) ≤
      Real.exp ((2 * ((s + 1 : ℕ) : ℝ)) / (k : ℝ)) * (((κ + r + 1) / (κ + r)) ^ (s + 1)) ^ δ := by
    have hbase : (∏ j ∈ Finset.range (n + 1),
          (((k + rn + j : ℕ) : ℝ) + (θ : ℝ) + δ) / (((k + rn + j : ℕ) : ℝ) + (θ : ℝ))) ≤
        Real.exp (2 / (k : ℝ)) * ((κ + r + 1) / (κ + r)) ^ δ := by
      refine le_trans hden_step.2 ?_
      have h1 : Real.exp (1 / ((k + rn : ℕ) : ℝ)) ≤ Real.exp (1 / (k : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) hk_pos
          (by exact_mod_cast (by omega : k ≤ k + rn)))
      calc _ ≤ Real.exp (1 / (k : ℝ)) * (Real.exp (1 / (k : ℝ)) * ((κ + r + 1) / (κ + r)) ^ δ) :=
            mul_le_mul h1 hkr1_le (by positivity) (by positivity)
        _ = Real.exp (2 / (k : ℝ)) * ((κ + r + 1) / (κ + r)) ^ δ := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hprod_pos_p3 : 0 < ∏ j ∈ Finset.range (n + 1),
        (((k + rn + j : ℕ) : ℝ) + (θ : ℝ) + δ) / (((k + rn + j : ℕ) : ℝ) + (θ : ℝ)) :=
      Finset.prod_pos (fun j _ => div_pos (by positivity) (by positivity))
    have hpow := pow_le_pow_left₀ hprod_pos_p3.le hbase (s + 1)
    have hrew_rhs : (Real.exp (2 / (k : ℝ)) * ((κ + r + 1) / (κ + r)) ^ δ) ^ (s + 1) =
        Real.exp ((2 * ((s + 1 : ℕ) : ℝ)) / (k : ℝ)) * (((κ + r + 1) / (κ + r)) ^ (s + 1)) ^ δ := by
      rw [mul_pow, ← Real.exp_nat_mul, pow_rpow_comm_real (by positivity)]
      congr 2; ring
    rwa [hrew_rhs] at hpow
  -- Combine Pieces 1, 2, 3 and match fFun^δ!
  have hf_pow : (fFun w r F.card s κ) ^ δ =
      (((κ + w) / κ) ^ F.card) ^ δ / (((κ + r + 1) / (κ + r)) ^ (s + 1)) ^ δ := by
    unfold fFun
    have hinv : ((κ + r) / (κ + r + 1)) ^ (s + 1) = (((κ + r + 1) / (κ + r)) ^ (s + 1))⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv, ← div_eq_mul_inv, Real.div_rpow (by positivity) (by positivity)]
  rw [hf_pow]
  constructor
  · have hnum_lo : Real.exp (-(3 * (F.card : ℝ)) / (k : ℝ)) * (((κ + w) / κ) ^ F.card) ^ δ ≤
        (((k : ℝ) + 1) / ((k : ℝ) + (θ : ℝ))) *
          ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn,
            (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ)) + δ) / (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ))) := by
      simpa using mul_le_mul hP1_lo hP2_lo (by positivity) (by positivity)
    have hnum_nn : 0 ≤ (((k : ℝ) + 1) / ((k : ℝ) + (θ : ℝ))) *
        ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn,
          (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ)) + δ) / (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ))) := by
      refine mul_nonneg (by positivity) (Finset.prod_nonneg (fun θ' hθ' => Finset.prod_nonneg (fun j _ => ?_)))
      have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
      positivity
    have hdiv := div_le_div₀ hnum_nn hnum_lo
      (pow_pos (Finset.prod_pos (fun j _ => by positivity)) _) hP3_hi
    refine le_trans ?_ hdiv
    have hexp_eq : Real.exp (-(3 * (F.card : ℝ)) / (k : ℝ)) / Real.exp ((2 * ((s + 1 : ℕ) : ℝ)) / (k : ℝ)) =
        Real.exp (-((3 * F.card + 2 * (s + 1) : ℕ) : ℝ) / (k : ℝ)) := by
      rw [← Real.exp_sub]; congr 1; push_cast; ring
    rw [← hexp_eq]; ring_nf; exact le_rfl
  · have hnum_hi :
        (((k : ℝ) + 1) / ((k : ℝ) + (θ : ℝ))) *
          ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn,
            (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ)) + δ) / (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ))) ≤
        Real.exp (((F.card : ℝ) + 1) / (k : ℝ)) * (((κ + w) / κ) ^ F.card) ^ δ := by
      have hprod_nn : 0 ≤ ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn,
          (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ)) + δ) / (((k + j : ℕ) : ℝ) + ((θ : ℝ) + (θ' : ℝ))) := by
        refine Finset.prod_nonneg (fun θ' hθ' => Finset.prod_nonneg (fun j _ => ?_))
        have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
        positivity
      have h1 := mul_le_mul hP1_hi hP2_hi hprod_nn (by positivity)
      refine le_trans h1 (le_of_eq ?_)
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hdiv := div_le_div₀ (by positivity) hnum_hi (by positivity) hP3_lo
    refine le_trans hdiv (le_of_eq ?_)
    have hexp_eq : Real.exp (((F.card : ℝ) + 1) / (k : ℝ)) /
        Real.exp (-(3 * ((s + 1 : ℕ) : ℝ)) / (k : ℝ)) =
        Real.exp (((F.card + 3 * (s + 1) + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [← Real.exp_sub]; congr 1; push_cast; ring
    rw [← hexp_eq]; ring

lemma summable_Rhat_fun {A1A2 : ℝ} {F : Finset ℚ} {q_r p_r s n : ℕ} {θ : ℚ}
    (hA : 0 < A1A2) (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hF1 : 1 ≤ F.card)
    (hFpos : ∀ θ' ∈ F, (0 : ℚ) < θ') (hFle1 : ∀ θ' ∈ F, θ' ≤ 1)
    (hθ : θ ∈ F) (hq_dvd : q_r ∣ n) (hn_q : 1 ≤ n / q_r)
    (hs_big : 10 * (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (F.card : ℝ) ≤ (s : ℝ)) :
    Summable (fun k : ℕ => Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ))) := by
  -- Use direct O(1/k^2) bound for k > Wn + 2
  set Wn := (2 * p_r + q_r) * (n / q_r)
  set rn := p_r * (n / q_r)
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hFpos θ hθ
  have hθ_le1 : (θ : ℝ) ≤ 1 := by exact_mod_cast hFle1 θ hθ
  have hqn : q_r * (n / q_r) = n := Nat.mul_div_cancel' hq_dvd
  have hWnF_le : 2 * (Wn * F.card) ≤ s * n := by
    have hq_pos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq
    have hqn_r : (q_r : ℝ) * ((n / q_r : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hqn
    have h1 : 10 * (Wn : ℝ) * (F.card : ℝ) ≤ (s : ℝ) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hs_big (by positivity : (0 : ℝ) ≤ (n : ℝ))
      have hrew : 10 * (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (F.card : ℝ) * (n : ℝ) =
          10 * (Wn : ℝ) * (F.card : ℝ) := by
        dsimp only [Wn]; push_cast; field_simp [hq_pos.ne']; linarith
      linarith
    have hnat : 10 * (Wn * F.card) ≤ s * n := by
      have h1' : ((10 * (Wn * F.card) : ℕ) : ℝ) ≤ ((s * n : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h1'
    omega
  have hs3 : 3 ≤ s := by
    have h1 : 1 ≤ ((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ) := by
      rw [one_le_div (by exact_mod_cast hq : (0 : ℝ) < (q_r : ℝ))]
      exact_mod_cast (by omega : q_r ≤ 2 * p_r + q_r)
    have hF : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF1
    have hs10 : (10 : ℝ) ≤ (s : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (3 : ℝ) ≤ (s : ℝ))
  set C0 : ℝ := A1A2 ^ n *
      ((Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial (n / q_r) : ℝ) ^ ((2 * p_r + q_r) * F.card)) *
      (2 : ℝ) ^ (1 + Wn * F.card)
  have hbase : Summable (fun k : ℕ => C0 * ((k : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
      have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      exact h.congr (fun k => by simp)
    exact h2.mul_left C0
  refine (summable_nat_add_iff (Wn + 3)).mp ?_
  refine Summable.of_nonneg_of_le (fun k => (Rhat_fun_pos hA hFpos (by positivity)).le)
    (fun k => ?_) ((summable_nat_add_iff (Wn + 3)).mpr hbase)
  set m := k + (Wn + 3)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hnum_le : ((m : ℝ) + (θ : ℝ)) *
      ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((m : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ)) ≤
      (2 * (m : ℝ)) ^ (1 + Wn * F.card) := by
    have h1 : (m : ℝ) + (θ : ℝ) ≤ 2 * (m : ℝ) := by linarith
    have h2 : (∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((m : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) ≤
        (2 * (m : ℝ)) ^ (Wn * F.card) := by
      calc _ ≤ ∏ _θ' ∈ F, (2 * (m : ℝ)) ^ Wn := by
            refine prod_le_prod_real (fun θ' hθ' => Finset.prod_nonneg (fun j _ => ?_)) (fun θ' hθ' => ?_)
            · have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
              positivity
            · have hθ'_le1 : (θ' : ℝ) ≤ 1 := by exact_mod_cast hFle1 θ' hθ'
              have hθ'_pos : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
              calc _ ≤ ∏ _j ∈ Finset.range Wn, (2 * (m : ℝ)) := by
                    refine prod_le_prod_real (fun j _ => by positivity) (fun j hj => ?_)
                    rw [Finset.mem_range] at hj
                    have : (j : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ m)
                    linarith
                _ = (2 * (m : ℝ)) ^ Wn := by rw [Finset.prod_const, Finset.card_range]
        _ = (2 * (m : ℝ)) ^ (Wn * F.card) := by rw [Finset.prod_const, ← pow_mul]
    rw [pow_add, pow_one]
    have hprod_nn : 0 ≤ ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((m : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ)) := by
      refine Finset.prod_nonneg (fun θ' hθ' => Finset.prod_nonneg (fun j _ => ?_))
      have : (0 : ℝ) < (θ' : ℝ) := by exact_mod_cast hFpos θ' hθ'
      positivity
    exact mul_le_mul h1 h2 hprod_nn (by positivity)
  have hden_ge : (m : ℝ) ^ ((s + 1) * (n + 1)) ≤
      ∏ j ∈ Finset.range (n + 1), (((m : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ)) ^ (s + 1) := by
    calc (m : ℝ) ^ ((s + 1) * (n + 1))
        = ∏ _j ∈ Finset.range (n + 1), (m : ℝ) ^ (s + 1) := by
            rw [Finset.prod_const, Finset.card_range, ← pow_mul]
      _ ≤ _ := prod_le_prod_real (fun _ _ => by positivity) (fun j _ =>
            pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) rn, Nat.cast_nonneg (α := ℝ) j]) _)
  unfold Rhat_fun; dsimp only
  have hdiv :
      A1A2 ^ n *
        ((Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial (n / q_r) : ℝ) ^ ((2 * p_r + q_r) * F.card)) *
        (((m : ℝ) + (θ : ℝ)) * ∏ θ' ∈ F, ∏ j ∈ Finset.range Wn, (((m : ℝ) + (θ : ℝ)) + (j : ℝ) + (θ' : ℝ))) /
      (∏ j ∈ Finset.range (n + 1), (((m : ℝ) + (θ : ℝ)) + (rn : ℝ) + (j : ℝ)) ^ (s + 1)) ≤
      (A1A2 ^ n *
        ((Nat.factorial n : ℝ) ^ (s + 1) / (Nat.factorial (n / q_r) : ℝ) ^ ((2 * p_r + q_r) * F.card)) *
        (2 * (m : ℝ)) ^ (1 + Wn * F.card)) /
      (m : ℝ) ^ ((s + 1) * (n + 1)) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le (by positivity))
      (by positivity) hden_ge
  refine le_trans hdiv ?_
  rw [mul_pow, ← mul_assoc]
  have hexp : 2 + (1 + Wn * F.card) ≤ (s + 1) * (n + 1) := by nlinarith
  have hpow_m : (m : ℝ) ^ 2 * (m : ℝ) ^ (1 + Wn * F.card) ≤ (m : ℝ) ^ ((s + 1) * (n + 1)) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hm1 hexp
  have hdiv2 : C0 * (m : ℝ) ^ (1 + Wn * F.card) / (m : ℝ) ^ ((s + 1) * (n + 1)) ≤
      C0 * (m : ℝ) ^ (1 + Wn * F.card) / ((m : ℝ) ^ 2 * (m : ℝ) ^ (1 + Wn * F.card)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_m
  refine le_trans hdiv2 ?_
  rw [mul_div_mul_right _ _ (pow_pos hm_pos _).ne', div_eq_mul_inv]

/- Main Analysis Lemma (Lemma 4.1 / LemmaAna) -/

lemma inv_sq_tail_le_two (N : ℕ) (hN : 1 ≤ N) :
    ∑' k : ℕ, (((k + N : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hsum_sq : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
    have h2 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    exact h2.congr (fun k => by simp)
  have hsumm : Summable (fun k : ℕ => (((k + N : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff N).mpr hsum_sq
  have hsumm_s1 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr hsum_sq
  have hsumm1 : Summable (fun k : ℕ => (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsumm_s1
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    push_cast; nlinarith
  have htele : ∑' k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ = 1 := by
    have hpart : ∀ M : ℕ, ∑ k ∈ Finset.range M, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ =
        1 - ((M : ℝ) + 1)⁻¹ := by
      intro M
      have hdiff : ∀ k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ =
          ((k : ℝ) + 1)⁻¹ - (((k + 1 : ℕ) : ℝ) + 1)⁻¹ := by
        intro k; push_cast; field_simp; ring
      simp_rw [hdiff]
      have h1 := Finset.sum_range_sub' (fun k : ℕ => ((k : ℝ) + 1)⁻¹) M
      simpa using h1
    have htend : Filter.Tendsto (fun M : ℕ => 1 - ((M : ℝ) + 1)⁻¹) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at htend
    exact tendsto_nhds_unique hsumm1.hasSum.tendsto_sum_nat
      (htend.congr (fun M => (hpart M).symm))
  have hle1 : ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
    rw [hsumm_s1.tsum_eq_zero_add]
    have h0 : ((((0 + 1 : ℕ) : ℝ) ^ 2)⁻¹) = 1 := by simp
    rw [h0]
    have htail : ∑' k : ℕ, (((k + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        ∑' k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
      refine Summable.tsum_le_tsum (fun k => ?_)
        ((summable_nat_add_iff 1).mpr hsumm_s1) hsumm1
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      push_cast; nlinarith
    linarith
  refine le_trans ?_ hle1
  refine Summable.tsum_le_tsum (fun k => ?_) hsumm hsumm_s1
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  have : ((k + 1 : ℕ) : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + N)
  nlinarith

lemma ana_log_poly_zero (p_r q_r C_d : ℕ) :
    Filter.Tendsto (fun n : ℕ =>
      Real.log ((Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)) ^ C_d) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  -- Use elementary log(x) <= 2 * sqrt(x) -> log(poly(n)) / n <= O(n^(1/2) / n) -> 0? Wait: n^10 -> sqrt(n^10) = n^5!
  -- Instead use log(x) = 20 * log(x^(1/20)) <= 20 * x^(1/20): for x = O(n^10), x^(1/20) = O(n^(1/2))!
  have hlog_le : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 20 * x ^ ((1 : ℝ) / 20) := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have h1 : Real.log (x ^ ((1 : ℝ) / 20)) ≤ x ^ ((1 : ℝ) / 20) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
    rw [Real.log_rpow hx_pos] at h1
    linarith
  refine squeeze_zero' (g := fun n : ℕ =>
      (C_d : ℝ) * 20 * (Real.exp 1 * (2 * p_r + q_r + 3 : ℝ)) ^ ((1 : ℝ) / 20) * ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹)
    ?_ ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hge1 : 1 ≤ (Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)) ^ C_d := by
      refine one_le_pow₀ ?_
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (1 : ℝ) ≤ ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ n ^ 10 + (2 * p_r + q_r) * n + 2)
      nlinarith
    exact div_nonneg (Real.log_nonneg hge1) (Nat.cast_nonneg n)
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    set base := Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)
    have hbase_ge1 : 1 ≤ base := by
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (1 : ℝ) ≤ ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ n ^ 10 + (2 * p_r + q_r) * n + 2)
      dsimp only [base]; nlinarith
    have hbase_le : base ≤ (Real.exp 1 * (2 * p_r + q_r + 3 : ℝ)) * (n : ℝ) ^ 10 := by
      have h1 : ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ) ≤ (2 * p_r + q_r + 3 : ℝ) * (n : ℝ) ^ 10 := by
        have hn10 : (n : ℝ) ≤ (n : ℝ) ^ 10 := le_self_pow₀ hn1 (by decide)
        have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ 10 := one_le_pow₀ hn1
        push_cast; nlinarith
      dsimp only [base]
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
      linarith
    rw [Real.log_pow]
    have hlog1 := hlog_le base hbase_ge1
    have hrpow_le : base ^ ((1 : ℝ) / 20) ≤
        (Real.exp 1 * (2 * p_r + q_r + 3 : ℝ)) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      calc base ^ ((1 : ℝ) / 20)
          ≤ ((Real.exp 1 * (2 * p_r + q_r + 3 : ℝ)) * (n : ℝ) ^ 10) ^ ((1 : ℝ) / 20) :=
            Real.rpow_le_rpow (by positivity) hbase_le (by norm_num)
        _ = (Real.exp 1 * (2 * p_r + q_r + 3 : ℝ)) ^ ((1 : ℝ) / 20) *
              ((n : ℝ) ^ (10 : ℝ)) ^ ((1 : ℝ) / 20) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (n : ℝ) 10]; norm_num
        _ = (Real.exp 1 * (2 * p_r + q_r + 3 : ℝ)) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hn_pos.le]; norm_num
    have hdiv_n : (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
      have h1 : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hp : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hn_pos.ne', hp]
      linarith
    calc (C_d : ℝ) * Real.log base / (n : ℝ)
        ≤ (C_d : ℝ) * (20 * ((Real.exp 1 * (2 * p_r + q_r + 3 : ℝ)) ^ ((1 : ℝ) / 20) *
            (n : ℝ) ^ ((1 : ℝ) / 2))) / (n : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans hlog1
            (mul_le_mul_of_nonneg_left hrpow_le (by norm_num))) (Nat.cast_nonneg _)) hn_pos.le
      _ = (C_d : ℝ) * 20 * (Real.exp 1 * (2 * p_r + q_r + 3 : ℝ)) ^ ((1 : ℝ) / 20) *
            ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) := by ring
      _ = _ := by rw [hdiv_n]
  · have hhalf : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop)
    simpa using hhalf.const_mul ((C_d : ℝ) * 20 * (Real.exp 1 * (2 * p_r + q_r + 3 : ℝ)) ^ ((1 : ℝ) / 20))

lemma ana_poly_exp_zero (p_r q_r C_d : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (fun n : ℕ =>
      (Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)) ^ C_d * ρ ^ n)
      Filter.atTop (nhds 0) := by
  have hlog_ρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have h1 := (ana_log_poly_zero p_r q_r C_d).add_const (Real.log ρ)
  rw [zero_add] at h1
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)) ^ C_d * ρ ^ n ≤
        (Real.exp (Real.log ρ / 2)) ^ n := by
    filter_upwards [h1.eventually (gt_mem_nhds (show Real.log ρ < Real.log ρ / 2 by linarith)),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hpos : 0 < (Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)) ^ C_d * ρ ^ n := by
      positivity
    rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_mul (by positivity) (pow_pos hρ0 n).ne', Real.log_pow ρ n]
    have hmul := (div_lt_iff₀ hn_pos).mp (show Real.log ((Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)) ^ C_d) / (n : ℝ) < Real.log ρ / 2 - Real.log ρ by linarith)
    have hrew : (Real.log ρ / 2 - Real.log ρ) * (n : ℝ) = (n : ℝ) * (Real.log ρ / 2) - (n : ℝ) * Real.log ρ := by ring
    linarith
  refine squeeze_zero' (Filter.Eventually.of_forall (fun n => by positivity)) hev ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))

lemma ana_outside_bound {A1A2 x0 ε0 : ℝ} {F : Finset ℚ} {q_r p_r s : ℕ}
    (hA : 0 < A1A2) (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hF1 : 1 ≤ F.card)
    (hFpos : ∀ θ' ∈ F, (0 : ℚ) < θ') (hFle1 : ∀ θ' ∈ F, θ' ≤ 1)
    (hs_big : 10 * (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (F.card : ℝ) ≤ (s : ℝ))
    (hx0_pos : 0 < x0)
    (hhx0 : hFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0 =
      gFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0)
    (hmono_h : StrictMonoOn (hFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s) (Set.Ioc 0 x0))
    (hanti_h : StrictAntiOn (hFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s) (Set.Ici x0))
    (hε0 : 0 < ε0) (hε0_half : ε0 ≤ x0 / 2) :
    let r : ℝ := (p_r : ℝ) / (q_r : ℝ)
    let w : ℝ := 2 * r + 1
    let g0 := gFun A1A2 (q_r : ℝ) w r F.card s x0
    let E_big : ℕ := (2 * p_r + q_r + 3) * (F.card + s + 2)
    let M_out := max (g0 / 2) (max (hFun A1A2 (q_r : ℝ) w r F.card s (x0 - ε0))
      (hFun A1A2 (q_r : ℝ) w r F.card s (x0 + ε0)))
    M_out < g0 ∧
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → q_r ∣ n → ∀ θ ∈ F,
      let a_lo := ⌈(x0 - ε0) * (n : ℝ)⌉₊
      let a_hi := ⌊(x0 + ε0) * (n : ℝ)⌋₊
      (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ))) ≤
        (∑ k ∈ Finset.Icc a_lo a_hi, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ))) +
        ((Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)) ^ (E_big + 2)) * M_out ^ n := by
  dsimp only
  set r : ℝ := (p_r : ℝ) / (q_r : ℝ)
  set w : ℝ := 2 * r + 1
  have hq_pos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq
  have hr_pos : 0 < r := by positivity
  have hw_pos : 0 < w := by positivity
  set g0 := gFun A1A2 (q_r : ℝ) w r F.card s x0
  have hg0_pos : 0 < g0 := gFun_pos hA hq_pos hw_pos hr_pos hx0_pos F.card s
  set E_big : ℕ := (2 * p_r + q_r + 3) * (F.card + s + 2)
  set c1 : ℝ := min (x0 / 10) (min (1 / 2) (1 / (4 * ((r + 2) / r) ^ (s + 1))))
  have hc1_pos : 0 < c1 := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hc1_le_x0 : c1 ≤ x0 / 10 := min_le_left _ _
  have hc1_le_mono : c1 ≤ min (1 / 2) (1 / (4 * ((r + 2) / r) ^ (s + 1))) := min_le_right _ _
  set M_out := max (g0 / 2) (max (hFun A1A2 (q_r : ℝ) w r F.card s (x0 - ε0))
    (hFun A1A2 (q_r : ℝ) w r F.card s (x0 + ε0)))
  have hM_lt : M_out < g0 := by
    refine max_lt (by linarith) (max_lt ?_ ?_)
    · rw [← hhx0]
      exact hmono_h ⟨by linarith, by linarith⟩ ⟨hx0_pos, le_rfl⟩ (by linarith)
    · rw [← hhx0]
      exact hanti_h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  refine ⟨hM_lt, ?_⟩
  set N_tail := max (2 * p_r + q_r + 3) (⌈A1A2 * 2 ^ (s + 1) * 4 / g0⌉₊ + 2)
  set N_c1 := max 4 (⌈4 / c1⌉₊ + ⌈x0 + ε0 + 2⌉₊ + q_r)
  refine ⟨max N_tail N_c1, fun n hn hq_dvd θ hθ => ?_⟩
  have hn_tail : N_tail ≤ n := le_trans (le_max_left _ _) hn
  have hn_c1 : N_c1 ≤ n := le_trans (le_max_right _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn_c1
  have hn_q : 1 ≤ n / q_r := by
    have hqn := Nat.mul_div_cancel' hq_dvd
    have hqle : q_r ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) hn_c1)
    rcases Nat.eq_zero_or_pos (n / q_r) with h0 | hpos
    · rw [h0, mul_zero] at hqn; omega
    · exact hpos
  have hsumm := summable_Rhat_fun (A1A2 := A1A2) hA hq hp hF1 hFpos hFle1 hθ hq_dvd hn_q hs_big
  set a_lo := ⌈(x0 - ε0) * (n : ℝ)⌉₊
  set a_hi := ⌊(x0 + ε0) * (n : ℝ)⌋₊
  set k_c1 := ⌊c1 * (n : ℝ)⌋₊
  have hkc1_ge2 : 2 ≤ k_c1 := by
    have h1 : 4 / c1 ≤ (n : ℝ) := by
      have hle : ⌈4 / c1⌉₊ ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) hn_c1)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
    have h2 : 4 ≤ c1 * (n : ℝ) := by have := (div_le_iff₀ hc1_pos).mp h1; linarith
    exact Nat.le_floor (by norm_num; linarith)
  have hn_big_c1 : 1 / c1 ≤ (n : ℝ) := by
    have h1 : 4 / c1 ≤ (n : ℝ) := by
      have hle : ⌈4 / c1⌉₊ ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) hn_c1)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
    have hle14 : 1 / c1 ≤ 4 / c1 := div_le_div_of_nonneg_right (by norm_num) hc1_pos.le
    linarith
  have hkc1_le_alo : k_c1 ≤ a_lo := by
    have h1 : (k_c1 : ℝ) ≤ c1 * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : c1 * (n : ℝ) ≤ (x0 - ε0) * (n : ℝ) := by
      have : c1 ≤ x0 - ε0 := by linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h3 : (x0 - ε0) * (n : ℝ) ≤ (a_lo : ℝ) := Nat.le_ceil _
    exact_mod_cast (le_trans (le_trans h1 h2) h3)
  have hahi_le_n10 : a_hi ≤ n ^ 10 := by
    have h1 : (a_hi : ℝ) ≤ (x0 + ε0) * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : x0 + ε0 ≤ (n : ℝ) := by
      have hle : ⌈x0 + ε0 + 2⌉₊ ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) hn_c1)
      have hce : x0 + ε0 + 2 ≤ (⌈x0 + ε0 + 2⌉₊ : ℝ) := Nat.le_ceil _
      have hler : (⌈x0 + ε0 + 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      linarith
    have h3 : (x0 + ε0) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h4 : (a_hi : ℝ) ≤ (n : ℝ) ^ 2 := le_trans h1 h3
    have h5 : a_hi ≤ n ^ 2 := by exact_mod_cast h4
    exact le_trans h5 (Nat.pow_le_pow_right (by omega) (by decide))
  -- Split tsum at n^10 + 1
  rw [← hsumm.sum_add_tsum_nat_add (n ^ 10 + 1)]
  -- Tail bound: sum_{k >= n^10 + 1} <= 2 * (g0 / 4)^n <= (g0 / 2)^n <= M_out^n
  have htail_le : (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n (((k + (n ^ 10 + 1) : ℕ) : ℝ) + (θ : ℝ))) ≤
      2 * M_out ^ n := by
    have hterm_le : ∀ k : ℕ,
        Rhat_fun A1A2 F q_r p_r s n (((k + (n ^ 10 + 1) : ℕ) : ℝ) + (θ : ℝ)) ≤
          (g0 / 4) ^ n * (((k + (n ^ 10 + 1) : ℕ) : ℝ) ^ 2)⁻¹ :=
      fun k => Rhat_fun_tail_bound hA hq hp hF1 hFpos hFle1 hq_dvd hn_q hs_big hg0_pos hn_tail hθ (by omega)
    have hsum_sq : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
      have h2 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      exact h2.congr (fun k => by simp)
    have hsumm_r : Summable (fun k : ℕ => (g0 / 4) ^ n * (((k + (n ^ 10 + 1) : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((summable_nat_add_iff (n ^ 10 + 1)).mpr hsum_sq).mul_left _
    have h1 := Summable.tsum_le_tsum hterm_le ((summable_nat_add_iff (n ^ 10 + 1)).mpr hsumm) hsumm_r
    rw [tsum_mul_left] at h1
    have h2 := inv_sq_tail_le_two (n ^ 10 + 1) (by omega)
    have hg_le : (g0 / 4) ^ n ≤ M_out ^ n :=
      pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (le_max_left _ _)) n
    calc _ ≤ (g0 / 4) ^ n * 2 := le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ M_out ^ n * 2 := mul_le_mul_of_nonneg_right hg_le (by norm_num)
      _ = 2 * M_out ^ n := by ring
  -- Split finite sum Finset.range (n^10 + 1) into Icc a_lo a_hi and its complement
  set M_poly : ℝ := Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)
  have hM_poly_ge2 : 2 ≤ M_poly := by
    have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (2 : ℝ) ≤ ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n ^ 10 + (2 * p_r + q_r) * n + 2)
    dsimp only [M_poly]; nlinarith
  have hK_le : ∀ k : ℕ, k ≤ n ^ 10 →
      (Real.exp 1 * ((k + (2 * p_r + q_r) * (n / q_r) + 1 : ℕ) : ℝ)) ^ E_big ≤ M_poly ^ E_big := by
    intro k hk
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le) E_big
    have hdiv : n / q_r ≤ n := Nat.div_le_self n q_r
    exact_mod_cast (by nlinarith : k + (2 * p_r + q_r) * (n / q_r) + 1 ≤ n ^ 10 + (2 * p_r + q_r) * n + 2)
  have houtside_term : ∀ k ∈ (Finset.range (n ^ 10 + 1)) \ Finset.Icc a_lo a_hi,
      Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) ≤ M_poly ^ E_big * M_out ^ n := by
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hk
    have hk_le : k ≤ n ^ 10 := by omega
    have hnot_in : k < a_lo ∨ a_hi < k := by omega
    by_cases hsmall : k < k_c1
    · -- Small k < k_c1: by monotonicity, Rhat(k + θ) <= Rhat(k_c1 + θ) <= M_poly^E_big * h(k_c1/n)^n
      have hmono_k : ∀ j : ℕ, j ≤ k_c1 →
          Rhat_fun A1A2 F q_r p_r s n ((j : ℝ) + (θ : ℝ)) ≤
            Rhat_fun A1A2 F q_r p_r s n ((k_c1 : ℝ) + (θ : ℝ)) := by
        intro j hj
        have hdiff : ∀ d : ℕ, j + d ≤ k_c1 →
            Rhat_fun A1A2 F q_r p_r s n ((j : ℝ) + (θ : ℝ)) ≤
              Rhat_fun A1A2 F q_r p_r s n (((j + d : ℕ) : ℝ) + (θ : ℝ)) := by
          intro d
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hd
            have hle_c1 : ((j + d : ℕ) : ℝ) ≤ c1 * (n : ℝ) := by
              have h1 : j + d ≤ k_c1 := by omega
              exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
            have hstep := Rhat_fun_small_mono hA hq hp hF1 hFpos hFle1 hq_dvd hn_q
              hc1_pos hc1_le_mono hn_big_c1 (by omega) hθ hle_c1
            have hcast : j + (d + 1) = (j + d) + 1 := by omega
            rw [hcast]
            exact le_trans (ih (by omega)) hstep
        have heq : j + (k_c1 - j) = k_c1 := by omega
        simpa [heq] using hdiff (k_c1 - j) (by omega)
      refine le_trans (hmono_k k (by omega)) ?_
      have hst := (Rhat_fun_stirling_bounds (s := s) hA hq hp hF1 hFpos hFle1 hθ hq_dvd hn_q hkc1_ge2).2
      refine le_trans hst ?_
      have hkc1_le_n10 : k_c1 ≤ n ^ 10 := by
        have hnn : 0 ≤ (x0 - ε0) * (n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg n)
        have h1 : (a_lo : ℝ) ≤ (x0 - ε0) * (n : ℝ) + 1 := le_of_lt (Nat.ceil_lt_add_one hnn)
        have hle : ⌈x0 + ε0 + 2⌉₊ ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) hn_c1)
        have hx : x0 + ε0 + 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
        have hsub : x0 - ε0 ≤ (n : ℝ) - 1 := by linarith
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hmul : (x0 - ε0) * (n : ℝ) ≤ ((n : ℝ) - 1) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg n)
        have hsq : ((n : ℝ) - 1) * (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
        have h5 : a_lo ≤ n ^ 2 := by exact_mod_cast (show (a_lo : ℝ) ≤ (n : ℝ) ^ 2 by linarith only [h1, hmul, hsq])
        exact le_trans (le_trans hkc1_le_alo h5) (Nat.pow_le_pow_right (by omega) (by decide))
      have hh_le : hFun A1A2 (q_r : ℝ) w r F.card s ((k_c1 : ℝ) / (n : ℝ)) ≤ M_out := by
        have h1 : (k_c1 : ℝ) / (n : ℝ) ≤ x0 - ε0 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
          have hfl := Nat.floor_le (show 0 ≤ c1 * (n : ℝ) by positivity)
          have hcle : c1 ≤ x0 - ε0 := by linarith only [hc1_le_x0, hε0_half, hx0_pos]
          exact le_trans hfl (mul_le_mul_of_nonneg_right hcle (Nat.cast_nonneg n))
        have h2 : 0 < (k_c1 : ℝ) / (n : ℝ) := by positivity
        have h3 : hFun A1A2 (q_r : ℝ) w r F.card s ((k_c1 : ℝ) / (n : ℝ)) ≤
            hFun A1A2 (q_r : ℝ) w r F.card s (x0 - ε0) := by
          rcases eq_or_lt_of_le h1 with heq | hlt
          · rw [heq]
          · exact le_of_lt (hmono_h ⟨h2, by linarith only [h1, hε0]⟩ ⟨by linarith only [hε0_half, hx0_pos], by linarith only [hε0]⟩ hlt)
        exact le_trans h3 (le_trans (le_max_left _ _) (le_max_right _ _))
      have hh_nn : 0 ≤ hFun A1A2 (q_r : ℝ) w r F.card s ((k_c1 : ℝ) / (n : ℝ)) :=
        (hFun_pos hA hq_pos hw_pos hr_pos (by positivity) F.card s).le
      exact mul_le_mul (hK_le k_c1 hkc1_le_n10)
        (pow_le_pow_left₀ hh_nn hh_le n)
        (pow_nonneg hh_nn n) (by positivity)
    · -- k_c1 <= k <= n^10 and k outside [a_lo, a_hi]
      have hk2 : 2 ≤ k := by omega
      have hst := (Rhat_fun_stirling_bounds (s := s) hA hq hp hF1 hFpos hFle1 hθ hq_dvd hn_q hk2).2
      refine le_trans hst ?_
      have hh_le : hFun A1A2 (q_r : ℝ) w r F.card s ((k : ℝ) / (n : ℝ)) ≤ M_out := by
        rcases hnot_in with hlt | hgt
        · have h1 : (k : ℝ) / (n : ℝ) < x0 - ε0 := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
            exact Nat.lt_ceil.mp hlt
          have hk_pos : 0 < (k : ℝ) / (n : ℝ) :=
            div_pos (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : 0 < n))
          have h2 := le_of_lt (hmono_h ⟨hk_pos, by linarith only [h1, hε0]⟩
            ⟨by linarith only [hε0_half, hx0_pos], by linarith only [hε0]⟩ h1)
          exact le_trans h2 (le_trans (le_max_left _ _) (le_max_right _ _))
        · have h1 : x0 + ε0 < (k : ℝ) / (n : ℝ) := by
            rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
            exact (Nat.floor_lt (by positivity)).mp hgt
          have h2 := le_of_lt (hanti_h (Set.mem_Ici.mpr (by linarith only [hε0]))
            (Set.mem_Ici.mpr (by linarith only [hε0, h1])) h1)
          exact le_trans h2 (le_trans (le_max_right _ _) (le_max_right _ _))
      have hh_nn : 0 ≤ hFun A1A2 (q_r : ℝ) w r F.card s ((k : ℝ) / (n : ℝ)) :=
        (hFun_pos hA hq_pos hw_pos hr_pos (by positivity) F.card s).le
      exact mul_le_mul (hK_le k hk_le)
        (pow_le_pow_left₀ hh_nn hh_le n)
        (pow_nonneg hh_nn n) (by positivity)
  have hsub_win : Finset.Icc a_lo a_hi ⊆ Finset.range (n ^ 10 + 1) := by
    intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  rw [← Finset.sum_sdiff hsub_win]
  have hsum_out : (∑ k ∈ Finset.range (n ^ 10 + 1) \ Finset.Icc a_lo a_hi,
      Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ))) ≤
      ((n ^ 10 + 1 : ℕ) : ℝ) * (M_poly ^ E_big * M_out ^ n) := by
    calc _ ≤ ∑ _k ∈ Finset.range (n ^ 10 + 1) \ Finset.Icc a_lo a_hi, (M_poly ^ E_big * M_out ^ n) :=
          Finset.sum_le_sum houtside_term
      _ = ((Finset.range (n ^ 10 + 1) \ Finset.Icc a_lo a_hi).card : ℝ) * (M_poly ^ E_big * M_out ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n ^ 10 + 1 : ℕ) : ℝ) * (M_poly ^ E_big * M_out ^ n) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (Finset.range (n ^ 10 + 1) \ Finset.Icc a_lo a_hi).card ≤ (Finset.range (n ^ 10 + 1)).card :=
            Finset.card_le_card Finset.sdiff_subset
          rw [Finset.card_range] at this; exact_mod_cast this
  have hM_comb : ((n ^ 10 + 1 : ℕ) : ℝ) * M_poly ^ E_big + 2 ≤ M_poly ^ (E_big + 2) := by
    have hn10_le : ((n ^ 10 + 1 : ℕ) : ℝ) ≤ M_poly := by
      have he1 : 1 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have hle : ((n ^ 10 + 1 : ℕ) : ℝ) ≤ ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n ^ 10 + 1 ≤ n ^ 10 + (2 * p_r + q_r) * n + 2)
      dsimp only [M_poly]
      exact le_trans hle (le_mul_of_one_le_left (Nat.cast_nonneg _) he1)
    exact poly_pow_comb_two hn10_le hM_poly_ge2
  have hM_out_nn : 0 ≤ M_out ^ n := by positivity
  calc (∑ k ∈ Finset.range (n ^ 10 + 1) \ Finset.Icc a_lo a_hi,
          Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ))) +
        (∑ k ∈ Finset.Icc a_lo a_hi, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ))) +
        (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n (((k + (n ^ 10 + 1) : ℕ) : ℝ) + (θ : ℝ)))
      ≤ ((n ^ 10 + 1 : ℕ) : ℝ) * (M_poly ^ E_big * M_out ^ n) +
        (∑ k ∈ Finset.Icc a_lo a_hi, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ))) +
        2 * M_out ^ n := by linarith
    _ = (∑ k ∈ Finset.Icc a_lo a_hi, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ))) +
        (((n ^ 10 + 1 : ℕ) : ℝ) * M_poly ^ E_big + 2) * M_out ^ n := by ring
    _ ≤ (∑ k ∈ Finset.Icc a_lo a_hi, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ))) +
        M_poly ^ (E_big + 2) * M_out ^ n := by
        linarith [mul_le_mul_of_nonneg_right hM_comb hM_out_nn]

lemma ana_log_limit {A1A2 x0 : ℝ} {F : Finset ℚ} {q_r p_r s P : ℕ}
    (hA : 0 < A1A2) (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hF1 : 1 ≤ F.card)
    (h1_mem : (1 : ℚ) ∈ F) (hFpos : ∀ θ' ∈ F, (0 : ℚ) < θ') (hFle1 : ∀ θ' ∈ F, θ' ≤ 1)
    (hP_pos : 1 ≤ P) (hq_dvd_P : q_r ∣ P)
    (hs_big : 10 * (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (F.card : ℝ) ≤ (s : ℝ))
    (hx0_pos : 0 < x0)
    (hhx0 : hFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0 =
      gFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0)
    (hh_max : ∀ x : ℝ, 0 < x → hFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x ≤
      gFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0)
    (hmono_h : StrictMonoOn (hFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s) (Set.Ioc 0 x0))
    (hanti_h : StrictAntiOn (hFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s) (Set.Ici x0))
    (hsum_pos : ∀ m : ℕ, ∀ θ ∈ F, 0 < ∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + (θ : ℝ))) :
    Filter.Tendsto
      (fun m : ℕ =>
        Real.log (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + 1)) /
          (((m + 1) * P : ℕ) : ℝ))
      Filter.atTop
      (nhds (Real.log (gFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0))) := by
  set r : ℝ := (p_r : ℝ) / (q_r : ℝ)
  set w : ℝ := 2 * r + 1
  have hq_pos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq
  have hr_pos : 0 < r := by positivity
  have hw_pos : 0 < w := by positivity
  set g0 := gFun A1A2 (q_r : ℝ) w r F.card s x0
  have hg0_pos : 0 < g0 := gFun_pos hA hq_pos hw_pos hr_pos hx0_pos F.card s
  set E_big : ℕ := (2 * p_r + q_r + 3) * (F.card + s + 2)
  rw [Metric.tendsto_atTop]
  intro η hη
  -- By continuity of log(hFun) at x0, pick ε0 > 0 so |x - x0| <= ε0 -> log(hFun x) >= log g0 - η/2
  have hcont_lh : ContinuousAt (fun x : ℝ => Real.log (hFun A1A2 (q_r : ℝ) w r F.card s x)) x0 :=
    (hasDerivAt_log_hFun hA hq_pos hw_pos hr_pos hx0_pos F.card s).continuousAt
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp hcont_lh (η / 3) (by positivity)
  set ε0 : ℝ := min (x0 / 2) (δ0 / 2)
  have hε0_pos : 0 < ε0 := lt_min (by positivity) (by positivity)
  obtain ⟨hM_lt, N0, hN0⟩ := ana_outside_bound hA hq hp hF1 hFpos hFle1 hs_big hx0_pos hhx0 hmono_h hanti_h hε0_pos (min_le_left _ _)
  have hlog_sub_lo : ∀ᶠ m : ℕ in Filter.atTop,
      Real.log g0 - η <
        Real.log (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + 1)) /
          (((m + 1) * P : ℕ) : ℝ) := by
    have hcomp := (ana_log_poly_zero p_r q_r E_big).comp
      (Filter.tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right (m + 1) hP_pos)
        (Filter.tendsto_add_atTop_nat 1))
    filter_upwards [hcomp.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 3)),
      Filter.eventually_ge_atTop (max 4 (⌈2 / ε0⌉₊ + ⌈2 / x0⌉₊ + ⌈x0 + 2⌉₊ + q_r))] with m hm hm_big
    set n := (m + 1) * P
    have hn_ge_m : m ≤ n := by dsimp only [n]; nlinarith
    have hq_dvd_n : q_r ∣ n := dvd_mul_of_dvd_right hq_dvd_P (m + 1)
    have hn_q : 1 ≤ n / q_r := by
      obtain ⟨c, hc⟩ := hq_dvd_P
      have hc1 : 1 ≤ c := by rcases Nat.eq_zero_or_pos c with rfl | h; simp at hc; omega; exact h
      have heq : n = q_r * ((m + 1) * c) := by dsimp only [n]; rw [hc]; ring
      rw [heq, Nat.mul_div_right _ (by omega)]; nlinarith
    have hsumm := summable_Rhat_fun (A1A2 := A1A2) hA hq hp hF1 hFpos hFle1 h1_mem hq_dvd_n hn_q hs_big
    set k0 := ⌊x0 * (n : ℝ)⌋₊
    have hk0_ge2 : 2 ≤ k0 := by
      have h1 : 2 / x0 ≤ (n : ℝ) := by
        have hle : ⌈2 / x0⌉₊ ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) (le_trans hm_big hn_ge_m))
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
      have h2 : 2 ≤ x0 * (n : ℝ) := by have := (div_le_iff₀ hx0_pos).mp h1; linarith
      exact Nat.le_floor (by norm_num; linarith)
    have hdist_k0 : dist ((k0 : ℝ) / (n : ℝ)) x0 < δ0 := by
      rw [Real.dist_eq]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlo : x0 * (n : ℝ) - 1 < (k0 : ℝ) := by linarith [Nat.lt_floor_add_one (x0 * (n : ℝ))]
      have hhi : (k0 : ℝ) ≤ x0 * (n : ℝ) := Nat.floor_le (by positivity)
      have habs : |(k0 : ℝ) / (n : ℝ) - x0| ≤ 1 / (n : ℝ) := by
        rw [abs_le]; constructor
        · rw [le_sub_iff_add_le, le_div_iff₀ hn_pos]; nlinarith [div_mul_cancel₀ (1 : ℝ) hn_pos.ne']
        · rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]; nlinarith [div_mul_cancel₀ (1 : ℝ) hn_pos.ne']
      have h1n : 1 / (n : ℝ) < δ0 := by
        have h1 : 2 / ε0 ≤ (n : ℝ) := by
          have hle : ⌈2 / ε0⌉₊ ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) (le_trans hm_big hn_ge_m))
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
        have hε_le : ε0 ≤ δ0 / 2 := min_le_right _ _
        have h2 : 1 < ε0 * (n : ℝ) := by have := (div_le_iff₀ hε0_pos).mp h1; linarith
        rw [div_lt_iff₀ hn_pos]; nlinarith
      exact lt_of_le_of_lt habs h1n
    have hlh_close : Real.log g0 - η / 3 <
        Real.log (hFun A1A2 (q_r : ℝ) w r F.card s ((k0 : ℝ) / (n : ℝ))) := by
      have h := hδ0 hdist_k0
      rw [hhx0, Real.dist_eq, abs_lt] at h
      linarith
    have hterm_le_sum : Rhat_fun A1A2 F q_r p_r s n ((k0 : ℝ) + 1) ≤
        ∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1) := by
      have h1 := hsumm.le_tsum k0 (fun k _ => (Rhat_fun_pos hA hFpos (by positivity)).le)
      simpa using h1
    have hst_lo := (Rhat_fun_stirling_bounds (s := s) hA hq hp hF1 hFpos hFle1 h1_mem hq_dvd_n hn_q hk0_ge2).1
    simp only [Rat.cast_one] at hst_lo
    have hk0_le_n10 : k0 ≤ n ^ 10 := by
      have h1 : (k0 : ℝ) ≤ x0 * (n : ℝ) := Nat.floor_le (by positivity)
      have hx0_le_n : x0 ≤ (n : ℝ) := by
        have hle : ⌈x0 + 2⌉₊ ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) (le_trans hm_big hn_ge_m))
        have hce : x0 + 2 ≤ (⌈x0 + 2⌉₊ : ℝ) := Nat.le_ceil _
        have hler : (⌈x0 + 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
        linarith
      have h2 : (k0 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h3 : k0 ≤ n ^ 2 := by exact_mod_cast h2
      exact le_trans h3 (Nat.pow_le_pow_right (by omega) (by decide))
    have hK_le : (Real.exp 1 * ((k0 + (2 * p_r + q_r) * (n / q_r) + 1 : ℕ) : ℝ)) ^ E_big ≤
        (Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)) ^ E_big := by
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le) E_big
      have hdiv : n / q_r ≤ n := Nat.div_le_self n q_r
      exact_mod_cast (by nlinarith : k0 + (2 * p_r + q_r) * (n / q_r) + 1 ≤ n ^ 10 + (2 * p_r + q_r) * n + 2)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hk0_pos : (0 : ℝ) < (k0 : ℝ) := by exact_mod_cast (by omega : 0 < k0)
    have hh_k0_pos : 0 < hFun A1A2 (q_r : ℝ) w r F.card s ((k0 : ℝ) / (n : ℝ)) :=
      hFun_pos hA hq_pos hw_pos hr_pos (div_pos hk0_pos hn_pos) F.card s
    have hsum_ge : ((Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)) ^ E_big)⁻¹ *
          (hFun A1A2 (q_r : ℝ) w r F.card s ((k0 : ℝ) / (n : ℝ))) ^ n ≤
        ∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1) := by
      refine le_trans ?_ (le_trans hst_lo hterm_le_sum)
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hh_k0_pos.le n)
      exact inv_anti₀ (by positivity) hK_le
    have hlog_ge := Real.log_le_log (by positivity) hsum_ge
    rw [Real.log_mul (by positivity) (pow_pos hh_k0_pos n).ne', Real.log_inv,
      Real.log_pow (hFun A1A2 (q_r : ℝ) w r F.card s ((k0 : ℝ) / (n : ℝ))) n] at hlog_ge
    have hdiv_ge := div_le_div_of_nonneg_right hlog_ge hn_pos.le
    have hrew : (-Real.log ((Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)) ^ E_big) +
        (n : ℝ) * Real.log (hFun A1A2 (q_r : ℝ) w r F.card s ((k0 : ℝ) / (n : ℝ)))) / (n : ℝ) =
        Real.log (hFun A1A2 (q_r : ℝ) w r F.card s ((k0 : ℝ) / (n : ℝ))) -
        Real.log ((Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)) ^ E_big) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hrew] at hdiv_ge
    dsimp only [Function.comp_def] at hm
    linarith
  have hlog_sub_hi : ∀ᶠ m : ℕ in Filter.atTop,
      Real.log (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + 1)) /
          (((m + 1) * P : ℕ) : ℝ) <
        Real.log g0 + η := by
    have hcomp := (ana_log_poly_zero p_r q_r (E_big + 3)).comp
      (Filter.tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right (m + 1) hP_pos)
        (Filter.tendsto_add_atTop_nat 1))
    filter_upwards [hcomp.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η)),
      Filter.eventually_ge_atTop (max N0 (max 4 (⌈4 / x0⌉₊ + ⌈x0 + ε0 + 2⌉₊ + q_r)))] with m hm hm_big
    set n := (m + 1) * P
    have hn_ge_m : m ≤ n := by dsimp only [n]; nlinarith
    have hq_dvd_n : q_r ∣ n := dvd_mul_of_dvd_right hq_dvd_P (m + 1)
    have hn_q : 1 ≤ n / q_r := by
      obtain ⟨c, hc⟩ := hq_dvd_P
      have hc1 : 1 ≤ c := by rcases Nat.eq_zero_or_pos c with rfl | h; simp at hc; omega; exact h
      have heq : n = q_r * ((m + 1) * c) := by dsimp only [n]; rw [hc]; ring
      rw [heq, Nat.mul_div_right _ (by omega)]; nlinarith
    have hn_N0 : N0 ≤ n := le_trans (le_max_left _ _) (le_trans hm_big hn_ge_m)
    have hn_rest := le_trans (le_max_right _ _) (le_trans hm_big hn_ge_m)
    have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn_rest
    have hN_out := hN0 n hn_N0 hq_dvd_n 1 h1_mem
    simp only [Rat.cast_one] at hN_out
    set a_lo := ⌈(x0 - ε0) * (n : ℝ)⌉₊
    set a_hi := ⌊(x0 + ε0) * (n : ℝ)⌋₊
    set M_poly : ℝ := Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)
    have hM_poly_ge2 : 2 ≤ M_poly := by
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (2 : ℝ) ≤ ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ n ^ 10 + (2 * p_r + q_r) * n + 2)
      dsimp only [M_poly]; nlinarith
    have halo_ge2 : 2 ≤ a_lo := by
      have h1 : 4 / x0 ≤ (n : ℝ) := by
        have hle : ⌈4 / x0⌉₊ ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) hn_rest)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
      have h2 : 4 ≤ x0 * (n : ℝ) := by have := (div_le_iff₀ hx0_pos).mp h1; linarith
      have h3 : 2 ≤ (x0 - ε0) * (n : ℝ) := by
        have hε_le : ε0 ≤ x0 / 2 := min_le_left _ _
        nlinarith
      exact_mod_cast le_trans h3 (Nat.le_ceil _)
    have hahi_le_n10 : a_hi ≤ n ^ 10 := by
      have h1 : (a_hi : ℝ) ≤ (x0 + ε0) * (n : ℝ) := Nat.floor_le (by positivity)
      have h2 : x0 + ε0 ≤ (n : ℝ) := by
        have hle : ⌈x0 + ε0 + 2⌉₊ ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) hn_rest)
        have hce : x0 + ε0 + 2 ≤ (⌈x0 + ε0 + 2⌉₊ : ℝ) := Nat.le_ceil _
        have hler : (⌈x0 + ε0 + 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
        linarith
      have h3 : (a_hi : ℝ) ≤ (n : ℝ) ^ 2 := le_trans h1 (by nlinarith)
      have h4 : a_hi ≤ n ^ 2 := by exact_mod_cast h3
      exact le_trans h4 (Nat.pow_le_pow_right (by omega) (by decide))
    have hwin_le : (∑ k ∈ Finset.Icc a_lo a_hi, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1)) ≤
        ((n ^ 10 + 1 : ℕ) : ℝ) * (M_poly ^ E_big * g0 ^ n) := by
      have hterm : ∀ k ∈ Finset.Icc a_lo a_hi,
          Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1) ≤ M_poly ^ E_big * g0 ^ n := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hst := (Rhat_fun_stirling_bounds (s := s) hA hq hp hF1 hFpos hFle1 h1_mem hq_dvd_n hn_q (by omega : 2 ≤ k)).2
        simp only [Rat.cast_one] at hst
        refine le_trans hst ?_
        have hK : (Real.exp 1 * ((k + (2 * p_r + q_r) * (n / q_r) + 1 : ℕ) : ℝ)) ^ E_big ≤ M_poly ^ E_big := by
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le) E_big
          have hdiv : n / q_r ≤ n := Nat.div_le_self n q_r
          have hmul : (2 * p_r + q_r) * (n / q_r) ≤ (2 * p_r + q_r) * n := Nat.mul_le_mul_left _ hdiv
          exact_mod_cast (by omega : k + (2 * p_r + q_r) * (n / q_r) + 1 ≤ n ^ 10 + (2 * p_r + q_r) * n + 2)
        have hk_pos' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hn_pos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hkn_pos : 0 < (k : ℝ) / (n : ℝ) := div_pos hk_pos' hn_pos'
        have hh_pos : 0 < hFun A1A2 (q_r : ℝ) w r F.card s ((k : ℝ) / (n : ℝ)) :=
          hFun_pos hA hq_pos hw_pos hr_pos hkn_pos F.card s
        have hh : hFun A1A2 (q_r : ℝ) w r F.card s ((k : ℝ) / (n : ℝ)) ≤ g0 :=
          hh_max _ hkn_pos
        exact mul_le_mul hK (pow_le_pow_left₀ hh_pos.le hh n) (pow_nonneg hh_pos.le n) (by positivity)
      calc _ ≤ ∑ _k ∈ Finset.Icc a_lo a_hi, (M_poly ^ E_big * g0 ^ n) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc a_lo a_hi).card : ℝ) * (M_poly ^ E_big * g0 ^ n) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n ^ 10 + 1 : ℕ) : ℝ) * (M_poly ^ E_big * g0 ^ n) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hsub : Finset.Icc a_lo a_hi ⊆ Finset.range (n ^ 10 + 1) := by
                intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
              have hc := Finset.card_le_card hsub
              rw [Finset.card_range] at hc; exact_mod_cast hc
    have htot_le : (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1)) ≤ M_poly ^ (E_big + 3) * g0 ^ n := by
      have hM_le_g : (max (g0 / 2) (max (hFun A1A2 (q_r : ℝ) w r F.card s (x0 - ε0))
          (hFun A1A2 (q_r : ℝ) w r F.card s (x0 + ε0)))) ^ n ≤ g0 ^ n :=
        pow_le_pow_left₀ (by positivity) (le_of_lt hM_lt) n
      have hn10_le : ((n ^ 10 + 1 : ℕ) : ℝ) ≤ M_poly := by
        have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hle : ((n ^ 10 + 1 : ℕ) : ℝ) ≤ ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ^ 10 + 1 ≤ n ^ 10 + (2 * p_r + q_r) * n + 2)
        dsimp only [M_poly]
        calc ((n ^ 10 + 1 : ℕ) : ℝ) = 1 * ((n ^ 10 + 1 : ℕ) : ℝ) := (one_mul _).symm
          _ ≤ Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ) :=
              mul_le_mul he1 hle (Nat.cast_nonneg _) (Real.exp_pos 1).le
      have hcomb : ((n ^ 10 + 1 : ℕ) : ℝ) * M_poly ^ E_big + M_poly ^ (E_big + 2) ≤ M_poly ^ (E_big + 3) :=
        poly_pow_comb_three hn10_le hM_poly_ge2
      calc _ ≤ ((n ^ 10 + 1 : ℕ) : ℝ) * (M_poly ^ E_big * g0 ^ n) + M_poly ^ (E_big + 2) * g0 ^ n := by
            have h1 := mul_le_mul_of_nonneg_left hM_le_g (by positivity : 0 ≤ M_poly ^ (E_big + 2))
            linarith
        _ = (((n ^ 10 + 1 : ℕ) : ℝ) * M_poly ^ E_big + M_poly ^ (E_big + 2)) * g0 ^ n := by ring
        _ ≤ M_poly ^ (E_big + 3) * g0 ^ n := mul_le_mul_of_nonneg_right hcomb (by positivity)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpos_sum : 0 < ∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1) := by
      simpa using hsum_pos m 1 h1_mem
    have hlog_le := Real.log_le_log hpos_sum htot_le
    rw [Real.log_mul (by positivity) (pow_pos hg0_pos n).ne', Real.log_pow g0 n] at hlog_le
    have hdiv_le := div_le_div_of_nonneg_right hlog_le hn_pos.le
    have hrew : (Real.log (M_poly ^ (E_big + 3)) + (n : ℝ) * Real.log g0) / (n : ℝ) =
        Real.log g0 + Real.log (M_poly ^ (E_big + 3)) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hrew] at hdiv_le
    dsimp only [Function.comp_def] at hm
    linarith
  obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.mp hlog_sub_lo
  obtain ⟨M2, hM2⟩ := Filter.eventually_atTop.mp hlog_sub_hi
  refine ⟨max M1 M2, fun m hm => ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hM1 m (le_trans (le_max_left _ _) hm)],
    by linarith [hM2 m (le_trans (le_max_right _ _) hm)]⟩

lemma ana_ratio_win_dom {A1A2 x0 ε0 mid_h M_out η1 δ_h : ℝ} {F : Finset ℚ}
    {q_r p_r s n : ℕ}
    (hA : 0 < A1A2) (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hF1 : 1 ≤ F.card)
    (hFpos : ∀ θ' ∈ F, (0 : ℚ) < θ') (hFle1 : ∀ θ' ∈ F, θ' ≤ 1)
    (hq_dvd_n : q_r ∣ n) (hn_q : 1 ≤ n / q_r) (hn4 : 4 ≤ n)
    (hs_big : 10 * (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (F.card : ℝ) ≤ (s : ℝ))
    (hx0_pos : 0 < x0) (hε0_pos : 0 < ε0) (hε0_half : ε0 ≤ x0 / 2)
    (hη1_pos : 0 < η1) (hδ_h_pos : 0 < δ_h)
    (hM_out_pos : 0 < M_out) (hmid_gt : M_out < mid_h)
    (hhx0 : hFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0 =
      gFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0)
    (hδ_h : ∀ ⦃y : ℝ⦄, dist y x0 < δ_h →
      dist (hFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s y)
        (hFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0) <
        gFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0 - mid_h)
    (hn_ε0 : ⌈4 / ε0⌉₊ ≤ n) (hn_δh : ⌈4 / δ_h⌉₊ ≤ n)
    (hn_x0 : ⌈4 / x0⌉₊ ≤ n) (hn_top : ⌈x0 + ε0 + 2⌉₊ ≤ n)
    (hdec : (Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)) ^
      (2 * ((2 * p_r + q_r + 3) * (F.card + s + 2)) + 2) * (M_out / mid_h) ^ n < η1)
    {φ : ℚ} (hφ : φ ∈ F)
    (hout : (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (φ : ℝ))) ≤
      (∑ k ∈ Finset.Icc ⌈(x0 - ε0) * (n : ℝ)⌉₊ ⌊(x0 + ε0) * (n : ℝ)⌋₊,
        Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (φ : ℝ))) +
      (Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)) ^
        ((2 * p_r + q_r + 3) * (F.card + s + 2) + 2) * M_out ^ n) :
    let W := ∑ k ∈ Finset.Icc ⌈(x0 - ε0) * (n : ℝ)⌉₊ ⌊(x0 + ε0) * (n : ℝ)⌋₊,
      Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (φ : ℝ))
    W ≤ (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (φ : ℝ))) ∧
    (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (φ : ℝ))) ≤ (1 + η1) * W := by
  dsimp only
  set r : ℝ := (p_r : ℝ) / (q_r : ℝ)
  set w : ℝ := 2 * r + 1
  set E_big : ℕ := (2 * p_r + q_r + 3) * (F.card + s + 2)
  set a_lo := ⌈(x0 - ε0) * (n : ℝ)⌉₊
  set a_hi := ⌊(x0 + ε0) * (n : ℝ)⌋₊
  set M_poly : ℝ := Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmid_pos : 0 < mid_h := lt_trans hM_out_pos hmid_gt
  have hφ_pos : (0 : ℝ) < (φ : ℝ) := by exact_mod_cast hFpos φ hφ
  have hsumm_φ := summable_Rhat_fun (A1A2 := A1A2) hA hq hp hF1 hFpos hFle1 hφ hq_dvd_n hn_q hs_big
  constructor
  · exact hsumm_φ.sum_le_tsum (Finset.Icc a_lo a_hi)
      (fun k _ => (Rhat_fun_pos hA hFpos (by positivity)).le)
  · set k0 := ⌊x0 * (n : ℝ)⌋₊
    have hk0_in : k0 ∈ Finset.Icc a_lo a_hi := by
      rw [Finset.mem_Icc]
      have h1 : 4 / ε0 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ε0)
      have h2 : 4 ≤ ε0 * (n : ℝ) := by have := (div_le_iff₀ hε0_pos).mp h1; linarith only [this]
      constructor
      · have hlt : (x0 - ε0) * (n : ℝ) + 1 ≤ (k0 : ℝ) := by
          have := Nat.lt_floor_add_one (x0 * (n : ℝ)); linarith only [this, h2]
        have hnn : 0 ≤ (x0 - ε0) * (n : ℝ) :=
          mul_nonneg (by linarith only [hε0_half, hx0_pos]) (Nat.cast_nonneg n)
        have hceil : (a_lo : ℝ) ≤ (x0 - ε0) * (n : ℝ) + 1 := le_of_lt (Nat.ceil_lt_add_one hnn)
        exact_mod_cast le_trans hceil hlt
      · exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith only [hε0_pos]) (Nat.cast_nonneg n))
    have hk0_ge2 : 2 ≤ k0 := by
      have h1 : 4 / x0 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn_x0)
      have h2 : 4 ≤ x0 * (n : ℝ) := by have := (div_le_iff₀ hx0_pos).mp h1; linarith only [this]
      exact Nat.le_floor (by norm_num; linarith only [h2])
    have hk0_le_n10 : k0 ≤ n ^ 10 := by
      have h1 : (k0 : ℝ) ≤ x0 * (n : ℝ) := Nat.floor_le (by positivity)
      have hce : x0 + ε0 + 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn_top)
      have h2 : x0 ≤ (n : ℝ) := by linarith only [hce, hε0_pos]
      have hmul : x0 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
      have h3 : k0 ≤ n ^ 2 := by exact_mod_cast (le_trans h1 hmul)
      exact le_trans h3 (Nat.pow_le_pow_right (by omega) (by decide))
    have hdist_h : dist ((k0 : ℝ) / (n : ℝ)) x0 < δ_h := by
      rw [Real.dist_eq]
      have habs : |(k0 : ℝ) / (n : ℝ) - x0| ≤ 1 / (n : ℝ) := floor_div_dist_le hx0_pos.le (by omega)
      have h1 : 4 / δ_h ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn_δh)
      have h2 : 1 / (n : ℝ) < δ_h := by
        have := (div_le_iff₀ hδ_h_pos).mp h1
        rw [div_lt_iff₀ hn_pos]; linarith only [this]
      exact lt_of_le_of_lt habs h2
    have hh_ge_mid : mid_h ≤ hFun A1A2 (q_r : ℝ) w r F.card s ((k0 : ℝ) / (n : ℝ)) := by
      have h := hδ_h hdist_h
      rw [hhx0, Real.dist_eq, abs_lt] at h
      linarith only [h.1]
    have hst_lo := (Rhat_fun_stirling_bounds (s := s) hA hq hp hF1 hFpos hFle1 hφ hq_dvd_n hn_q hk0_ge2).1
    have hK_le : (Real.exp 1 * ((k0 + (2 * p_r + q_r) * (n / q_r) + 1 : ℕ) : ℝ)) ^ E_big ≤ M_poly ^ E_big := by
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le) E_big
      have hdiv : n / q_r ≤ n := Nat.div_le_self n q_r
      have hmul : (2 * p_r + q_r) * (n / q_r) ≤ (2 * p_r + q_r) * n := Nat.mul_le_mul_left _ hdiv
      exact_mod_cast (by omega : k0 + (2 * p_r + q_r) * (n / q_r) + 1 ≤ n ^ 10 + (2 * p_r + q_r) * n + 2)
    have hW_ge : (M_poly ^ E_big)⁻¹ * mid_h ^ n ≤
        ∑ k ∈ Finset.Icc a_lo a_hi, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (φ : ℝ)) := by
      have hk0_le_W : Rhat_fun A1A2 F q_r p_r s n ((k0 : ℝ) + (φ : ℝ)) ≤
          ∑ k ∈ Finset.Icc a_lo a_hi, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (φ : ℝ)) := by
        have hnn : ∀ k ∈ Finset.Icc a_lo a_hi,
            0 ≤ Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (φ : ℝ)) :=
          fun k _ => (Rhat_fun_pos hA hFpos (by positivity)).le
        exact Finset.single_le_sum hnn hk0_in
      refine le_trans ?_ (le_trans hst_lo hk0_le_W)
      exact mul_le_mul (inv_anti₀ (by positivity) hK_le)
        (pow_le_pow_left₀ hmid_pos.le hh_ge_mid n) (by positivity) (by positivity)
    have hout_le_η1 : M_poly ^ (E_big + 2) * M_out ^ n ≤
        η1 * ∑ k ∈ Finset.Icc a_lo a_hi, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (φ : ℝ)) := by
      have h1 : M_poly ^ (E_big + 2) * M_out ^ n =
          (M_poly ^ (2 * E_big + 2) * (M_out / mid_h) ^ n) * ((M_poly ^ E_big)⁻¹ * mid_h ^ n) := by
        have hpow : M_poly ^ (2 * E_big + 2) = M_poly ^ (E_big + 2) * M_poly ^ E_big := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, div_pow]
        field_simp [(by positivity : M_poly ≠ 0), hmid_pos.ne']
      rw [h1]
      calc (M_poly ^ (2 * E_big + 2) * (M_out / mid_h) ^ n) * ((M_poly ^ E_big)⁻¹ * mid_h ^ n)
          ≤ η1 * ((M_poly ^ E_big)⁻¹ * mid_h ^ n) :=
            mul_le_mul_of_nonneg_right (le_of_lt hdec) (by positivity)
        _ ≤ η1 * ∑ k ∈ Finset.Icc a_lo a_hi, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (φ : ℝ)) :=
            mul_le_mul_of_nonneg_left hW_ge hη1_pos.le
    linarith only [hout, hout_le_η1]

lemma ana_ratio_limit {A1A2 x0 : ℝ} {F : Finset ℚ} {q_r p_r s P : ℕ}
    (hA : 0 < A1A2) (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hF1 : 1 ≤ F.card)
    (h1_mem : (1 : ℚ) ∈ F) (hFpos : ∀ θ' ∈ F, (0 : ℚ) < θ') (hFle1 : ∀ θ' ∈ F, θ' ≤ 1)
    (hP_pos : 1 ≤ P) (hq_dvd_P : q_r ∣ P)
    (hs_big : 10 * (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (F.card : ℝ) ≤ (s : ℝ))
    (hx0_pos : 0 < x0)
    (hfx0 : fFun (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0 = 1)
    (hhx0 : hFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0 =
      gFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0)
    (hmono_h : StrictMonoOn (hFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s) (Set.Ioc 0 x0))
    (hanti_h : StrictAntiOn (hFun A1A2 (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s) (Set.Ici x0))
    (hsum_pos : ∀ m : ℕ, ∀ θ ∈ F, 0 < ∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + (θ : ℝ))) :
    ∀ θ ∈ F, Filter.Tendsto
      (fun m : ℕ =>
        (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + 1)) /
          (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + (θ : ℝ))))
      Filter.atTop (nhds 1) := by
  set r : ℝ := (p_r : ℝ) / (q_r : ℝ)
  set w : ℝ := 2 * r + 1
  have hq_pos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq
  have hr_pos : 0 < r := by positivity
  have hw_pos : 0 < w := by positivity
  set g0 := gFun A1A2 (q_r : ℝ) w r F.card s x0
  have hg0_pos : 0 < g0 := gFun_pos hA hq_pos hw_pos hr_pos hx0_pos F.card s
  set E_big : ℕ := (2 * p_r + q_r + 3) * (F.card + s + 2)
  intro θ hθ
  rw [Metric.tendsto_atTop]
  intro η hη
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hFpos θ hθ
  have hθ_le1 : (θ : ℝ) ≤ 1 := by exact_mod_cast hFle1 θ hθ
  set δ : ℝ := 1 - (θ : ℝ)
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  -- Continuity of f(x)^δ at x0 (where f(x0)^δ = 1^δ = 1)
  have hcont_f : ContinuousAt (fun x : ℝ => (fFun w r F.card s x) ^ δ) x0 := by
    have hlf : ContinuousAt (log_fFun w r F.card s) x0 :=
      (hasDerivAt_log_fFun hw_pos hr_pos hx0_pos F.card s).continuousAt
    have heq : (fun x : ℝ => (fFun w r F.card s x) ^ δ) =ᶠ[nhds x0]
        (fun x : ℝ => Real.exp (δ * log_fFun w r F.card s x)) := by
      filter_upwards [eventually_gt_nhds hx0_pos] with x hx
      rw [Real.rpow_def_of_pos (fFun_pos hw_pos hr_pos hx F.card s),
        log_fFun_eq hw_pos hr_pos hx F.card s, mul_comm]
    refine ContinuousAt.congr ?_ heq.symm
    exact Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hlf)
  set η1 : ℝ := min (1 / 4) (η / 8)
  have hη1_pos : 0 < η1 := lt_min (by norm_num) (by positivity)
  obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ := Metric.continuousAt_iff.mp hcont_f η1 hη1_pos
  set ε0 : ℝ := min (x0 / 2) (δ_f / 2)
  have hε0_pos : 0 < ε0 := lt_min (by positivity) (by positivity)
  -- Also choose ε1 < ε0 so hFun(x0 ± ε1) > M_out(ε0) (so window sum dominates outside sum!)
  obtain ⟨hM_lt, N0, hN0⟩ := ana_outside_bound hA hq hp hF1 hFpos hFle1 hs_big hx0_pos hhx0 hmono_h hanti_h hε0_pos (min_le_left _ _)
  set M_out := max (g0 / 2) (max (hFun A1A2 (q_r : ℝ) w r F.card s (x0 - ε0))
    (hFun A1A2 (q_r : ℝ) w r F.card s (x0 + ε0)))
  have hM_out_pos : 0 < M_out := lt_of_lt_of_le (by positivity : 0 < g0 / 2) (le_max_left _ _)
  set mid_h : ℝ := (M_out + g0) / 2
  have hmid_gt : M_out < mid_h := by dsimp only [mid_h]; linarith
  have hmid_lt : mid_h < g0 := by dsimp only [mid_h]; linarith
  have hcont_h : ContinuousAt (hFun A1A2 (q_r : ℝ) w r F.card s) x0 := by
    have h1 := (hasDerivAt_log_hFun hA hq_pos hw_pos hr_pos hx0_pos F.card s).continuousAt
    have heq : hFun A1A2 (q_r : ℝ) w r F.card s =ᶠ[nhds x0]
        (fun x => Real.exp (Real.log (hFun A1A2 (q_r : ℝ) w r F.card s x))) := by
      filter_upwards [eventually_gt_nhds hx0_pos] with x hx
      exact (Real.exp_log (hFun_pos hA hq_pos hw_pos hr_pos hx F.card s)).symm
    exact (Real.continuous_exp.continuousAt.comp h1).congr heq.symm
  obtain ⟨δ_h, hδ_h_pos, hδ_h⟩ := Metric.continuousAt_iff.mp hcont_h (g0 - mid_h) (by linarith)
  -- Use hpoly_exp_zero for ρ = M_out / mid_h < 1!
  have hρ_lt1 : M_out / mid_h < 1 := (div_lt_one (by linarith)).mpr hmid_gt
  have hP_rpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  have hdecay := (ana_poly_exp_zero p_r q_r (2 * E_big + 2) (ρ := M_out / mid_h) (by positivity) hρ_lt1).comp
    (Filter.tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right (m + 1) hP_pos)
      (Filter.tendsto_add_atTop_nat 1))
  -- Pick large M_big so:
  -- 1. outside_sum <= η1 * window_sum (for both 1 and θ)
  -- 2. exp(-C/k) >= 1 - η1 and exp(C/k) <= 1 + η1 for all k in window
  set C_rat : ℕ := 3 * F.card + 3 * (s + 1) + 1
  have hexp_lo_ev : ∀ᶠ m : ℕ in Filter.atTop,
      1 - η1 ≤ Real.exp (-((C_rat : ℝ) / ((x0 / 2) * (((m + 1) * P : ℕ) : ℝ)))) := by
    have h0 : Filter.Tendsto (fun m : ℕ => -((C_rat : ℝ) / ((x0 / 2) * (((m + 1) * P : ℕ) : ℝ))))
        Filter.atTop (nhds 0) := by
      have hinf : Filter.Tendsto (fun m : ℕ => (x0 / 2) * (((m + 1) * P : ℕ) : ℝ))
          Filter.atTop Filter.atTop := by
        refine Filter.Tendsto.const_mul_atTop (by positivity) ?_
        have h1 : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
        have h2 : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * (P : ℝ)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_mul_const hP_rpos h1
        exact h2.congr (fun m => by push_cast; rfl)
      simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp hinf).const_mul (C_rat : ℝ)).neg
    have h1 := Real.continuous_exp.continuousAt.tendsto.comp h0
    rw [Real.exp_zero] at h1
    exact (h1.eventually (lt_mem_nhds (by linarith))).mono (fun _ h => le_of_lt h)
  have hexp_hi_ev : ∀ᶠ m : ℕ in Filter.atTop,
      Real.exp ((C_rat : ℝ) / ((x0 / 2) * (((m + 1) * P : ℕ) : ℝ))) ≤ 1 + η1 := by
    have h0 : Filter.Tendsto (fun m : ℕ => (C_rat : ℝ) / ((x0 / 2) * (((m + 1) * P : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have hinf : Filter.Tendsto (fun m : ℕ => (x0 / 2) * (((m + 1) * P : ℕ) : ℝ))
          Filter.atTop Filter.atTop := by
        refine Filter.Tendsto.const_mul_atTop (by positivity) ?_
        have h1 : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
        have h2 : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * (P : ℝ)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_mul_const hP_rpos h1
        exact h2.congr (fun m => by push_cast; rfl)
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hinf).const_mul (C_rat : ℝ)
    have h1 := Real.continuous_exp.continuousAt.tendsto.comp h0
    rw [Real.exp_zero] at h1
    exact (h1.eventually (gt_mem_nhds (by linarith))).mono (fun _ h => le_of_lt h)
  have hev_all := (hdecay.eventually (gt_mem_nhds hη1_pos)).and
    (hexp_lo_ev.and (hexp_hi_ev.and
      (Filter.eventually_ge_atTop (max N0 (max 4 (⌈4 / ε0⌉₊ + ⌈4 / δ_h⌉₊ + ⌈4 / x0⌉₊ + ⌈x0 + ε0 + 2⌉₊ + q_r))))))
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨M0, fun m hm => ?_⟩
  obtain ⟨hdec, hexp_lo, hexp_hi, hm_big⟩ := hM0 m hm
  set n := (m + 1) * P
  have hn_ge_m : m ≤ n := by dsimp only [n]; nlinarith
  have hq_dvd_n : q_r ∣ n := dvd_mul_of_dvd_right hq_dvd_P (m + 1)
  have hn_q : 1 ≤ n / q_r := by
    obtain ⟨c, hc⟩ := hq_dvd_P
    have hc1 : 1 ≤ c := by rcases Nat.eq_zero_or_pos c with rfl | h; simp at hc; omega; exact h
    have heq : n = q_r * ((m + 1) * c) := by dsimp only [n]; rw [hc]; ring
    rw [heq, Nat.mul_div_right _ (by omega)]; nlinarith
  have hn_N0 : N0 ≤ n := le_trans (le_max_left _ _) (le_trans hm_big hn_ge_m)
  have hn_rest := le_trans (le_max_right _ _) (le_trans hm_big hn_ge_m)
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn_rest
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set a_lo := ⌈(x0 - ε0) * (n : ℝ)⌉₊
  set a_hi := ⌊(x0 + ε0) * (n : ℝ)⌋₊
  set M_poly : ℝ := Real.exp 1 * ((n ^ 10 + (2 * p_r + q_r) * n + 2 : ℕ) : ℝ)
  -- Show window sum for any φ ∈ F is >= M_poly^(-E_big) * mid_h^n (using k0 = ⌊x0 * n⌋₊ in window!)
  have hwin_dom : ∀ φ ∈ F,
      let W := ∑ k ∈ Finset.Icc a_lo a_hi, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (φ : ℝ))
      W ≤ (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (φ : ℝ))) ∧
      (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (φ : ℝ))) ≤ (1 + η1) * W := by
    intro φ hφ
    have hrest := le_trans (le_max_right _ _) hn_rest
    dsimp only [Function.comp_def] at hdec
    exact ana_ratio_win_dom hA hq hp hF1 hFpos hFle1 hq_dvd_n hn_q hn4 hs_big
      hx0_pos hε0_pos (min_le_left _ _) hη1_pos hδ_h_pos hM_out_pos hmid_gt hhx0 hδ_h
      (le_trans (by omega) hrest) (le_trans (by omega) hrest)
      (le_trans (by omega) hrest) (le_trans (by omega) hrest)
      hdec hφ (hN0 n hn_N0 hq_dvd_n φ hφ)
  -- Compare term-by-term inside Finset.Icc a_lo a_hi!
  have hwin_ratio : ∀ k ∈ Finset.Icc a_lo a_hi,
      (1 - η1) ^ 2 * Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) ≤
        Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1) ∧
      Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1) ≤
        (1 + η1) ^ 2 * Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_ge_x02 : (x0 / 2) * (n : ℝ) ≤ (k : ℝ) := by
      have h1 : (x0 - ε0) * (n : ℝ) ≤ (a_lo : ℝ) := Nat.le_ceil _
      have h2 : (a_lo : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hε_le : ε0 ≤ x0 / 2 := min_le_left _ _
      have h3 : x0 / 2 ≤ x0 - ε0 := by linarith only [hε_le]
      exact le_trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg n)) (le_trans h1 h2)
    have hk1 : 1 ≤ k := by
      have h1 : 4 / x0 ≤ (n : ℝ) := by
        have hle : ⌈4 / x0⌉₊ ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) hn_rest)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
      have h2 : 4 ≤ x0 * (n : ℝ) := by have := (div_le_iff₀ hx0_pos).mp h1; linarith only [this]
      have h3 : (1 : ℝ) ≤ (k : ℝ) := by linarith only [hk_ge_x02, h2]
      exact_mod_cast h3
    have hdist_f : dist ((k : ℝ) / (n : ℝ)) x0 < δ_f := by
      rw [Real.dist_eq]
      have hlo : (x0 - ε0) * (n : ℝ) ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk.1)
      have hhi : (k : ℝ) ≤ (x0 + ε0) * (n : ℝ) := le_trans (by exact_mod_cast hk.2) (Nat.floor_le (by positivity))
      have habs : |(k : ℝ) / (n : ℝ) - x0| ≤ ε0 := by
        rw [abs_le]; constructor
        · rw [le_sub_iff_add_le, le_div_iff₀ hn_pos]; linarith only [hlo]
        · rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]; linarith only [hhi]
      exact lt_of_le_of_lt habs (lt_of_le_of_lt (min_le_right _ _) (by linarith only [hδ_f_pos]))
    have hf_close := hδ_f hdist_f
    rw [hfx0, Real.one_rpow, Real.dist_eq, abs_lt] at hf_close
    have hrb := Rhat_fun_ratio_bounds (s := s) hA hq hp hF1 hFpos hFle1 hθ hq_dvd_n hn_q hk1
    have hRθ_pos : 0 < Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) :=
      Rhat_fun_pos hA hFpos (by positivity)
    have hrat_lo : (1 - η1) ^ 2 ≤
        Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1) / Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) := by
      refine le_trans ?_ hrb.1
      have he1 : 1 - η1 ≤ Real.exp (-((3 * F.card + 2 * (s + 1) : ℕ) : ℝ) / (k : ℝ)) := by
        refine le_trans hexp_lo (Real.exp_le_exp.mpr ?_)
        have hC : ((3 * F.card + 2 * (s + 1) : ℕ) : ℝ) ≤ (C_rat : ℝ) := by
          dsimp only [C_rat]; exact_mod_cast (by omega : 3 * F.card + 2 * (s + 1) ≤ 3 * F.card + 3 * (s + 1) + 1)
        have hdiv : ((3 * F.card + 2 * (s + 1) : ℕ) : ℝ) / (k : ℝ) ≤
            (C_rat : ℝ) / ((x0 / 2) * (n : ℝ)) :=
          div_le_div₀ (by positivity) hC (by positivity) hk_ge_x02
        rw [neg_div]
        linarith only [hdiv]
      have h1m_nn : 0 ≤ 1 - η1 := by have : η1 ≤ 1 / 4 := min_le_left _ _; linarith only [this]
      rw [sq]
      exact mul_le_mul he1 (by linarith only [hf_close.1]) h1m_nn (Real.exp_pos _).le
    have hrat_hi :
        Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1) / Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) ≤
          (1 + η1) ^ 2 := by
      refine le_trans hrb.2 ?_
      have he2 : Real.exp (((F.card + 3 * (s + 1) + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 + η1 := by
        refine le_trans (Real.exp_le_exp.mpr ?_) hexp_hi
        have hC : ((F.card + 3 * (s + 1) + 1 : ℕ) : ℝ) ≤ (C_rat : ℝ) := by
          dsimp only [C_rat]; exact_mod_cast (by omega : F.card + 3 * (s + 1) + 1 ≤ 3 * F.card + 3 * (s + 1) + 1)
        exact div_le_div₀ (by positivity) hC (by positivity) hk_ge_x02
      rw [sq]
      exact mul_le_mul he2 (by linarith only [hf_close.2])
        (Real.rpow_nonneg (fFun_pos hw_pos hr_pos (by positivity) F.card s).le δ) (by positivity)
    exact ⟨(le_div_iff₀ hRθ_pos).mp hrat_lo, (div_le_iff₀ hRθ_pos).mp hrat_hi⟩
  set W1 := ∑ k ∈ Finset.Icc a_lo a_hi, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1)
  set Wθ := ∑ k ∈ Finset.Icc a_lo a_hi, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ))
  have hW1_lo : (1 - η1) ^ 2 * Wθ ≤ W1 := by
    dsimp only [W1, Wθ]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk => (hwin_ratio k hk).1)
  have hW1_hi : W1 ≤ (1 + η1) ^ 2 * Wθ := by
    dsimp only [W1, Wθ]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk => (hwin_ratio k hk).2)
  have hdom1 := hwin_dom 1 h1_mem
  simp only [Rat.cast_one] at hdom1
  have hdomθ := hwin_dom θ hθ
  have hSθ_pos : 0 < ∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) := hsum_pos m θ hθ
  have hWθ_pos : 0 < Wθ := by
    have : 0 < (1 + η1) * Wθ := lt_of_lt_of_le hSθ_pos hdomθ.2
    exact (mul_pos_iff_of_pos_left (by positivity)).mp this
  have htot_lo : (1 - η1) ^ 2 / (1 + η1) ≤
      (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1)) /
        (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ))) := by
    rw [div_le_div_iff₀ (by positivity) hSθ_pos]
    calc (1 - η1) ^ 2 * ∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ))
        ≤ (1 - η1) ^ 2 * ((1 + η1) * Wθ) := mul_le_mul_of_nonneg_left hdomθ.2 (sq_nonneg _)
      _ = (1 + η1) * ((1 - η1) ^ 2 * Wθ) := by ring
      _ ≤ (1 + η1) * W1 := mul_le_mul_of_nonneg_left hW1_lo (by positivity)
      _ ≤ (1 + η1) * ∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hdom1.1 (by positivity)
      _ = (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1)) * (1 + η1) := mul_comm _ _
  have htot_hi :
      (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1)) /
        (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ))) ≤
      (1 + η1) ^ 3 := by
    rw [div_le_iff₀ hSθ_pos]
    calc (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + 1))
        ≤ (1 + η1) * W1 := hdom1.2
      _ ≤ (1 + η1) * ((1 + η1) ^ 2 * Wθ) := mul_le_mul_of_nonneg_left hW1_hi (by positivity)
      _ = (1 + η1) ^ 3 * Wθ := by ring
      _ ≤ (1 + η1) ^ 3 * ∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s n ((k : ℝ) + (θ : ℝ)) :=
          mul_le_mul_of_nonneg_left hdomθ.1 (by positivity)
  have hη1_q : η1 ≤ 1 / 4 := min_le_left _ _
  have hη1_8 : η1 ≤ η / 8 := min_le_right _ _
  rw [Real.dist_eq, abs_lt]
  constructor
  · have h1 : 1 - 4 * η1 < (1 - η1) ^ 2 / (1 + η1) := by
      rw [lt_div_iff₀ (by linarith only [hη1_pos])]
      nlinarith only [hη1_pos, sq_nonneg η1]
    linarith only [h1, htot_lo, hη1_8, hη]
  · have h2 : (1 + η1) ^ 3 < 1 + 6 * η1 := by
      have hsq : η1 ^ 2 ≤ η1 := by nlinarith only [hη1_pos, hη1_q]
      have hcb : η1 ^ 3 ≤ η1 ^ 2 := by nlinarith only [hη1_pos, hη1_q, sq_nonneg η1]
      nlinarith only [hη1_pos, hη1_q, hsq, hcb]
    linarith only [h2, htot_hi, hη1_8, hη]

lemma lemma_ana_abstract {A1A2 : ℝ} {F : Finset ℚ} {q_r p_r s P : ℕ}
    (hA : 0 < A1A2) (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hF1 : 1 ≤ F.card)
    (h1_mem : (1 : ℚ) ∈ F) (hFpos : ∀ θ' ∈ F, (0 : ℚ) < θ') (hFle1 : ∀ θ' ∈ F, θ' ≤ 1)
    (hP_pos : 1 ≤ P) (hq_dvd_P : q_r ∣ P)
    (hs_big : 10 * (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (F.card : ℝ) ≤ (s : ℝ)) :
    let r : ℝ := (p_r : ℝ) / (q_r : ℝ)
    let w : ℝ := 2 * r + 1
    ∃ x0 : ℝ,
      0 < x0 ∧
      x0 < r * (r + 1) * (F.card : ℝ) / (((s + 1 : ℕ) : ℝ) - w * (F.card : ℝ)) ∧
      fFun w r F.card s x0 = 1 ∧
      (∀ m : ℕ, ∀ θ ∈ F, 0 < ∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + (θ : ℝ))) ∧
      Filter.Tendsto
        (fun m : ℕ =>
          Real.log (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + 1)) /
            (((m + 1) * P : ℕ) : ℝ))
        Filter.atTop
        (nhds (Real.log (gFun A1A2 (q_r : ℝ) w r F.card s x0))) ∧
      (∀ θ ∈ F, Filter.Tendsto
        (fun m : ℕ =>
          (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + 1)) /
            (∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + (θ : ℝ))))
        Filter.atTop (nhds 1)) := by
  dsimp only
  set r : ℝ := (p_r : ℝ) / (q_r : ℝ)
  set w : ℝ := 2 * r + 1
  have hq_pos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq
  have hr_pos : 0 < r := by positivity
  have hw_pos : 0 < w := by positivity
  have hP_rpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  have hs_lt : w * (F.card : ℝ) < ((s + 1 : ℕ) : ℝ) := by
    have hw_eq : w = ((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ) := by
      dsimp only [w, r]; push_cast; field_simp [hq_pos.ne']
    have hpos_wf : 0 < (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (F.card : ℝ) :=
      mul_pos (by positivity) (by exact_mod_cast hF1)
    have hs1_cast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; rfl
    rw [hw_eq, hs1_cast]
    linarith
  obtain ⟨x0, hx0_pos, hx0_lt, hfx0, hf_gt, hf_lt, hhx0, hh_max, hmono_h, hanti_h⟩ :=
    prop_4_2_part1 (A1A2 := A1A2) (q_r_real := (q_r : ℝ)) (w := w) (r := r) (Fcard := F.card) (s := s)
      hA hq_pos hr_pos rfl hF1 hs_lt
  set g0 := gFun A1A2 (q_r : ℝ) w r F.card s x0
  have hg0_pos : 0 < g0 := gFun_pos hA hq_pos hw_pos hr_pos hx0_pos F.card s
  have hsum_pos : ∀ m : ℕ, ∀ θ ∈ F,
      0 < ∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + (θ : ℝ)) := by
    intro m θ hθ
    have hq_dvd_n : q_r ∣ (m + 1) * P := dvd_mul_of_dvd_right hq_dvd_P (m + 1)
    have hn_q : 1 ≤ (m + 1) * P / q_r := by
      obtain ⟨c, hc⟩ := hq_dvd_P
      have hc1 : 1 ≤ c := by rcases Nat.eq_zero_or_pos c with rfl | h; simp at hc; omega; exact h
      have heq : (m + 1) * P = q_r * ((m + 1) * c) := by rw [hc]; ring
      rw [heq, Nat.mul_div_right _ (by omega)]; nlinarith
    have hsumm := summable_Rhat_fun (A1A2 := A1A2) hA hq hp hF1 hFpos hFle1 hθ hq_dvd_n hn_q hs_big
    have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hFpos θ hθ
    calc (0 : ℝ) < Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) (((0 : ℕ) : ℝ) + (θ : ℝ)) :=
          Rhat_fun_pos hA hFpos (by simpa using hθ_pos)
      _ ≤ ∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + (θ : ℝ)) :=
          hsumm.le_tsum 0 (fun k _ => (Rhat_fun_pos hA hFpos (by positivity)).le)
  exact ⟨x0, hx0_pos, hx0_lt, hfx0, hsum_pos,
    ana_log_limit hA hq hp hF1 h1_mem hFpos hFle1 hP_pos hq_dvd_P hs_big hx0_pos hhx0 hh_max hmono_h hanti_h hsum_pos,
    ana_ratio_limit hA hq hp hF1 h1_mem hFpos hFle1 hP_pos hq_dvd_P hs_big hx0_pos hfx0 hhx0 hmono_h hanti_h hsum_pos⟩

/- Part 6: Generalized Vandermonde invertibility via Rolle's theorem and integer weights -/

lemma real_poly_pos_roots_le : ∀ (m : ℕ) (e : Fin m → ℕ) (c : Fin m → ℝ) (b : Fin m → ℝ),
    StrictMono e →
    c ≠ 0 →
    StrictMono b →
    (∀ i : Fin m, 0 < b i) →
    ¬ (∀ i : Fin m, ∑ j : Fin m, c j * (b i) ^ (e j) = 0) := by
  intro m
  induction m with
  | zero =>
    intro _ c _ _ hc _ _ _
    exact hc (funext (fun i => Fin.elim0 i))
  | succ m ih =>
    intro e c b he hc hb hb_pos hroots
    rcases m with _ | m'
    · have h0 := hroots 0
      rw [Fin.sum_univ_one] at h0
      have hc0 : c 0 ≠ 0 := by
        intro h; apply hc; ext i; fin_cases i; exact h
      have hp0 : (b 0) ^ (e 0) ≠ 0 := (pow_pos (hb_pos 0) _).ne'
      exact mul_ne_zero hc0 hp0 h0
    · by_cases hc0 : c 0 = 0
      · let e' : Fin (m' + 1) → ℕ := fun j => e j.succ
        let c' : Fin (m' + 1) → ℝ := fun j => c j.succ
        let b' : Fin (m' + 1) → ℝ := fun i => b i.castSucc
        have he' : StrictMono e' := fun i j hij => he (Fin.succ_lt_succ_iff.mpr hij)
        have hb' : StrictMono b' := fun i j hij => hb (Fin.castSucc_lt_castSucc_iff.mpr hij)
        have hc' : c' ≠ 0 := by
          intro h; apply hc; ext j
          refine Fin.cases hc0 (fun j' => congrFun h j') j
        refine ih e' c' b' he' hc' hb' (fun i => hb_pos i.castSucc) (fun i => ?_)
        have h0 := hroots i.castSucc
        rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add] at h0
        exact h0
      · let G : ℝ → ℝ := fun x => ∑ j : Fin (m' + 2), c j * x ^ (e j - e 0)
        have hG_zero : ∀ i : Fin (m' + 2), G (b i) = 0 := by
          intro i
          have h1 : (b i) ^ (e 0) * G (b i) = ∑ j : Fin (m' + 2), c j * (b i) ^ (e j) := by
            dsimp only [G]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            have hle : e 0 ≤ e j := he.monotone (Fin.zero_le j)
            rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hle]
          rw [hroots i] at h1
          exact (mul_eq_zero.mp h1).resolve_left (pow_pos (hb_pos i) _).ne'
        let e' : Fin (m' + 1) → ℕ := fun j => e j.succ - e 0 - 1
        let c' : Fin (m' + 1) → ℝ := fun j => c j.succ * ((e j.succ - e 0 : ℕ) : ℝ)
        have hG_deriv : ∀ x : ℝ, HasDerivAt G (∑ j : Fin (m' + 1), c' j * x ^ (e' j)) x := by
          intro x
          have hterm : ∀ j : Fin (m' + 2),
              HasDerivAt (fun t : ℝ => c j * t ^ (e j - e 0))
                (if j = 0 then 0 else c j * (((e j - e 0 : ℕ) : ℝ) * x ^ (e j - e 0 - 1))) x := by
            intro j
            by_cases hj0 : j = 0
            · subst hj0
              simp only [Nat.sub_self, pow_zero, mul_one, ↓reduceIte]
              exact hasDerivAt_const x (c 0)
            · simp only [hj0, ↓reduceIte]
              exact (hasDerivAt_pow (e j - e 0) x).const_mul (c j)
          have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (m' + 2))))
            (fun j _ => hterm j)
          refine hsum.congr_deriv ?_
          rw [Fin.sum_univ_succ]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [Fin.succ_ne_zero, ↓reduceIte]
          dsimp only [c', e']; ring
        have hG_cont : Continuous G :=
          continuous_iff_continuousAt.mpr (fun x => (hG_deriv x).continuousAt)
        have hex_root : ∀ i : Fin (m' + 1), ∃ y ∈ Set.Ioo (b i.castSucc) (b i.succ),
            ∑ j : Fin (m' + 1), c' j * y ^ (e' j) = 0 := by
          intro i
          have hlt : b i.castSucc < b i.succ := hb Fin.castSucc_lt_succ
          obtain ⟨y, hy_mem, hy_deriv⟩ := exists_deriv_eq_zero hlt hG_cont.continuousOn
            (by rw [hG_zero i.castSucc, hG_zero i.succ])
          rw [(hG_deriv y).deriv] at hy_deriv
          exact ⟨y, hy_mem, hy_deriv⟩
        choose b' hb'_mem hb'_root using hex_root
        have he' : StrictMono e' := by
          intro i j hij
          dsimp only [e']
          have h1 : e 0 < e i.succ := he (Fin.succ_pos i)
          have h2 : e i.succ < e j.succ := he (Fin.succ_lt_succ_iff.mpr hij)
          omega
        have hb' : StrictMono b' := by
          intro i j hij
          have h1 : b' i < b i.succ := (hb'_mem i).2
          have h2 : b i.succ ≤ b j.castSucc := hb.monotone (show i.succ ≤ j.castSucc by
            rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ, Fin.val_castSucc]; exact Nat.succ_le_of_lt hij)
          have h3 : b j.castSucc < b' j := (hb'_mem j).1
          linarith
        have hb'_pos : ∀ i : Fin (m' + 1), 0 < b' i := fun i => lt_trans (hb_pos i.castSucc) (hb'_mem i).1
        have hc' : c' ≠ 0 := by
          intro h
          have hc_succ0 : ∀ j : Fin (m' + 1), c j.succ = 0 := by
            intro j
            have hj := congrFun h j
            dsimp only [c'] at hj
            have hdiff_pos : 0 < e j.succ - e 0 := by
              have := he (Fin.succ_pos j); omega
            have hne : ((e j.succ - e 0 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdiff_pos.ne'
            exact (mul_eq_zero.mp hj).resolve_right hne
          have hG0 := hG_zero 0
          dsimp only [G] at hG0
          rw [Fin.sum_univ_succ] at hG0
          simp only [Nat.sub_self, pow_zero, mul_one] at hG0
          have hrest0 : ∑ j : Fin (m' + 1), c j.succ * (b 0) ^ (e j.succ - e 0) = 0 :=
            Finset.sum_eq_zero (fun j _ => by rw [hc_succ0 j, zero_mul])
          rw [hrest0, add_zero] at hG0
          exact hc0 hG0
        exact ih e' c' b' he' hc' hb' hb'_pos hb'_root

lemma gen_vandermonde_int_weights {Ψ J : Finset ℕ}
    (hΨ_pos : ∀ b ∈ Ψ, 1 ≤ b)
    (hJ_ge2 : ∀ j ∈ J, 2 ≤ j)
    (hcard : J.card + 1 = Ψ.card) :
    ∃ w : ℕ → ℤ,
      (∀ j ∈ J, ∑ b ∈ Ψ, w b * (b : ℤ) ^ j = 0) ∧
      (∑ b ∈ Ψ, w b * (b : ℤ) ≠ 0) := by
  set D := Ψ.card
  have hD_pos : 0 < D := by omega
  have : NeZero D := ⟨hD_pos.ne'⟩
  let bEmb : Fin D ↪o ℕ := Ψ.orderEmbOfFin rfl
  have h1_not : 1 ∉ J := fun h => by have := hJ_ge2 1 h; omega
  set E : Finset ℕ := insert 1 J
  have hE_card : E.card = D := by
    rw [Finset.card_insert_of_notMem h1_not, hcard]
  let eEmb : Fin D ↪o ℕ := E.orderEmbOfFin hE_card
  have he0 : eEmb ⟨0, hD_pos⟩ = 1 := by
    have h1_mem : 1 ∈ Set.range eEmb := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self 1 J
    obtain ⟨k, hk⟩ := h1_mem
    have hle : eEmb ⟨0, hD_pos⟩ ≤ eEmb k := eEmb.monotone (Fin.zero_le k)
    have hge : 1 ≤ eEmb ⟨0, hD_pos⟩ := by
      have hmem : eEmb ⟨0, hD_pos⟩ ∈ E := E.orderEmbOfFin_mem hE_card _
      rcases Finset.mem_insert.mp hmem with h1 | hJ
      · omega
      · have := hJ_ge2 _ hJ; omega
    omega
  let A : Matrix (Fin D) (Fin D) ℤ := fun i j => (bEmb i : ℤ) ^ (eEmb j)
  let A_R : Matrix (Fin D) (Fin D) ℝ := fun i j => (bEmb i : ℝ) ^ (eEmb j)
  have hA_R_det_ne : A_R.det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    refine real_poly_pos_roots_le D (fun j => eEmb j) c (fun i => (bEmb i : ℝ))
      eEmb.strictMono hc_ne (fun i j hij => Nat.cast_lt.mpr (bEmb.strictMono hij))
      (fun i => by exact_mod_cast hΨ_pos _ (Ψ.orderEmbOfFin_mem rfl i)) (fun i => ?_)
    have hi := congrFun hc_mul i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A_R] at hi
    simpa [mul_comm] using hi
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    have hmap : A.map (Int.castRingHom ℝ) = A_R := by
      ext i j
      show (((bEmb i : ℤ) ^ (eEmb j) : ℤ) : ℝ) = (bEmb i : ℝ) ^ (eEmb j)
      push_cast; rfl
    have hdet_eq : A_R.det = (A.det : ℝ) := by
      rw [← hmap]
      exact (RingHom.map_det (Int.castRingHom ℝ) A).symm
    rw [h0, Int.cast_zero] at hdet_eq
    exact hA_R_det_ne hdet_eq
  have hadj := Matrix.adjugate_mul A
  let idx0 : Fin D := ⟨0, hD_pos⟩
  let w : ℕ → ℤ := fun b =>
    if h : b ∈ Ψ then A.adjugate idx0 ((Ψ.orderIsoOfFin rfl).symm ⟨b, h⟩) else 0
  have hw_sum : ∀ j : Fin D, ∑ b ∈ Ψ, w b * (b : ℤ) ^ (eEmb j) = (A.adjugate * A) idx0 j := by
    intro j
    rw [Matrix.mul_apply]
    rw [← Finset.sum_coe_sort Ψ (fun b => w b * (b : ℤ) ^ (eEmb j))]
    refine (Fintype.sum_equiv (Ψ.orderIsoOfFin rfl).symm _ _ (fun x => ?_))
    have hval : bEmb ((Ψ.orderIsoOfFin rfl).symm x) = x.val :=
      congrArg Subtype.val ((Ψ.orderIsoOfFin rfl).apply_symm_apply x)
    show (if h : x.val ∈ Ψ then A.adjugate idx0 ((Ψ.orderIsoOfFin rfl).symm ⟨x.val, h⟩) else 0) *
        (x.val : ℤ) ^ (eEmb j) =
      A.adjugate idx0 ((Ψ.orderIsoOfFin rfl).symm x) * (bEmb ((Ψ.orderIsoOfFin rfl).symm x) : ℤ) ^ (eEmb j)
    simp only [x.2, ↓reduceDIte, Subtype.coe_eta]
    rw [hval]
  refine ⟨w, ?_, ?_⟩
  · intro j hj
    have hj_mem : j ∈ Set.range eEmb := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem hj
    obtain ⟨k, hk⟩ := hj_mem
    have hk_ne : k ≠ idx0 := by
      intro heq
      rw [heq, he0] at hk
      have := hJ_ge2 j hj
      omega
    rw [← hk, hw_sum k, hadj, Matrix.smul_apply, Matrix.one_apply_ne hk_ne.symm, smul_zero]
  · have h1 := hw_sum idx0
    rw [he0, hadj, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    intro h0
    have hpow1 : ∑ b ∈ Ψ, w b * (b : ℤ) ^ 1 = ∑ b ∈ Ψ, w b * (b : ℤ) := by simp
    rw [hpow1] at h1
    exact hA_det_ne (h1.symm.trans h0)

/- Part 7: Connecting Stages 1, 2, 3 to FinalProp and Audit.A1638.claim_1 -/

lemma rat_den_div_of_coprime {a b : ℕ} (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).den = b := by
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (b : ℚ) * ((a : ℚ) / (b : ℚ)) = ((a : ℤ) : ℚ) := by
    push_cast; exact mul_div_cancel₀ _ hb_ne
  have hdvd1 : ((a : ℚ) / (b : ℚ)).den ∣ b := rat_den_dvd_of_mul_eq_int h1
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hmul : (q.den : ℚ) * q = (q.num : ℚ) := by
    have hne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [Rat.num_div_den]
      _ = (q.num : ℚ) := mul_div_cancel₀ _ hne
  have hmul_b : (q.den : ℚ) * (a : ℚ) = (q.num : ℚ) * (b : ℚ) := by
    have hq : q = (a : ℚ) / (b : ℚ) := rfl
    rw [hq] at hmul
    field_simp [hb_ne] at hmul
    linarith
  have hmul_z : (q.den : ℤ) * (a : ℤ) = q.num * (b : ℤ) := by exact_mod_cast hmul_b
  have hdvd_z : (b : ℤ) ∣ (q.den : ℤ) * (a : ℤ) := ⟨q.num, by linarith⟩
  have hdvd_n : b ∣ q.den * a := by
    have h := Int.natCast_dvd.mp hdvd_z
    simpa [Int.natAbs_mul] using h
  have hdvd2 : b ∣ q.den := hcop.symm.dvd_of_dvd_mul_right hdvd_n
  exact Nat.dvd_antisymm hdvd1 hdvd2

lemma goodZeroSet_fSetFin (B : ℝ) (hB : 1 ≤ B) : GoodZeroSet (fSetFin B) := by
  have hB0 : 0 ≤ B := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1_mem : 1 ∈ psiPos B := (mem_psiPos_iff hB0).mpr ⟨le_rfl, by simpa using hB⟩
    simpa using mem_fSetFin_of_div hB0 h1_mem le_rfl le_rfl
  · intro θ hθ
    unfold fSetFin at hθ
    obtain ⟨b, hb, hθb⟩ := Finset.mem_biUnion.mp hθ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hθb
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hb1 : 1 ≤ b := ((mem_psiPos_iff hB0).mp hb).1
    exact div_pos (by exact_mod_cast ha1) (by exact_mod_cast hb1)
  · intro θ hθ
    unfold fSetFin at hθ
    obtain ⟨b, hb, hθb⟩ := Finset.mem_biUnion.mp hθ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hθb
    have hab : a ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
    have hb1 : 1 ≤ b := ((mem_psiPos_iff hB0).mp hb).1
    rw [div_le_one (by exact_mod_cast hb1 : (0 : ℚ) < (b : ℚ))]
    exact_mod_cast hab
  · intro θ hθ hθ1
    unfold fSetFin at hθ
    obtain ⟨b, hb, hθb⟩ := Finset.mem_biUnion.mp hθ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hθb
    have haIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hb1 : 1 ≤ b := ((mem_psiPos_iff hB0).mp hb).1
    have hab_lt : a < b := by
      refine lt_of_le_of_ne haIcc.2 (fun heq => ?_)
      subst heq
      have hne : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      exact hθ1 (div_self hne)
    have hsub : (1 : ℚ) - (a : ℚ) / (b : ℚ) = ((b - a : ℕ) : ℚ) / (b : ℚ) := by
      have hne : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      rw [Nat.cast_sub (le_of_lt hab_lt)]
      field_simp [hne]
    rw [hsub]
    exact mem_fSetFin_of_div hB0 hb (by omega) (by omega)

lemma prod_fSetFin_den (B : ℝ) (hB : 0 ≤ B) (f : ℕ → ℝ) :
    ∏ θ ∈ fSetFin B, f θ.den = ∏ b ∈ psiPos B, (f b) ^ Nat.totient b := by
  unfold fSetFin
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl (fun b hb => ?_)
    have hb1 : 1 ≤ b := ((mem_psiPos_iff hB).mp hb).1
    rw [Finset.prod_image]
    · have hconst : ∀ a ∈ (Finset.Icc 1 b).filter (fun a : ℕ => Nat.Coprime a b),
          f ((a : ℚ) / (b : ℚ)).den = f b := by
        intro a ha
        rw [rat_den_div_of_coprime hb1 (Finset.mem_filter.mp ha).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      congr 1
      by_cases hb_eq1 : b = 1
      · subst hb_eq1; decide
      · have hbij : ((Finset.Icc 1 b).filter (fun a => Nat.Coprime a b)).card =
            ((Finset.range b).filter (fun a => Nat.Coprime a b)).card := by
          refine Finset.card_bij (fun a _ => a) ?_ (fun _ _ _ _ h => h) ?_
          · intro a ha
            have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
            have hcop := (Finset.mem_filter.mp ha).2
            have hlt : a < b := lt_of_le_of_ne h1.2 (fun heq => by
              rw [heq, Nat.coprime_self] at hcop; exact hb_eq1 hcop)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hcop⟩
          · intro a ha
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
            have hcop := (Finset.mem_filter.mp ha).2
            have hpos : 1 ≤ a := by
              by_contra h0; push Not at h0
              have ha0 : a = 0 := by omega
              rw [ha0, Nat.coprime_zero_left] at hcop; exact hb_eq1 hcop
            exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, le_of_lt hlt⟩, hcop⟩, rfl⟩
        rw [hbij, Nat.totient_eq_card_coprime]
        congr 1; ext a; simp [Nat.coprime_comm]
    · intro a1 _ a2 _ heq
      have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      exact_mod_cast (div_left_inj₀ hb0).mp heq
  · intro b1 hb1 b2 hb2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨a2, ha2, hqeq⟩ := Finset.mem_image.mp h2
    have hcop1 := (Finset.mem_filter.mp ha1).2
    have hcop2 := (Finset.mem_filter.mp ha2).2
    have hb1_pos : 1 ≤ b1 := ((mem_psiPos_iff hB).mp hb1).1
    have hb2_pos : 1 ≤ b2 := ((mem_psiPos_iff hB).mp hb2).1
    have hmul : (a1 : ℚ) * (b2 : ℚ) = (a2 : ℚ) * (b1 : ℚ) := by
      have hb1_ne : (b1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : b1 ≠ 0)
      have hb2_ne : (b2 : ℚ) ≠ 0 := by exact_mod_cast (by omega : b2 ≠ 0)
      rw [div_eq_div_iff hb2_ne hb1_ne] at hqeq
      linarith
    have hmul_nat : a1 * b2 = a2 * b1 := by exact_mod_cast hmul
    have h12 : b1 ∣ b2 := hcop1.symm.dvd_of_dvd_mul_left (hmul_nat ▸ dvd_mul_left b1 a2)
    have h21 : b2 ∣ b1 := hcop2.symm.dvd_of_dvd_mul_left (hmul_nat.symm ▸ dvd_mul_left b2 a1)
    exact hne (Nat.dvd_antisymm h12 h21)

noncomputable def A1_F_real (F : Finset ℚ) (q_r p_r : ℕ) : ℝ :=
  (∏ θ ∈ F, (θ.den : ℝ)) ^ (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ))

noncomputable def A2_F_real (F : Finset ℚ) (q_r p_r : ℕ) : ℝ :=
  ∏ θ ∈ F, ∏ p ∈ θ.den.primeFactors,
    (p : ℝ) ^ (((2 * p_r + q_r : ℕ) : ℝ) / ((q_r : ℝ) * ((p : ℝ) - 1)))

lemma A1_F_real_pos (F : Finset ℚ) (q_r p_r : ℕ) : 0 < A1_F_real F q_r p_r := by
  unfold A1_F_real
  refine Real.rpow_pos_of_pos ?_ _
  exact Finset.prod_pos (fun θ _ => by exact_mod_cast θ.den_pos)

lemma A2_F_real_pos (F : Finset ℚ) (q_r p_r : ℕ) : 0 < A2_F_real F q_r p_r := by
  unfold A2_F_real
  refine Finset.prod_pos (fun θ _ => Finset.prod_pos (fun p hp => ?_))
  exact Real.rpow_pos_of_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _

lemma R_real_shift_eq_Rhat_fun {F : Finset ℚ} (hF : GoodZeroSet F) {q_r p_r s n : ℕ}
    (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hn1 : 1 ≤ n) (hdvd : P_step_F F q_r ∣ n) (t : ℝ) :
    R_real F q_r p_r s n (t + ((p_r * (n / q_r) : ℕ) : ℝ)) =
      Rhat_fun (A1_F_real F q_r p_r * A2_F_real F q_r p_r) F q_r p_r s n t := by
  have ⟨hq_dvd, _, _, _, _, hpm1⟩ := P_step_F_dvd_props hq hp hn1 hdvd
  set Wn := (2 * p_r + q_r) * (n / q_r)
  set rn := p_r * (n / q_r)
  have hqn : q_r * (n / q_r) = n := Nat.mul_div_cancel' hq_dvd
  have hq_pos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq
  have hWn_r : (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (n : ℝ) = (Wn : ℝ) := by
    have hqn_r : (q_r : ℝ) * ((n / q_r : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hqn
    dsimp only [Wn]; push_cast; field_simp [hq_pos.ne']; linarith
  have hA1_pow : (A1_F_real F q_r p_r) ^ n = ∏ θ ∈ F, (θ.den : ℝ) ^ Wn := by
    unfold A1_F_real
    have hpos : 0 < ∏ θ ∈ F, (θ.den : ℝ) := Finset.prod_pos (fun θ _ => by exact_mod_cast θ.den_pos)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, hWn_r, Real.rpow_natCast, Finset.prod_pow]
  have hA2_pow : (A2_F_real F q_r p_r) ^ n =
      ∏ θ ∈ F, ∏ p ∈ θ.den.primeFactors, (p : ℝ) ^ (Wn / (p - 1)) := by
    unfold A2_F_real
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun θ hθ => ?_)
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun p hp' => ?_)
    have hprime := Nat.prime_of_mem_primeFactors hp'
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
      linarith
    have hdiv_nat : (p - 1) ∣ Wn := dvd_mul_of_dvd_right (hpm1 θ hθ p hp') _
    have hdiv_eq : (((2 * p_r + q_r : ℕ) : ℝ) / ((q_r : ℝ) * ((p : ℝ) - 1))) * (n : ℝ) =
        ((Wn / (p - 1) : ℕ) : ℝ) := by
      have h1 : (p - 1) * (Wn / (p - 1)) = Wn := Nat.mul_div_cancel' hdiv_nat
      have h1r : ((p : ℝ) - 1) * ((Wn / (p - 1) : ℕ) : ℝ) = (Wn : ℝ) := by
        have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hprime.one_le, Nat.cast_one]
        rw [← hcast, ← Nat.cast_mul, h1]
      rw [div_mul_eq_div_div, div_mul_eq_mul_div, hWn_r, ← h1r, mul_div_cancel_left₀ _ hpm1_pos.ne']
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, hdiv_eq, Real.rpow_natCast]
  rw [R_real_eval_formula hF q_r p_r s n (t + (rn : ℝ))]
  unfold Rhat_fun
  dsimp only
  rw [mul_pow, hA1_pow, hA2_pow]
  dsimp only [rn, Wn]
  simp only [add_sub_cancel_right]

lemma log_A1_F_real_fSetFin (B : ℝ) (hB : 0 ≤ B) {q_r p_r : ℕ} (_hq : 1 ≤ q_r) :
    Real.log (A1_F_real (fSetFin B) q_r p_r) =
      (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) *
        ∑ b ∈ psiPos B, (Nat.totient b : ℝ) * Real.log (b : ℝ) := by
  unfold A1_F_real
  have hpos : 0 < ∏ θ ∈ fSetFin B, (θ.den : ℝ) :=
    Finset.prod_pos (fun θ _ => by exact_mod_cast θ.den_pos)
  rw [Real.log_rpow hpos, prod_fSetFin_den B hB (fun b => (b : ℝ)),
    Real.log_prod (fun b hb => pow_ne_zero _ (by
      exact_mod_cast (show b ≠ 0 by have := ((mem_psiPos_iff hB).mp hb).1; omega)))]
  congr 1
  refine Finset.sum_congr rfl (fun b _ => by rw [Real.log_pow])

lemma log_A2_F_real_fSetFin (B : ℝ) (hB : 0 ≤ B) {q_r p_r : ℕ} (hq : 1 ≤ q_r) :
    Real.log (A2_F_real (fSetFin B) q_r p_r) =
      (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) *
        ∑ b ∈ psiPos B, (Nat.totient b : ℝ) *
          ∑ p ∈ b.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
  unfold A2_F_real
  rw [prod_fSetFin_den B hB (fun b => ∏ p ∈ b.primeFactors,
      (p : ℝ) ^ (((2 * p_r + q_r : ℕ) : ℝ) / ((q_r : ℝ) * ((p : ℝ) - 1))))]
  rw [Real.log_prod (fun b _ => (pow_pos (Finset.prod_pos (fun p hp =>
      Real.rpow_pos_of_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _)) _).ne')]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Real.log_pow, Real.log_prod (fun p hp =>
      (Real.rpow_pos_of_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _).ne')]
  have hterm : ∀ p ∈ b.primeFactors,
      Real.log ((p : ℝ) ^ (((2 * p_r + q_r : ℕ) : ℝ) / ((q_r : ℝ) * ((p : ℝ) - 1)))) =
        (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hq_ne : (q_r : ℝ) ≠ 0 := by exact_mod_cast (by omega : q_r ≠ 0)
    have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
      linarith
    rw [Real.log_rpow hp_pos]
    field_simp [hq_ne, hpm1_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

/- Proposition 5.1 (FinalProp) -/

lemma final_prop [DecidablePred (fun i : ℕ => Irrational (zetaVal i))]
    {F : Finset ℚ} (hF : GoodZeroSet F) {Ψ : Finset ℕ}
    (hΨ_pos : ∀ b ∈ Ψ, 1 ≤ b)
    (hΨ_div : ∀ b ∈ Ψ, ∀ k ∈ Finset.Icc 1 b, (k : ℚ) / (b : ℚ) ∈ F)
    (hΨ_ne : Ψ.Nonempty)
    {q_r p_r s : ℕ} (hq : 1 ≤ q_r) (hp : 1 ≤ p_r) (hs_odd : Odd s) (hs3 : 3 ≤ s)
    (hs_big : 10 * (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (F.card : ℝ) ≤ (s : ℝ))
    (hΨ_le_Is : Ψ.card ≤ ((Finset.Icc 3 s).filter Odd).card)
    {x0 : ℝ} (hx0_pos : 0 < x0)
    (hfx0 : fFun (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0 = 1)
    (hg0_lt : gFun (A1_F_real F q_r p_r * A2_F_real F q_r p_r) (q_r : ℝ)
        (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ)) F.card s x0 <
        Real.exp (-((s + 1 : ℕ) : ℝ))) :
    Ψ.card ≤ (((Finset.Icc 3 s).filter Odd).filter (fun i => Irrational (zetaVal i))).card := by
  by_contra hlt
  push Not at hlt
  set I_s := (Finset.Icc 3 s).filter Odd
  set IrrSet := I_s.filter (fun i => Irrational (zetaVal i))
  have hIrr_le : IrrSet.card ≤ Ψ.card - 1 := by omega
  have hΨ_ge1 : 1 ≤ Ψ.card := Finset.card_pos.mpr hΨ_ne
  -- Choose J ⊆ I_s with IrrSet ⊆ J and J.card = Ψ.card - 1
  have hex_J : ∃ J : Finset ℕ, IrrSet ⊆ J ∧ J ⊆ I_s ∧ J.card = Ψ.card - 1 := by
    have hcard_le : (I_s \ IrrSet).card ≥ (Ψ.card - 1) - IrrSet.card := by
      have h1 : IrrSet ⊆ I_s := Finset.filter_subset _ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h1]
      omega
    obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hcard_le
    refine ⟨IrrSet ∪ K, Finset.subset_union_left,
      Finset.union_subset (Finset.filter_subset _ _) (Finset.Subset.trans hKsub Finset.sdiff_subset), ?_⟩
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hKsub Finset.disjoint_sdiff),
      hKcard]
    omega
  obtain ⟨J, hIrr_sub_J, hJ_sub_Is, hJ_card⟩ := hex_J
  have hJ_ge2 : ∀ j ∈ J, 2 ≤ j := by
    intro j hj
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hJ_sub_Is hj)).1).1
    omega
  -- Integer elimination weights w : ℕ → ℤ from Generalized Vandermonde
  obtain ⟨w, hw_zero, hw_one_ne⟩ := gen_vandermonde_int_weights hΨ_pos hJ_ge2 (by omega)
  -- For every i ∈ I_s \ J, zetaVal i is rational
  have hrat_i : ∀ i : ℕ, ∃ q : ℚ, i ∈ I_s \ J → (q : ℝ) = zetaVal i := by
    intro i
    by_cases hi : i ∈ I_s \ J
    · have ⟨hi_Is, hi_notJ⟩ := Finset.mem_sdiff.mp hi
      have hnot_irr : ¬ Irrational (zetaVal i) := fun hirr =>
        hi_notJ (hIrr_sub_J (Finset.mem_filter.mpr ⟨hi_Is, hirr⟩))
      unfold Irrational at hnot_irr
      push Not at hnot_irr
      obtain ⟨q, hq⟩ := hnot_irr
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose q_of hq_of using hrat_i
  set A_den : ℕ := ∏ i ∈ I_s \ J, (q_of i).den
  have hA_den_pos : 1 ≤ A_den :=
    Finset.prod_pos (fun i _ => (q_of i).den_pos)
  have hAzeta_int : ∀ i ∈ I_s \ J, ∃ z : ℤ, (A_den : ℝ) * zetaVal i = (z : ℝ) := by
    intro i hi
    have hdvd : (q_of i).den ∣ A_den := Finset.dvd_prod_of_mem _ hi
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨(q_of i).num * (m : ℤ), ?_⟩
    rw [← hq_of i hi]
    have hmul : ((q_of i).den : ℚ) * q_of i = ((q_of i).num : ℚ) := by
      have hne : ((q_of i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q_of i).den_ne_zero
      calc ((q_of i).den : ℚ) * q_of i = ((q_of i).den : ℚ) * (((q_of i).num : ℚ) / ((q_of i).den : ℚ)) := by
            rw [Rat.num_div_den]
        _ = ((q_of i).num : ℚ) := mul_div_cancel₀ _ hne
    have hmul_r : ((q_of i).den : ℝ) * (q_of i : ℝ) = ((q_of i).num : ℝ) := by exact_mod_cast hmul
    have hm_r : (A_den : ℝ) = ((q_of i).den : ℝ) * (m : ℝ) := by exact_mod_cast hm
    rw [hm_r]; push_cast; linear_combination (m : ℝ) * hmul_r
  -- Apply lemma_ana_abstract along n_m = (m + 1) * P_step_F F q_r
  set P := P_step_F F q_r
  have hP_pos : 1 ≤ P := P_step_F_pos F hq
  have hq_dvd_P : q_r ∣ P := by
    unfold P P_step_F
    exact dvd_trans (dvd_mul_left q_r 2) (dvd_mul_right _ _)
  have hF1 : 1 ≤ F.card := Finset.card_pos.mpr ⟨1, hF.one_mem⟩
  set A1A2 := A1_F_real F q_r p_r * A2_F_real F q_r p_r
  have hA1A2_pos : 0 < A1A2 := mul_pos (A1_F_real_pos F q_r p_r) (A2_F_real_pos F q_r p_r)
  obtain ⟨x0', hx0'_pos, _, hfx0', hsum_pos, hlog_tend, hratio_tend⟩ :=
    lemma_ana_abstract hA1A2_pos hq hp hF1 hF.one_mem hF.pos hF.le_one hP_pos hq_dvd_P hs_big
  -- Show x0' = x0 by uniqueness of root of fFun = 1!
  set r : ℝ := (p_r : ℝ) / (q_r : ℝ)
  set w_r : ℝ := 2 * r + 1
  have hq_rpos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq
  have hs_lt : w_r * (F.card : ℝ) < ((s + 1 : ℕ) : ℝ) := by
    have hw_eq : w_r = ((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ) := by
      dsimp only [w_r, r]; push_cast; field_simp [hq_rpos.ne']
    have hs1_cast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; rfl
    rw [hw_eq, hs1_cast]
    linarith [mul_pos (show 0 < ((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ) by positivity)
      (by exact_mod_cast hF1 : (0 : ℝ) < (F.card : ℝ))]
  obtain ⟨x0u, hx0u_pos, _, hfx0u, hfu_gt, hfu_lt, _, _, _, _⟩ :=
    prop_4_2_part1 (A1A2 := A1A2) (q_r_real := (q_r : ℝ)) (w := w_r) (r := r) (Fcard := F.card) (s := s)
      hA1A2_pos hq_rpos (by positivity) rfl hF1 hs_lt
  have hx0_eq_u : x0 = x0u := by
    rcases lt_trichotomy x0 x0u with hlt' | heq | hgt'
    · linarith [hfu_gt x0 hx0_pos hlt']
    · exact heq
    · linarith [hfu_lt x0 hgt']
  have hx0'_eq_u : x0' = x0u := by
    rcases lt_trichotomy x0' x0u with hlt' | heq | hgt'
    · linarith [hfu_gt x0' hx0'_pos hlt']
    · exact heq
    · linarith [hfu_lt x0' hgt']
  -- Define r_tilde m for n = (m + 1) * P
  let r_tilde : ℕ → ℝ := fun m =>
    ∑ b ∈ Ψ, (w b : ℝ) * ∑ k ∈ Finset.Icc 1 b, r_ntheta F q_r p_r s ((m + 1) * P) ((k : ℚ) / (b : ℚ))
  -- Arithmetic: A_den * d_{n+1}^(s+1) * r_tilde m ∈ ℤ for every m!
  have hr_tilde_int : ∀ m : ℕ, ∃ z : ℤ,
      (A_den : ℝ) * (Nat.lcmUpto ((m + 1) * P + 1) : ℝ) ^ (s + 1) * r_tilde m = (z : ℝ) := by
    intro m
    set n := (m + 1) * P
    have hn1 : 1 ≤ n := by dsimp only [n]; nlinarith
    have hdvd_n : P_step_F F q_r ∣ n := dvd_mul_left P (m + 1)
    have hdeg_n : 1 + (2 * p_r + q_r) * (n / q_r) * F.card + 2 ≤ (s + 1) * (n + 1) := by
      have ⟨hq_dvd_n, _, _, _, _, _⟩ := P_step_F_dvd_props hq hp hn1 hdvd_n
      have hqn : q_r * (n / q_r) = n := Nat.mul_div_cancel' hq_dvd_n
      have h1 : 10 * ((2 * p_r + q_r) * (n / q_r) * F.card : ℝ) ≤ (s : ℝ) * (n : ℝ) := by
        have hqn_r : (q_r : ℝ) * ((n / q_r : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hqn
        have hmul := mul_le_mul_of_nonneg_right hs_big (by positivity : (0 : ℝ) ≤ (n : ℝ))
        have hrew : 10 * (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (F.card : ℝ) * (n : ℝ) =
            10 * ((2 * p_r + q_r) * (n / q_r) * F.card : ℝ) := by
          push_cast; field_simp [hq_rpos.ne']
        linarith
      have hnat : 10 * ((2 * p_r + q_r) * (n / q_r) * F.card) ≤ s * n := by exact_mod_cast h1
      nlinarith
    -- Rewrite r_tilde m using lemma_lin and hurwitzZeta_sum_div!
    have hrew : r_tilde m =
        (∑ b ∈ Ψ, (w b : ℝ) * ∑ k ∈ Finset.Icc 1 b, (rho_0 F q_r p_r s n ((k : ℚ) / (b : ℚ)) : ℝ)) +
        ∑ i ∈ I_s \ J,
          ((∑ b ∈ Ψ, (w b : ℝ) * (b : ℝ) ^ i) * (rho_i F q_r p_r s n i : ℝ) * zetaVal i) := by
      dsimp only [r_tilde]
      have hinner : ∀ b ∈ Ψ,
          (∑ k ∈ Finset.Icc 1 b, r_ntheta F q_r p_r s n ((k : ℚ) / (b : ℚ))) =
            (∑ k ∈ Finset.Icc 1 b, (rho_0 F q_r p_r s n ((k : ℚ) / (b : ℚ)) : ℝ)) +
            ∑ i ∈ I_s, (rho_i F q_r p_r s n i : ℝ) * ((b : ℝ) ^ i * zetaVal i) := by
        intro b hb
        have hterm : ∀ k ∈ Finset.Icc 1 b,
            r_ntheta F q_r p_r s n ((k : ℚ) / (b : ℚ)) =
              (rho_0 F q_r p_r s n ((k : ℚ) / (b : ℚ)) : ℝ) +
              ∑ i ∈ I_s, (rho_i F q_r p_r s n i : ℝ) * hurwitzZeta i ((k : ℝ) / (b : ℝ)) := by
          intro k hk
          have h := lemma_lin hF hq hp hs_odd hs3 hn1 hdvd_n hdeg_n (hΨ_div b hb k hk)
          simpa using h
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [← Finset.mul_sum]
        have hi2 : 2 ≤ i := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1; omega
        rw [hurwitzZeta_sum_div i hi2 b (hΨ_pos b hb)]
        rfl
      rw [Finset.sum_congr rfl (fun b hb => by rw [hinner b hb, mul_add]), Finset.sum_add_distrib]
      congr 1
      have hcomm : (∑ b ∈ Ψ, (w b : ℝ) * ∑ i ∈ I_s, (rho_i F q_r p_r s n i : ℝ) * ((b : ℝ) ^ i * zetaVal i)) =
          ∑ i ∈ I_s, (∑ b ∈ Ψ, (w b : ℝ) * (b : ℝ) ^ i) * (rho_i F q_r p_r s n i : ℝ) * zetaVal i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun b _ => by ring)
      rw [hcomm]
      refine (Finset.sum_subset Finset.sdiff_subset (fun i hi hnot => ?_)).symm
      have hiJ : i ∈ J := by
        by_contra h
        exact hnot (Finset.mem_sdiff.mpr ⟨hi, h⟩)
      have h0 : ∑ b ∈ Ψ, (w b : ℝ) * (b : ℝ) ^ i = 0 := by exact_mod_cast hw_zero i hiJ
      rw [h0, zero_mul, zero_mul]
    rw [hrew, mul_add]
    have hsum_int_R : ∀ {t : Finset ℕ} {f : ℕ → ℝ},
        (∀ x ∈ t, ∃ z : ℤ, f x = (z : ℝ)) → ∃ z : ℤ, ∑ x ∈ t, f x = (z : ℝ) := by
      intro t f hf
      classical
      induction t using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a u ha ih =>
        obtain ⟨za, hza⟩ := hf a (Finset.mem_insert_self a u)
        obtain ⟨zu, hzu⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
        exact ⟨za + zu, by rw [Finset.sum_insert ha, hza, hzu, Int.cast_add]⟩
    have hpart1 : ∃ z : ℤ,
        (A_den : ℝ) * (Nat.lcmUpto (n + 1) : ℝ) ^ (s + 1) *
          (∑ b ∈ Ψ, (w b : ℝ) * ∑ k ∈ Finset.Icc 1 b, (rho_0 F q_r p_r s n ((k : ℚ) / (b : ℚ)) : ℝ)) = (z : ℝ) := by
      rw [Finset.mul_sum]
      refine hsum_int_R (fun b hb => ?_)
      rw [← mul_assoc, Finset.mul_sum]
      refine hsum_int_R (fun k hk => ?_)
      obtain ⟨z0, hz0⟩ := ari_rho_0 hF hq hp hs_odd hn1 hdvd_n hdeg_n (hΨ_div b hb k hk)
      have hz0_r : (Nat.lcmUpto (n + 1) : ℝ) ^ (s + 1) * (rho_0 F q_r p_r s n ((k : ℚ) / (b : ℚ)) : ℝ) = (z0 : ℝ) := by
        exact_mod_cast hz0
      refine ⟨(w b) * (A_den : ℤ) * z0, ?_⟩
      push_cast
      linear_combination (w b : ℝ) * (A_den : ℝ) * hz0_r
    have hpart2 : ∃ z : ℤ,
        (A_den : ℝ) * (Nat.lcmUpto (n + 1) : ℝ) ^ (s + 1) *
          (∑ i ∈ I_s \ J,
            ((∑ b ∈ Ψ, (w b : ℝ) * (b : ℝ) ^ i) * (rho_i F q_r p_r s n i : ℝ) * zetaVal i)) = (z : ℝ) := by
      rw [Finset.mul_sum]
      refine hsum_int_R (fun i hi => ?_)
      obtain ⟨z_zeta, hz_zeta⟩ := hAzeta_int i hi
      obtain ⟨z_rho, hz_rho⟩ := ari_rho_i (F := F) (i := i) hq hp hs_odd hn1 hdvd_n
      obtain ⟨q_d, hq_d⟩ := nat_lcmUpto_dvd_succ n
      have hi_le : i ≤ s + 1 := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1).2; omega
      have hD_rho : (Nat.lcmUpto (n + 1) : ℝ) ^ (s + 1) * (rho_i F q_r p_r s n i : ℝ) =
          (((Nat.lcmUpto (n + 1) : ℤ) ^ i * (q_d : ℤ) ^ (s + 1 - i) * z_rho : ℤ) : ℝ) := by
        have hpow : (Nat.lcmUpto (n + 1) : ℝ) ^ (s + 1) =
            (Nat.lcmUpto (n + 1) : ℝ) ^ i * (Nat.lcmUpto (n + 1) : ℝ) ^ (s + 1 - i) := by
          rw [← pow_add]; congr 1; omega
        have hqd_r : (Nat.lcmUpto (n + 1) : ℝ) = (Nat.lcmUpto n : ℝ) * (q_d : ℝ) := by exact_mod_cast hq_d
        have hpow2 : (Nat.lcmUpto (n + 1) : ℝ) ^ (s + 1 - i) =
            (Nat.lcmUpto n : ℝ) ^ (s + 1 - i) * (q_d : ℝ) ^ (s + 1 - i) := by
          rw [hqd_r, mul_pow]
        have hz_rho_r : (Nat.lcmUpto n : ℝ) ^ (s + 1 - i) * (rho_i F q_r p_r s n i : ℝ) = (z_rho : ℝ) := by
          exact_mod_cast hz_rho
        rw [hpow, hpow2]
        push_cast
        linear_combination (Nat.lcmUpto (n + 1) : ℝ) ^ i * (q_d : ℝ) ^ (s + 1 - i) * hz_rho_r
      refine ⟨(∑ b ∈ Ψ, w b * (b : ℤ) ^ i) *
        ((Nat.lcmUpto (n + 1) : ℤ) ^ i * (q_d : ℤ) ^ (s + 1 - i) * z_rho) * z_zeta, ?_⟩
      push_cast at hD_rho ⊢
      linear_combination
        (∑ b ∈ Ψ, (w b : ℝ) * (b : ℝ) ^ i) * ((A_den : ℝ) * zetaVal i) * hD_rho +
        (∑ b ∈ Ψ, (w b : ℝ) * (b : ℝ) ^ i) *
          ((Nat.lcmUpto (n + 1) : ℝ) ^ i * (q_d : ℝ) ^ (s + 1 - i) * (z_rho : ℝ)) * hz_zeta
    obtain ⟨z1, hz1⟩ := hpart1
    obtain ⟨z2, hz2⟩ := hpart2
    exact ⟨z1 + z2, by rw [hz1, hz2, Int.cast_add]⟩
  -- Analysis: show r_tilde m / r_{n, 1} -> W_sum != 0 and log(A_den * d_{n+1}^(s+1) * |r_tilde m|) / n < 0!
  have hr_eq_Rhat : ∀ m : ℕ, ∀ θ ∈ F,
      r_ntheta F q_r p_r s ((m + 1) * P) θ =
        ∑' k : ℕ, Rhat_fun A1A2 F q_r p_r s ((m + 1) * P) ((k : ℝ) + (θ : ℝ)) := by
    intro m θ hθ
    set n := (m + 1) * P
    have hn1 : 1 ≤ n := by dsimp only [n]; nlinarith
    have hdvd_n : P_step_F F q_r ∣ n := dvd_mul_left P (m + 1)
    have hdeg_n : 1 + (2 * p_r + q_r) * (n / q_r) * F.card + 2 ≤ (s + 1) * (n + 1) := by
      have ⟨hq_dvd_n, _, _, _, _, _⟩ := P_step_F_dvd_props hq hp hn1 hdvd_n
      have hqn : q_r * (n / q_r) = n := Nat.mul_div_cancel' hq_dvd_n
      have h1 : 10 * ((2 * p_r + q_r) * (n / q_r) * F.card : ℝ) ≤ (s : ℝ) * (n : ℝ) := by
        have hqn_r : (q_r : ℝ) * ((n / q_r : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hqn
        have hmul := mul_le_mul_of_nonneg_right hs_big (by positivity : (0 : ℝ) ≤ (n : ℝ))
        have hrew : 10 * (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * (F.card : ℝ) * (n : ℝ) =
            10 * ((2 * p_r + q_r) * (n / q_r) * F.card : ℝ) := by
          push_cast; field_simp [hq_rpos.ne']
        linarith
      have hnat : 10 * ((2 * p_r + q_r) * (n / q_r) * F.card) ≤ s * n := by exact_mod_cast h1
      nlinarith
    rw [r_ntheta_eq_tsum_shift hF hq hp hn1 hdvd_n hdeg_n hθ]
    congr 1; ext k
    have harg : (k : ℝ) + ((p_r * (n / q_r) : ℕ) : ℝ) + (θ : ℝ) =
        ((k : ℝ) + (θ : ℝ)) + ((p_r * (n / q_r) : ℕ) : ℝ) := by ring
    rw [harg]
    exact R_real_shift_eq_Rhat_fun hF hq hp hn1 hdvd_n ((k : ℝ) + (θ : ℝ))
  set W_sum : ℝ := ((∑ b ∈ Ψ, w b * (b : ℤ) : ℤ) : ℝ)
  have hW_ne : W_sum ≠ 0 := by dsimp only [W_sum]; exact_mod_cast hw_one_ne
  have hratio_tilde : Filter.Tendsto
      (fun m : ℕ => r_tilde m / r_ntheta F q_r p_r s ((m + 1) * P) 1)
      Filter.atTop (nhds W_sum) := by
    have hrew : ∀ m : ℕ, r_tilde m / r_ntheta F q_r p_r s ((m + 1) * P) 1 =
        ∑ b ∈ Ψ, (w b : ℝ) * ∑ k ∈ Finset.Icc 1 b,
          ((r_ntheta F q_r p_r s ((m + 1) * P) 1 /
            r_ntheta F q_r p_r s ((m + 1) * P) ((k : ℚ) / (b : ℚ)))⁻¹) := by
      intro m
      dsimp only [r_tilde]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => by rw [inv_div])
    simp_rw [hrew]
    have hW_eq : W_sum = ∑ b ∈ Ψ, (w b : ℝ) * ∑ _k ∈ Finset.Icc 1 b, (1 : ℝ) := by
      dsimp only [W_sum]
      push_cast
      refine Finset.sum_congr rfl (fun b _ => by simp)
    rw [hW_eq]
    refine tendsto_finset_sum_real (fun b hb => ?_)
    refine Filter.Tendsto.const_mul _ (tendsto_finset_sum_real (fun k hk => ?_))
    have ht := hratio_tend ((k : ℚ) / (b : ℚ)) (hΨ_div b hb k hk)
    have hcongr : Filter.Tendsto
        (fun m : ℕ => r_ntheta F q_r p_r s ((m + 1) * P) 1 /
          r_ntheta F q_r p_r s ((m + 1) * P) ((k : ℚ) / (b : ℚ)))
        Filter.atTop (nhds 1) := by
      refine ht.congr (fun m => ?_)
      rw [hr_eq_Rhat m 1 hF.one_mem, hr_eq_Rhat m _ (hΨ_div b hb k hk)]
      simp
    simpa using hcongr.inv₀ one_ne_zero
  -- Limit of log(d_{n+1}^(s+1)) / n -> s + 1 via Nat.tendsto_log_lcmUpto_div_atTop!
  have hlcm_tend : Filter.Tendsto
      (fun m : ℕ => Real.log ((Nat.lcmUpto ((m + 1) * P + 1) : ℝ) ^ (s + 1)) / (((m + 1) * P : ℕ) : ℝ))
      Filter.atTop (nhds ((s + 1 : ℕ) : ℝ)) := by
    have h1 := Nat.tendsto_log_lcmUpto_div_atTop.comp
      (Filter.tendsto_atTop_mono (fun m => Nat.le_succ ((m + 1) * P))
        (Filter.tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right (m + 1) hP_pos)
          (Filter.tendsto_add_atTop_nat 1)))
    have hratio1 : Filter.Tendsto
        (fun m : ℕ => (((m + 1) * P + 1 : ℕ) : ℝ) / (((m + 1) * P : ℕ) : ℝ))
        Filter.atTop (nhds 1) := by
      have hev : ∀ m : ℕ, (((m + 1) * P + 1 : ℕ) : ℝ) / (((m + 1) * P : ℕ) : ℝ) =
          1 + ((((m + 1) * P : ℕ) : ℝ))⁻¹ := by
        intro m
        have hpos : (0 : ℝ) < (((m + 1) * P : ℕ) : ℝ) := by exact_mod_cast (show 0 < (m + 1) * P by nlinarith)
        push_cast; field_simp [hpos.ne']
      simp_rw [hev]
      have hinf : Filter.Tendsto (fun m : ℕ => (((m + 1) * P : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right (m + 1) hP_pos)
            (Filter.tendsto_add_atTop_nat 1))
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hinf)
    have hmul := (h1.mul hratio1).const_mul ((s + 1 : ℕ) : ℝ)
    rw [mul_one, mul_one] at hmul
    refine hmul.congr (fun m => ?_)
    dsimp only [Function.comp_def]
    have hne : (((m + 1) * P + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Real.log_pow]
    field_simp [hne]
  -- Combine with hlog_tend: log(A_den * d_{n+1}^(s+1) * |r_tilde m|) / n -> (s + 1) + log g(x0) < 0!
  set g0 := gFun A1A2 (q_r : ℝ) w_r r F.card s x0
  have hg0_pos : 0 < g0 := gFun_pos hA1A2_pos hq_rpos (by positivity) (by positivity) hx0_pos F.card s
  have hlog_neg : ((s + 1 : ℕ) : ℝ) + Real.log g0 < 0 := by
    have h := Real.log_lt_log hg0_pos hg0_lt
    rw [Real.log_exp] at h
    linarith
  have hlog_abs_tend : Filter.Tendsto
      (fun m : ℕ => Real.log ((A_den : ℝ) * (Nat.lcmUpto ((m + 1) * P + 1) : ℝ) ^ (s + 1) * |r_tilde m|) /
        (((m + 1) * P : ℕ) : ℝ))
      Filter.atTop (nhds (((s + 1 : ℕ) : ℝ) + Real.log g0)) := by
    have hconst_tend : Filter.Tendsto
        (fun m : ℕ => Real.log ((A_den : ℝ) * |r_tilde m / r_ntheta F q_r p_r s ((m + 1) * P) 1|) /
          (((m + 1) * P : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have harg : Filter.Tendsto
          (fun m : ℕ => (A_den : ℝ) * |r_tilde m / r_ntheta F q_r p_r s ((m + 1) * P) 1|)
          Filter.atTop (nhds ((A_den : ℝ) * |W_sum|)) :=
        (hratio_tilde.abs).const_mul (A_den : ℝ)
      have hlog_arg : Filter.Tendsto
          (fun m : ℕ => Real.log ((A_den : ℝ) * |r_tilde m / r_ntheta F q_r p_r s ((m + 1) * P) 1|))
          Filter.atTop (nhds (Real.log ((A_den : ℝ) * |W_sum|))) :=
        (Real.continuousAt_log (mul_pos (by exact_mod_cast hA_den_pos) (abs_pos.mpr hW_ne)).ne').tendsto.comp harg
      have hinf : Filter.Tendsto (fun m : ℕ => (((m + 1) * P : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right (m + 1) hP_pos)
            (Filter.tendsto_add_atTop_nat 1))
      exact hlog_arg.div_atTop hinf
    have hlog_r1 : Filter.Tendsto
        (fun m : ℕ => Real.log (r_ntheta F q_r p_r s ((m + 1) * P) 1) / (((m + 1) * P : ℕ) : ℝ))
        Filter.atTop (nhds (Real.log g0)) := by
      rw [show g0 = gFun A1A2 (q_r : ℝ) w_r r F.card s x0' by dsimp only [g0]; rw [hx0_eq_u, hx0'_eq_u]]
      refine hlog_tend.congr (fun m => ?_)
      rw [hr_eq_Rhat m 1 hF.one_mem]; simp
    have hsum := (hconst_tend.add hlcm_tend).add hlog_r1
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hratio_tilde.eventually (mem_nhds_iff.mpr
        ⟨{y | |W_sum| / 2 < |y|}, fun y hy => hy,
          isOpen_lt continuous_const continuous_abs, by simp [abs_pos.mpr hW_ne]⟩)] with m hm
    have hr1_pos : 0 < r_ntheta F q_r p_r s ((m + 1) * P) 1 := by
      rw [hr_eq_Rhat m 1 hF.one_mem]; simpa using hsum_pos m 1 hF.one_mem
    have hrat_pos : 0 < |r_tilde m / r_ntheta F q_r p_r s ((m + 1) * P) 1| :=
      lt_trans (by positivity) hm
    have hprod_eq : (A_den : ℝ) * (Nat.lcmUpto ((m + 1) * P + 1) : ℝ) ^ (s + 1) * |r_tilde m| =
        ((A_den : ℝ) * |r_tilde m / r_ntheta F q_r p_r s ((m + 1) * P) 1|) *
        ((Nat.lcmUpto ((m + 1) * P + 1) : ℝ) ^ (s + 1)) *
        r_ntheta F q_r p_r s ((m + 1) * P) 1 := by
      rw [abs_div, abs_of_pos hr1_pos]
      field_simp [hr1_pos.ne']
    have hA_den_rpos : (0 : ℝ) < (A_den : ℝ) := by exact_mod_cast hA_den_pos
    have hlcm_rpos : (0 : ℝ) < (Nat.lcmUpto ((m + 1) * P + 1) : ℝ) ^ (s + 1) :=
      pow_pos (by exact_mod_cast Nat.lcmUpto_pos _) _
    rw [hprod_eq, Real.log_mul (mul_pos (mul_pos hA_den_rpos hrat_pos) hlcm_rpos).ne' hr1_pos.ne',
      Real.log_mul (mul_pos hA_den_rpos hrat_pos).ne' hlcm_rpos.ne']
    ring
  -- Contradiction: for large m, integer |z| satisfies 0 < |z| < 1!
  have hev_lt0 := hlog_abs_tend.eventually (gt_mem_nhds hlog_neg)
  have hev_pos := hratio_tilde.eventually (mem_nhds_iff.mpr
    ⟨{y | |W_sum| / 2 < |y|}, fun y hy => hy,
      isOpen_lt continuous_const continuous_abs, by simp [abs_pos.mpr hW_ne]⟩)
  obtain ⟨m, hm_lt0, hm_pos⟩ := (hev_lt0.and hev_pos).exists
  have hr1_pos : 0 < r_ntheta F q_r p_r s ((m + 1) * P) 1 := by
    rw [hr_eq_Rhat m 1 hF.one_mem]; simpa using hsum_pos m 1 hF.one_mem
  have hrt_ne : r_tilde m ≠ 0 := by
    intro h0; rw [h0, zero_div, abs_zero] at hm_pos; linarith [abs_pos.mpr hW_ne]
  have hval_pos : 0 < (A_den : ℝ) * (Nat.lcmUpto ((m + 1) * P + 1) : ℝ) ^ (s + 1) * |r_tilde m| :=
    mul_pos (mul_pos (by exact_mod_cast hA_den_pos) (pow_pos (by exact_mod_cast Nat.lcmUpto_pos _) _))
      (abs_pos.mpr hrt_ne)
  have hval_lt1 : (A_den : ℝ) * (Nat.lcmUpto ((m + 1) * P + 1) : ℝ) ^ (s + 1) * |r_tilde m| < 1 := by
    have hn_pos : (0 : ℝ) < (((m + 1) * P : ℕ) : ℝ) := by exact_mod_cast (show 0 < (m + 1) * P by nlinarith)
    have hlog_neg' : Real.log ((A_den : ℝ) * (Nat.lcmUpto ((m + 1) * P + 1) : ℝ) ^ (s + 1) * |r_tilde m|) < 0 := by
      exact (div_neg_iff.mp hm_lt0).resolve_left (fun h => not_lt_of_ge hn_pos.le h.2) |>.1
    exact (Real.log_neg_iff hval_pos).mp hlog_neg'
  obtain ⟨z, hz⟩ := hr_tilde_int m
  have habs_z : ((|z| : ℤ) : ℝ) = (A_den : ℝ) * (Nat.lcmUpto ((m + 1) * P + 1) : ℝ) ^ (s + 1) * |r_tilde m| := by
    rw [Int.cast_abs, ← hz, abs_mul, abs_mul, abs_of_pos (by exact_mod_cast hA_den_pos),
      abs_of_pos (pow_pos (by exact_mod_cast Nat.lcmUpto_pos _) _)]
  have hz_pos : (0 : ℤ) < |z| := by exact_mod_cast (habs_z.symm ▸ hval_pos)
  have hz_lt1 : |z| < (1 : ℤ) := by exact_mod_cast (habs_z.symm ▸ hval_lt1)
  omega

/- Optimal parameter identity and proof of Audit.A1638.claim_1 -/

lemma r0_opt_identity :
    let r0 := (Real.sqrt (4 * (Real.exp 1) ^ 2 + 1) - 1) / 2
    1 < r0 ∧ r0 < Real.exp 1 ∧ 0 < 1 - Real.log r0 ∧
    ((r0 + 1) * Real.log (r0 + 1) - r0 * Real.log r0 - 1) / (2 * r0 + 1) = 1 - Real.log r0 := by
  dsimp only
  set r0 := (Real.sqrt (4 * (Real.exp 1) ^ 2 + 1) - 1) / 2
  have he_gt2 : 2 < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hsq : Real.sqrt (4 * (Real.exp 1) ^ 2 + 1) ^ 2 = 4 * (Real.exp 1) ^ 2 + 1 :=
    Real.sq_sqrt (by positivity)
  have hgt3 : 3 < Real.sqrt (4 * (Real.exp 1) ^ 2 + 1) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hr0_gt1 : 1 < r0 := by dsimp only [r0]; linarith
  have hr0_lt_e : r0 < Real.exp 1 := by
    have hlt : Real.sqrt (4 * (Real.exp 1) ^ 2 + 1) < 2 * Real.exp 1 + 1 := by
      rw [Real.sqrt_lt' (by positivity)]; nlinarith
    dsimp only [r0]; linarith
  have h1_sub_pos : 0 < 1 - Real.log r0 := by
    have hlog := Real.log_lt_log (by linarith) hr0_lt_e
    rw [Real.log_exp] at hlog
    linarith
  have hprod : r0 * (r0 + 1) = (Real.exp 1) ^ 2 := by
    dsimp only [r0]
    nlinarith [hsq]
  have hlog_sum : Real.log r0 + Real.log (r0 + 1) = 2 := by
    rw [← Real.log_mul (by linarith) (by linarith), hprod, Real.log_pow, Real.log_exp]
    norm_num
  refine ⟨hr0_gt1, hr0_lt_e, h1_sub_pos, ?_⟩
  have h2r1 : 2 * r0 + 1 ≠ 0 := by linarith
  field_simp [h2r1]
  linear_combination (r0 + 1) * hlog_sum

lemma r_log_diff_antitone {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    r * Real.log (x + r) - (r + 1) * Real.log (x + r + 1) ≤
      r * Real.log r - (r + 1) * Real.log (r + 1) := by
  let ψ : ℝ → ℝ := fun t => r * Real.log (t + r) - (r + 1) * Real.log (t + r + 1)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt ψ (-(t / ((t + r) * (t + r + 1)))) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have h1 : HasDerivAt (fun u => Real.log (u + r)) ((t + r)⁻¹) t := by
      simpa using ((hasDerivAt_id t).add_const r).log (by linarith : t + r ≠ 0)
    have h2 : HasDerivAt (fun u => Real.log (u + r + 1)) ((t + r + 1)⁻¹) t := by
      simpa using (((hasDerivAt_id t).add_const r).add_const 1).log (by linarith : t + r + 1 ≠ 0)
    refine ((h1.const_mul r).sub (h2.const_mul (r + 1))).congr_deriv ?_
    field_simp [(by linarith : t + r ≠ 0), (by linarith : t + r + 1 ≠ 0)]
    ring
  have hanti : AntitoneOn ψ (Set.Icc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      have ht0 : 0 ≤ t := ht'.1
      have hden : 0 < (t + r) * (t + r + 1) := mul_pos (by linarith) (by linarith)
      exact neg_nonpos.mpr (div_nonneg ht0 hden.le)
  have hle := hanti ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx.le
  simpa [ψ] using hle

lemma sqrt_div_sqrt_log_ge {M_rat x : ℝ} (hM : 0 < M_rat) (hx : 0 < x)
    (hlog_pos : 0 < Real.log x) (hx_ge : 4 * M_rat ^ 4 ≤ x) :
    M_rat ≤ Real.sqrt x / Real.sqrt (Real.log x) := by
  have hlog_le_2sqrt : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
    rw [Real.log_sqrt hx.le] at h1
    linarith only [h1]
  have hsqrt_ge : 2 * M_rat ^ 2 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) hx.le]
    have : (2 * M_rat ^ 2) ^ 2 = 4 * M_rat ^ 4 := by ring
    linarith only [this, hx_ge]
  have hmul : M_rat ^ 2 * Real.log x ≤ x := by
    have h1 : M_rat ^ 2 * Real.log x ≤ (Real.sqrt x / 2) * (2 * Real.sqrt x) :=
      mul_le_mul (by linarith only [hsqrt_ge]) hlog_le_2sqrt hlog_pos.le (by positivity)
    have h2 : (Real.sqrt x / 2) * (2 * Real.sqrt x) = x := by
      calc (Real.sqrt x / 2) * (2 * Real.sqrt x) = Real.sqrt x ^ 2 := by ring
        _ = x := Real.sq_sqrt hx.le
    linarith only [h1, h2]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
  have hsq_le : (M_rat * Real.sqrt (Real.log x)) ^ 2 ≤ (Real.sqrt x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlog_pos.le, Real.sq_sqrt hx.le]
    exact hmul
  exact le_of_sq_le_sq hsq_le (Real.sqrt_nonneg x)

lemma solution_log_gFun_lt {c_param C_A2 x0 B gap δ_A1 C_lc C_qw C_err : ℝ} {q_r p_r s : ℕ}
    (hq_r1 : 1 ≤ q_r) (hp_r1 : 1 ≤ p_r) (hs10 : 10 ≤ s)
    (hc_param_pos : 0 < c_param) (hC_A2_pos : 0 < C_A2)
    (hx0_pos : 0 < x0) (hx0_le1 : x0 ≤ 1)
    (hgap_eq : gap = (((p_r : ℝ) / (q_r : ℝ) + 1) * Real.log ((p_r : ℝ) / (q_r : ℝ) + 1) -
      ((p_r : ℝ) / (q_r : ℝ)) * Real.log ((p_r : ℝ) / (q_r : ℝ)) - 1) -
      (cPhi / 4) * (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) * c_param ^ 2)
    (hgap_pos : 0 < gap)
    (hδ_eq : δ_A1 = gap / (2 * (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) * c_param ^ 2))
    (hClc_eq : C_lc = max 0 (Real.log c_param))
    (hCqw_eq : C_qw = max 0 (Real.log ((q_r : ℝ) * (1 + (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1)))))
    (hCerr_eq : C_err = (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) * (cPhi / 2 + δ_A1) * c_param ^ 2 * C_lc +
      (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) * C_A2 * c_param ^ 2 +
      (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) * c_param ^ 2 * C_qw)
    (hlog_ge2 : 2 ≤ Real.log (s : ℝ))
    (hB_eq : B = c_param * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)))
    (hB_ge2 : 2 ≤ B)
    (hF_card_le : ((fSetFin B).card : ℝ) ≤ B ^ 2)
    (hA1_b : (∑ b ∈ psiPos B, (Nat.totient b : ℝ) * Real.log (b : ℝ)) ≤
      (cPhi / 2 + δ_A1) * B ^ 2 * Real.log B)
    (hA2_b : (∑ b ∈ psiPos B, (Nat.totient b : ℝ) *
      ∑ p ∈ b.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤ C_A2 * B ^ 2)
    (hL_err : 2 * (C_err + 1) / gap ≤ Real.log (s : ℝ)) :
    gFun (A1_F_real (fSetFin B) q_r p_r * A2_F_real (fSetFin B) q_r p_r)
      (q_r : ℝ) (2 * ((p_r : ℝ) / (q_r : ℝ)) + 1) ((p_r : ℝ) / (q_r : ℝ))
      (fSetFin B).card s x0 < Real.exp (-((s + 1 : ℕ) : ℝ)) := by
  set r : ℝ := (p_r : ℝ) / (q_r : ℝ)
  set w_r : ℝ := 2 * r + 1
  set A1A2 : ℝ := A1_F_real (fSetFin B) q_r p_r * A2_F_real (fSetFin B) q_r p_r
  have hcPhi_pos : 0 < cPhi := cPhi_pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hlog_pos : 0 < Real.log (s : ℝ) := by linarith only [hlog_ge2]
  have hB_pos : 0 < B := by linarith only [hB_ge2]
  have hq_rpos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq_r1
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hp_r1) hq_rpos
  have hw_r_pos : 0 < w_r := by dsimp only [w_r]; linarith only [hr_pos]
  have hw_r_eq : ((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ) = w_r := by
    dsimp only [w_r, r]; push_cast; field_simp [hq_rpos.ne']
  have hδ_A1_pos : 0 < δ_A1 := by rw [hδ_eq]; positivity
  have hA1A2_pos : 0 < A1A2 := mul_pos (A1_F_real_pos _ _ _) (A2_F_real_pos _ _ _)
  have hB_sq_eq : B ^ 2 = c_param ^ 2 * (s : ℝ) / Real.log (s : ℝ) := by
    rw [hB_eq, div_pow, mul_pow, Real.sq_sqrt hs_pos.le, Real.sq_sqrt hlog_pos.le]
  have hg_pos : 0 < gFun A1A2 (q_r : ℝ) w_r r (fSetFin B).card s x0 :=
    gFun_pos hA1A2_pos hq_rpos hw_r_pos hr_pos hx0_pos _ _
  rw [← Real.log_lt_iff_lt_exp hg_pos]
  have hlog_g : Real.log (gFun A1A2 (q_r : ℝ) w_r r (fSetFin B).card s x0) =
      Real.log (A1_F_real (fSetFin B) q_r p_r) + Real.log (A2_F_real (fSetFin B) q_r p_r) +
      w_r * ((fSetFin B).card : ℝ) * Real.log ((q_r : ℝ) * (x0 + w_r)) +
      ((s + 1 : ℕ) : ℝ) * (r * Real.log (x0 + r) - (r + 1) * Real.log (x0 + r + 1)) := by
    unfold gFun
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hA1A2_pos.ne' (by positivity),
      show Real.log A1A2 = Real.log (A1_F_real (fSetFin B) q_r p_r) + Real.log (A2_F_real (fSetFin B) q_r p_r) from
        Real.log_mul (A1_F_real_pos _ _ _).ne' (A2_F_real_pos _ _ _).ne',
      Real.log_rpow (by positivity),
      Real.log_pow,
      Real.log_div (by positivity) (by positivity),
      Real.log_rpow (by positivity),
      Real.log_rpow (by positivity)]
  have hlogB_le : Real.log B ≤ C_lc + Real.log (s : ℝ) / 2 := by
    rw [hB_eq, Real.log_div (by positivity) (Real.sqrt_pos.mpr hlog_pos).ne',
      Real.log_mul hc_param_pos.ne' (Real.sqrt_pos.mpr hs_pos).ne',
      Real.log_sqrt hs_pos.le, Real.log_sqrt hlog_pos.le]
    have hloglog_nn : 0 ≤ Real.log (Real.log (s : ℝ)) := Real.log_nonneg (by linarith only [hlog_ge2])
    have hlc : Real.log c_param ≤ C_lc := by rw [hClc_eq]; exact le_max_right _ _
    linarith only [hloglog_nn, hlc]
  have hB2_logB_le : B ^ 2 * Real.log B ≤
      ((s + 1 : ℕ) : ℝ) * (c_param ^ 2 / 2 + c_param ^ 2 * C_lc / Real.log (s : ℝ)) := by
    have h1 : B ^ 2 * Real.log B ≤ B ^ 2 * (C_lc + Real.log (s : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hlogB_le (sq_nonneg B)
    have h2 : B ^ 2 * (C_lc + Real.log (s : ℝ) / 2) =
        (s : ℝ) * (c_param ^ 2 / 2 + c_param ^ 2 * C_lc / Real.log (s : ℝ)) := by
      rw [hB_sq_eq]; field_simp [hlog_pos.ne']; ring
    have h3 : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hnn : 0 ≤ c_param ^ 2 / 2 + c_param ^ 2 * C_lc / Real.log (s : ℝ) := by
      have : 0 ≤ C_lc := by rw [hClc_eq]; exact le_max_left _ _
      positivity
    have h4 := mul_le_mul_of_nonneg_right h3 hnn
    linarith only [h1, h2, h4]
  have hA1_piece : Real.log (A1_F_real (fSetFin B) q_r p_r) ≤
      ((s + 1 : ℕ) : ℝ) * ((cPhi / 4) * w_r * c_param ^ 2 + gap / 4 +
        w_r * (cPhi / 2 + δ_A1) * c_param ^ 2 * C_lc / Real.log (s : ℝ)) := by
    rw [log_A1_F_real_fSetFin B hB_pos.le hq_r1, hw_r_eq]
    have h1 := mul_le_mul_of_nonneg_left hA1_b hw_r_pos.le
    have h2 : w_r * ((cPhi / 2 + δ_A1) * B ^ 2 * Real.log B) =
        (w_r * (cPhi / 2 + δ_A1)) * (B ^ 2 * Real.log B) := by ring
    have h3 := mul_le_mul_of_nonneg_left hB2_logB_le (show 0 ≤ w_r * (cPhi / 2 + δ_A1) by positivity)
    have hδ_cancel : w_r * δ_A1 * (c_param ^ 2 / 2) = gap / 4 := by
      rw [hδ_eq]; field_simp [hw_r_pos.ne', hc_param_pos.ne']; ring
    have h4 : w_r * (cPhi / 2 + δ_A1) * (((s + 1 : ℕ) : ℝ) * (c_param ^ 2 / 2 + c_param ^ 2 * C_lc / Real.log (s : ℝ))) =
        ((s + 1 : ℕ) : ℝ) * ((cPhi / 4) * w_r * c_param ^ 2 + w_r * δ_A1 * (c_param ^ 2 / 2) +
          w_r * (cPhi / 2 + δ_A1) * c_param ^ 2 * C_lc / Real.log (s : ℝ)) := by ring
    rw [hδ_cancel] at h4
    linarith only [h1, h2, h3, h4]
  have hA2_piece : Real.log (A2_F_real (fSetFin B) q_r p_r) ≤
      ((s + 1 : ℕ) : ℝ) * (w_r * C_A2 * c_param ^ 2 / Real.log (s : ℝ)) := by
    rw [log_A2_F_real_fSetFin B hB_pos.le hq_r1, hw_r_eq]
    have h1 := mul_le_mul_of_nonneg_left hA2_b hw_r_pos.le
    have h2 : w_r * (C_A2 * B ^ 2) = (s : ℝ) * (w_r * C_A2 * c_param ^ 2 / Real.log (s : ℝ)) := by
      rw [hB_sq_eq]; ring
    have h3 : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ w_r * C_A2 * c_param ^ 2 / Real.log (s : ℝ) by positivity)
    linarith only [h1, h2, h4]
  have hqw_piece : w_r * ((fSetFin B).card : ℝ) * Real.log ((q_r : ℝ) * (x0 + w_r)) ≤
      ((s + 1 : ℕ) : ℝ) * (w_r * c_param ^ 2 * C_qw / Real.log (s : ℝ)) := by
    have hlog_qw : Real.log ((q_r : ℝ) * (x0 + w_r)) ≤ C_qw := by
      rw [hCqw_eq]
      exact le_trans (Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith only [hx0_le1]) hq_rpos.le)) (le_max_right _ _)
    have hCqw_nn : 0 ≤ C_qw := by rw [hCqw_eq]; exact le_max_left _ _
    have h1 : w_r * ((fSetFin B).card : ℝ) * Real.log ((q_r : ℝ) * (x0 + w_r)) ≤
        w_r * ((fSetFin B).card : ℝ) * C_qw :=
      mul_le_mul_of_nonneg_left hlog_qw (by positivity)
    have h2 : w_r * ((fSetFin B).card : ℝ) * C_qw ≤ w_r * B ^ 2 * C_qw :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF_card_le hw_r_pos.le) hCqw_nn
    have h3 : w_r * B ^ 2 * C_qw = (s : ℝ) * (w_r * c_param ^ 2 * C_qw / Real.log (s : ℝ)) := by
      rw [hB_sq_eq]; ring
    have h4 : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ w_r * c_param ^ 2 * C_qw / Real.log (s : ℝ) by positivity)
    linarith only [h1, h2, h3, h5]
  have hmain_piece : ((s + 1 : ℕ) : ℝ) * (r * Real.log (x0 + r) - (r + 1) * Real.log (x0 + r + 1)) ≤
      ((s + 1 : ℕ) : ℝ) * (r * Real.log r - (r + 1) * Real.log (r + 1)) :=
    mul_le_mul_of_nonneg_left (r_log_diff_antitone hr_pos hx0_pos) (by positivity)
  have herr_lt : C_err / Real.log (s : ℝ) < gap / 2 := by
    rw [div_lt_iff₀ hlog_pos]
    have h1 : 2 * (C_err + 1) ≤ Real.log (s : ℝ) * gap := (div_le_iff₀ hgap_pos).mp hL_err
    rw [mul_comm] at h1
    linarith only [h1]
  have hcoef_lt : (cPhi / 4) * w_r * c_param ^ 2 + gap / 4 + C_err / Real.log (s : ℝ) +
      (r * Real.log r - (r + 1) * Real.log (r + 1)) < -1 := by
    have hgap_def : (cPhi / 4) * w_r * c_param ^ 2 + (r * Real.log r - (r + 1) * Real.log (r + 1)) =
        -1 - gap := by rw [hgap_eq]; ring
    linarith only [hgap_def, herr_lt, hgap_pos]
  have hdist_eq :
      ((s + 1 : ℕ) : ℝ) * ((cPhi / 4) * w_r * c_param ^ 2 + gap / 4 +
        w_r * (cPhi / 2 + δ_A1) * c_param ^ 2 * C_lc / Real.log (s : ℝ)) +
      ((s + 1 : ℕ) : ℝ) * (w_r * C_A2 * c_param ^ 2 / Real.log (s : ℝ)) +
      ((s + 1 : ℕ) : ℝ) * (w_r * c_param ^ 2 * C_qw / Real.log (s : ℝ)) +
      ((s + 1 : ℕ) : ℝ) * (r * Real.log r - (r + 1) * Real.log (r + 1)) =
      ((s + 1 : ℕ) : ℝ) * ((cPhi / 4) * w_r * c_param ^ 2 + gap / 4 + C_err / Real.log (s : ℝ) +
        (r * Real.log r - (r + 1) * Real.log (r + 1))) := by
    rw [hCerr_eq]; ring
  have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hlt_mul := mul_lt_mul_of_pos_left hcoef_lt hs1_pos
  linarith only [hlog_g, hA1_piece, hA2_piece, hqw_piece, hmain_piece, hdist_eq, hlt_mul]

theorem solution : Audit.A1638.claim_1 := by
  classical
  intro ε hε
  set r0 := (Real.sqrt (4 * (Real.exp 1) ^ 2 + 1) - 1) / 2
  have ⟨hr0_gt1, hr0_lt_e, h1_sub_pos, hr0_id⟩ := r0_opt_identity
  set c0 := Real.sqrt (4 * cPhi * (1 - Real.log r0))
  have hc0_eq : Real.sqrt (4 * (∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹) *
      (∑' m : ℕ, (((m : ℝ) + 1) ^ 3)⁻¹) /
      (∑' m : ℕ, (((m : ℝ) + 1) ^ 6)⁻¹) *
      (1 - Real.log r0)) = c0 := by
    dsimp only [c0, cPhi, zetaVal]; congr 1; ring
  rw [hc0_eq]
  by_cases htriv : c0 - ε ≤ 0
  · refine ⟨3, fun s hs _ => ?_⟩
    have hlog_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ s))
    have hdiv_le : (c0 - ε) * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg htriv (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    exact le_trans hdiv_le (Nat.cast_nonneg _)
  · push Not at htriv
    have hc0_pos : 0 < c0 := by linarith
    have hcPhi_pos : 0 < cPhi := cPhi_pos
    set δ := min (ε / 4) (c0 / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hc0_sub_pos : 0 < c0 - δ := by have : δ ≤ c0 / 4 := min_le_right _ _; linarith
    set c_param := (c0 - δ) / cPhi
    have hc_param_pos : 0 < c_param := div_pos hc0_sub_pos hcPhi_pos
    -- Choose rational r = p_r / q_r > 1 close to r0 so (cPhi / 4) * (2r + 1) * c_param^2 < (r+1)log(r+1) - r log r - 1
    let φ : ℝ → ℝ := fun x => ((x + 1) * Real.log (x + 1) - x * Real.log x - 1) / (2 * x + 1)
    have hφ_r0 : φ r0 = 1 - Real.log r0 := hr0_id
    have htarget_lt : c_param ^ 2 < (4 / cPhi) * φ r0 := by
      rw [hφ_r0]
      have hsq : c0 ^ 2 = 4 * cPhi * (1 - Real.log r0) :=
        Real.sq_sqrt (by positivity)
      have hlt_sq : (c0 - δ) ^ 2 < c0 ^ 2 := by nlinarith
      dsimp only [c_param]
      rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hcPhi_pos)]
      have hrew : 4 / cPhi * (1 - Real.log r0) * cPhi ^ 2 = 4 * cPhi * (1 - Real.log r0) := by
        field_simp [hcPhi_pos.ne']
      linarith
    have hφ_cont : ContinuousAt φ r0 := by
      have hr0_gt1' : 1 < r0 := hr0_gt1
      dsimp only [φ]
      have hden_cont : ContinuousAt (fun x : ℝ => 2 * x + 1) r0 :=
        (continuousAt_const.mul continuousAt_id).add continuousAt_const
      have hadd1_cont : ContinuousAt (fun x : ℝ => x + 1) r0 :=
        continuousAt_id.add continuousAt_const
      have hlog1_cont : ContinuousAt (fun x : ℝ => Real.log (x + 1)) r0 :=
        ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => x + 1)
          (Real.continuousAt_log (by linarith : (0 : ℝ) < r0 + 1).ne') hadd1_cont
      have hlog0_cont : ContinuousAt (fun x : ℝ => Real.log x) r0 :=
        Real.continuousAt_log (by linarith : (0 : ℝ) < r0).ne'
      refine ContinuousAt.div ?_ hden_cont (by linarith : (0 : ℝ) < 2 * r0 + 1).ne'
      exact ((hadd1_cont.mul hlog1_cont).sub (continuousAt_id.mul hlog0_cont)).sub continuousAt_const
    have hopen : ∀ᶠ x in nhds r0, c_param ^ 2 < (4 / cPhi) * φ x ∧ 1 < x :=
      ((hφ_cont.const_mul (4 / cPhi)).eventually (lt_mem_nhds htarget_lt)).and
        (eventually_gt_nhds hr0_gt1)
    obtain ⟨η_r, hη_r_pos, hη_r⟩ := Metric.eventually_nhds_iff.mp hopen
    obtain ⟨r_rat, hr_lo, hr_hi⟩ := exists_rat_btwn (show r0 < r0 + η_r / 2 by linarith)
    have hr_dist : dist (r_rat : ℝ) r0 < η_r := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    have ⟨hr_ineq, hr_gt1⟩ := hη_r hr_dist
    have hr_num_pos : 0 < r_rat.num := Rat.num_pos.mpr (by exact_mod_cast (by linarith : (0 : ℝ) < (r_rat : ℝ)))
    set p_r : ℕ := r_rat.num.toNat
    set q_r : ℕ := r_rat.den
    have hq_r1 : 1 ≤ q_r := r_rat.den_pos
    have hp_r1 : 1 ≤ p_r := by omega
    have hr_eq : ((p_r : ℝ) / (q_r : ℝ)) = (r_rat : ℝ) := by
      have hq : r_rat = (r_rat.num : ℚ) / (r_rat.den : ℚ) := (Rat.num_div_den r_rat).symm
      have hnum : (p_r : ℤ) = r_rat.num := Int.toNat_of_nonneg (le_of_lt hr_num_pos)
      have h1 : (r_rat : ℝ) = (r_rat.num : ℝ) / (r_rat.den : ℝ) := by exact_mod_cast hq
      rw [h1, ← hnum]; simp [q_r]
    set r : ℝ := (p_r : ℝ) / (q_r : ℝ)
    set w_r : ℝ := 2 * r + 1
    have hr_pos : 0 < r := by rw [hr_eq]; linarith
    have hw_r_pos : 0 < w_r := by positivity
    -- Translate hr_ineq into positive gap!
    have hgap_pos : 0 < ((r + 1) * Real.log (r + 1) - r * Real.log r - 1) -
        (cPhi / 4) * w_r * c_param ^ 2 := by
      rw [← hr_eq] at hr_ineq
      dsimp only [φ] at hr_ineq
      have h1 : cPhi * w_r * c_param ^ 2 < 4 * ((r + 1) * Real.log (r + 1) - r * Real.log r - 1) := by
        have hmul := mul_lt_mul_of_pos_left hr_ineq (mul_pos hcPhi_pos hw_r_pos)
        have hrhs : cPhi * w_r * (4 / cPhi * (((r + 1) * Real.log (r + 1) - r * Real.log r - 1) / w_r)) =
            4 * ((r + 1) * Real.log (r + 1) - r * Real.log r - 1) := by
          field_simp [hcPhi_pos.ne', hw_r_pos.ne']
        linarith
      linarith
    set gap := ((r + 1) * Real.log (r + 1) - r * Real.log r - 1) - (cPhi / 4) * w_r * c_param ^ 2
    -- Collect all asymptotic bounds from Stage 1
    set δ_A1 : ℝ := gap / (2 * w_r * c_param ^ 2)
    have hδ_A1_pos : 0 < δ_A1 := by positivity
    obtain ⟨B_A1, hB_A1_2, hA1_ub⟩ := log_A1_upper δ_A1 hδ_A1_pos
    obtain ⟨C_A2, hC_A2_pos, hA2_ub⟩ := log_A2_upper
    obtain ⟨B_F, hB_F_2, hF_sq⟩ := fSetFin_card_le_sq
    set δ_psi : ℝ := δ / c_param
    have hδ_psi_pos : 0 < δ_psi := by positivity
    obtain ⟨B_psi, hB_psi_1, hpsi_lb⟩ := psiPos_lower_eventually δ_psi hδ_psi_pos
    obtain ⟨C_psi, hC_psi_pos, hpsi_ub⟩ := psiPos_linear_bound
    -- Collect explicit thresholds for s
    set M_B : ℝ := max (max 2 B_A1) (max (max B_F B_psi) (2 * c_param / ε))
    have hM_B_pos : 0 < M_B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
      (le_trans (le_max_left _ _) (le_max_left _ _))
    set M_rat : ℝ := M_B / c_param
    have hM_rat_pos : 0 < M_rat := div_pos hM_B_pos hc_param_pos
    set C_lc : ℝ := max 0 (Real.log c_param)
    set C_qw : ℝ := max 0 (Real.log ((q_r : ℝ) * (1 + w_r)))
    set C_err : ℝ :=
      w_r * (cPhi / 2 + δ_A1) * c_param ^ 2 * C_lc +
      w_r * C_A2 * c_param ^ 2 +
      w_r * c_param ^ 2 * C_qw
    have hC_err_nn : 0 ≤ C_err := by
      have h1 : 0 ≤ C_lc := le_max_left _ _
      have h2 : 0 ≤ C_qw := le_max_left _ _
      dsimp only [C_err]; positivity
    set L_min : ℝ := max 2 (max (2 * (C_err + 1) / gap)
      (max (10 * w_r * c_param ^ 2) ((r * (r + 1) + w_r) * c_param ^ 2 + 1)))
    have hL_min_pos : 0 < L_min := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
    set S_psi : ℝ := (4 * C_psi * c_param + 4) ^ 2
    set N : ℕ := max 10 (max (Nat.ceil (4 * M_rat ^ 4))
      (max (Nat.ceil (Real.exp L_min)) (Nat.ceil S_psi)))
    refine ⟨N, fun s hs hs_odd => ?_⟩
    have hs10 : 10 ≤ s := le_trans (le_max_left _ _) hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hs_ge_M4 : 4 * M_rat ^ 4 ≤ (s : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs)))
    have hs_ge_expL : Real.exp L_min ≤ (s : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs))))
    have hs_ge_Spsi : S_psi ≤ (s : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs))))
    have hlog_ge_L : L_min ≤ Real.log (s : ℝ) := by
      calc L_min = Real.log (Real.exp L_min) := (Real.log_exp L_min).symm
        _ ≤ Real.log (s : ℝ) := Real.log_le_log (Real.exp_pos _) hs_ge_expL
    have hlog_ge2 : 2 ≤ Real.log (s : ℝ) := le_trans (le_max_left _ _) hlog_ge_L
    have hlog_pos : 0 < Real.log (s : ℝ) := by linarith
    -- Set B = c_param * sqrt(s) / sqrt(log s)
    set B : ℝ := c_param * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))
    have hsqrt_rat_ge : M_rat ≤ Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) :=
      sqrt_div_sqrt_log_ge hM_rat_pos hs_pos hlog_pos hs_ge_M4
    have hB_ge_M : M_B ≤ B := by
      dsimp only [B]
      rw [mul_div_assoc]
      have h := mul_le_mul_of_nonneg_left hsqrt_rat_ge hc_param_pos.le
      have hrew : c_param * M_rat = M_B := mul_div_cancel₀ _ hc_param_pos.ne'
      linarith
    have hB_ge2 : 2 ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB_ge_M
    have hB_ge_A1 : B_A1 ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB_ge_M
    have hB_ge_F : B_F ≤ B := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hB_ge_M
    have hB_ge_psi : B_psi ≤ B := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hB_ge_M
    have hB_ge_eps : 2 * c_param / ε ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB_ge_M
    have hB_pos : 0 < B := by linarith
    have hB_sq_eq : B ^ 2 = c_param ^ 2 * (s : ℝ) / Real.log (s : ℝ) := by
      dsimp only [B]
      rw [div_pow, mul_pow, Real.sq_sqrt hs_pos.le, Real.sq_sqrt hlog_pos.le]
    have hF_card_le : ((fSetFin B).card : ℝ) ≤ B ^ 2 := hF_sq B hB_ge_F
    -- Verify hypotheses of final_prop
    have hF_good : GoodZeroSet (fSetFin B) := goodZeroSet_fSetFin B (by linarith)
    have hΨ_pos : ∀ b ∈ psiPos B, 1 ≤ b := fun b hb => ((mem_psiPos_iff hB_pos.le).mp hb).1
    have hΨ_div : ∀ b ∈ psiPos B, ∀ k ∈ Finset.Icc 1 b, ((k : ℚ) / (b : ℚ)) ∈ fSetFin B := by
      intro b hb k hk
      have hk_Icc := Finset.mem_Icc.mp hk
      exact mem_fSetFin_of_div hB_pos.le hb hk_Icc.1 hk_Icc.2
    have hw_r_eq : ((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ) = w_r := by
      have hq_rpos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq_r1
      dsimp only [w_r, r]; push_cast; field_simp [hq_rpos.ne']
    have hs_big : 10 * (((2 * p_r + q_r : ℕ) : ℝ) / (q_r : ℝ)) * ((fSetFin B).card : ℝ) ≤ (s : ℝ) := by
      rw [hw_r_eq]
      have hL1 : 10 * w_r * c_param ^ 2 ≤ Real.log (s : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlog_ge_L
      calc 10 * w_r * ((fSetFin B).card : ℝ)
          ≤ 10 * w_r * B ^ 2 := mul_le_mul_of_nonneg_left hF_card_le (by positivity)
        _ = (10 * w_r * c_param ^ 2) * ((s : ℝ) / Real.log (s : ℝ)) := by rw [hB_sq_eq]; ring
        _ ≤ Real.log (s : ℝ) * ((s : ℝ) / Real.log (s : ℝ)) :=
            mul_le_mul_of_nonneg_right hL1 (by positivity)
        _ = (s : ℝ) := mul_div_cancel₀ _ hlog_pos.ne'
    have hΨ_card_le : (psiPos B).card ≤ ((Finset.Icc 3 s).filter Odd).card := by
      -- Lower bound on odd numbers in [3, s]: injection k -> 2*k + 3 from range ((s - 2) / 2)
      have hodd_lb : (s - 2) / 2 ≤ ((Finset.Icc 3 s).filter Odd).card := by
        have hinj : (Finset.range ((s - 2) / 2)).card ≤ ((Finset.Icc 3 s).filter Odd).card := by
          refine Finset.card_le_card_of_injOn (fun k => 2 * k + 3) ?_ ?_
          · intro k hk
            rw [Finset.mem_coe] at hk ⊢
            dsimp only
            have hlt := Finset.mem_range.mp hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k + 1, by omega⟩⟩
          · intro a _ b _ h; dsimp only at h; omega
        simpa using hinj
      have hpsi_le : ((psiPos B).card : ℝ) ≤ C_psi * B := hpsi_ub B hB_pos.le
      have hB_le_sqrt : B ≤ c_param * Real.sqrt (s : ℝ) := by
        dsimp only [B]
        have hsq_ge1 : 1 ≤ Real.sqrt (Real.log (s : ℝ)) := by
          rw [Real.le_sqrt zero_le_one hlog_pos.le]; linarith
        exact div_le_self (by positivity) hsq_ge1
      have hsqrt_le : 4 * C_psi * c_param + 4 ≤ Real.sqrt (s : ℝ) := by
        rw [Real.le_sqrt (by positivity) hs_pos.le]
        exact hs_ge_Spsi
      have hreal_le : ((psiPos B).card : ℝ) ≤ (((s - 2) / 2 : ℕ) : ℝ) := by
        have hdiv_ge : (s : ℝ) / 4 ≤ (((s - 2) / 2 : ℕ) : ℝ) := by
          have hnat : s ≤ 4 * ((s - 2) / 2) := by omega
          have hcast : (s : ℝ) ≤ 4 * (((s - 2) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith only [hcast]
        have h1 : C_psi * B ≤ C_psi * c_param * Real.sqrt (s : ℝ) := by
          have := mul_le_mul_of_nonneg_left hB_le_sqrt hC_psi_pos.le; linarith only [this]
        have h2 : C_psi * c_param * Real.sqrt (s : ℝ) ≤ (s : ℝ) / 4 := by
          have h1' : 4 * (C_psi * c_param) ≤ Real.sqrt (s : ℝ) := by linarith only [hsqrt_le]
          have hmul := mul_le_mul_of_nonneg_right h1' (Real.sqrt_nonneg (s : ℝ))
          rw [← sq, Real.sq_sqrt hs_pos.le] at hmul
          linarith only [hmul]
        linarith only [hpsi_le, h1, h2, hdiv_ge]
      exact le_trans (by exact_mod_cast hreal_le) hodd_lb
    -- Obtain x0 from prop_4_2_part1 and prove gFun ... x0 < exp(-(s + 1))
    set A1A2 := A1_F_real (fSetFin B) q_r p_r * A2_F_real (fSetFin B) q_r p_r
    have hA1A2_pos : 0 < A1A2 := mul_pos (A1_F_real_pos _ _ _) (A2_F_real_pos _ _ _)
    have hq_rpos : (0 : ℝ) < (q_r : ℝ) := by exact_mod_cast hq_r1
    have hF1 : 1 ≤ (fSetFin B).card := Finset.card_pos.mpr ⟨1, hF_good.one_mem⟩
    have hs_lt : w_r * ((fSetFin B).card : ℝ) < ((s + 1 : ℕ) : ℝ) := by
      rw [hw_r_eq] at hs_big
      have hpos_wf : 0 < w_r * ((fSetFin B).card : ℝ) := mul_pos hw_r_pos (by exact_mod_cast hF1)
      push_cast; linarith
    obtain ⟨x0, hx0_pos, hx0_lt, hfx0, _, _, _, _, _, _⟩ :=
      prop_4_2_part1 (A1A2 := A1A2) (q_r_real := (q_r : ℝ)) (w := w_r) (r := r)
        (Fcard := (fSetFin B).card) (s := s) hA1A2_pos hq_rpos hr_pos rfl hF1 hs_lt
    -- Show x0 <= 1
    have hx0_le1 : x0 ≤ 1 := by
      have hL2 : (r * (r + 1) + w_r) * c_param ^ 2 + 1 ≤ Real.log (s : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlog_ge_L
      have hB2_le : (r * (r + 1) + w_r) * B ^ 2 ≤ (s : ℝ) := by
        calc (r * (r + 1) + w_r) * B ^ 2
            = ((r * (r + 1) + w_r) * c_param ^ 2) * ((s : ℝ) / Real.log (s : ℝ)) := by rw [hB_sq_eq]; ring
          _ ≤ Real.log (s : ℝ) * ((s : ℝ) / Real.log (s : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (s : ℝ) := mul_div_cancel₀ _ hlog_pos.ne'
      have hnum_le : r * (r + 1) * ((fSetFin B).card : ℝ) ≤ ((s + 1 : ℕ) : ℝ) - w_r * ((fSetFin B).card : ℝ) := by
        have h1 : (r * (r + 1) + w_r) * ((fSetFin B).card : ℝ) ≤ (r * (r + 1) + w_r) * B ^ 2 :=
          mul_le_mul_of_nonneg_left hF_card_le (by positivity)
        push_cast; linarith
      have hdiv_le1 : r * (r + 1) * ((fSetFin B).card : ℝ) / (((s + 1 : ℕ) : ℝ) - w_r * ((fSetFin B).card : ℝ)) ≤ 1 :=
        (div_le_one (by linarith)).mpr hnum_le
      linarith
    -- Upper bound log(gFun ... x0) < -(s + 1)
    have hg0_lt : gFun A1A2 (q_r : ℝ) w_r r (fSetFin B).card s x0 < Real.exp (-((s + 1 : ℕ) : ℝ)) :=
      solution_log_gFun_lt hq_r1 hp_r1 hs10 hc_param_pos hC_A2_pos hx0_pos hx0_le1
        rfl hgap_pos rfl rfl rfl rfl hlog_ge2 rfl hB_ge2 hF_card_le
        (hA1_ub B hB_ge_A1) (hA2_ub B (by linarith only [hB_ge2]))
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_ge_L)
    -- Apply final_prop!
    have hΨ_ne : (psiPos B).Nonempty :=
      ⟨1, (mem_psiPos_iff hB_pos.le).mpr ⟨le_rfl, by simp only [Nat.totient_one, Nat.cast_one]; linarith only [hB_ge2]⟩⟩
    have hcard_ge := final_prop hF_good hΨ_pos hΨ_div hΨ_ne hq_r1 hp_r1 hs_odd (by omega : 3 ≤ s)
      hs_big hΨ_card_le hx0_pos hfx0 hg0_lt
    -- Bridge Finset card to Nat.card {i | 3 ≤ i ∧ i ≤ s ∧ Odd i ∧ Irrational ...}
    have hcard_eq : (Nat.card {i : ℕ | 3 ≤ i ∧ i ≤ s ∧ Odd i ∧
        Irrational (∑' m : ℕ, (((m : ℝ) + 1) ^ i)⁻¹)} : ℝ) =
        ((((Finset.Icc 3 s).filter Odd).filter (fun i => Irrational (zetaVal i))).card : ℝ) := by
      have hset : {i : ℕ | 3 ≤ i ∧ i ≤ s ∧ Odd i ∧
          Irrational (∑' m : ℕ, (((m : ℝ) + 1) ^ i)⁻¹)} =
          ((((Finset.Icc 3 s).filter Odd).filter (fun i => Irrational (zetaVal i)) : Finset ℕ) : Set ℕ) := by
        ext i
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩, h4⟩)
        · intro hi
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hi) with ⟨h123, h4⟩
          rcases Finset.mem_filter.mp h123 with ⟨h12, h3⟩
          rcases Finset.mem_Icc.mp h12 with ⟨h1, h2⟩
          exact ⟨h1, h2, h3, h4⟩
      rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcard_eq]
    -- Final chain: (c0 - ε) * sqrt(s) / sqrt(log s) <= |psiPos B| - 1 <= |IrrSet|
    have hpsi_ge : (cPhi - δ_psi) * B ≤ ((psiPos B).card : ℝ) := hpsi_lb B hB_ge_psi
    have hprod_eq : (cPhi - δ_psi) * B =
        (c0 - 2 * δ) * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) := by
      dsimp only [B, δ_psi, c_param]
      field_simp [hcPhi_pos.ne', hc0_sub_pos.ne']
      ring
    have hδ_le : δ ≤ ε / 4 := min_le_left _ _
    have h1_le : 1 ≤ (ε / 2) * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) := by
      have h1 : 2 / ε ≤ Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hB_ge_eps (inv_nonneg.mpr hc_param_pos.le)
        dsimp only [B] at hmul
        have hl : c_param⁻¹ * (2 * c_param / ε) = 2 / ε := by field_simp [hc_param_pos.ne']
        have hr : c_param⁻¹ * (c_param * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) =
            Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) := by field_simp [hc_param_pos.ne']
        linarith only [hmul, hl, hr]
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε / 2 by positivity)
      have hl : ε / 2 * (2 / ε) = 1 := by field_simp [hε.ne']
      have hr : ε / 2 * (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) =
          (ε / 2) * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) := by ring
      linarith only [hmul, hl, hr]
    have hcard_ge_r : ((psiPos B).card : ℝ) - 1 ≤
        ((((Finset.Icc 3 s).filter Odd).filter (fun i => Irrational (zetaVal i))).card : ℝ) := by
      have hnat : (psiPos B).card ≤
          (((Finset.Icc 3 s).filter Odd).filter (fun i => Irrational (zetaVal i))).card + 1 := by omega
      have hcast : ((psiPos B).card : ℝ) ≤
          ((((Finset.Icc 3 s).filter Odd).filter (fun i => Irrational (zetaVal i))).card : ℝ) + 1 := by
        exact_mod_cast hnat
      linarith only [hcast]
    have hrat_nn : 0 ≤ Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) := by positivity
    have hdiff : (c0 - ε) * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) +
        (ε / 2) * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) ≤
        (c0 - 2 * δ) * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) := by
      have h1 : ((c0 - ε) + ε / 2) * (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) ≤
          (c0 - 2 * δ) * (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ_le]) hrat_nn
      have h2 : ((c0 - ε) + ε / 2) * (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) =
          (c0 - ε) * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) +
          (ε / 2) * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) := by ring
      have h3 : (c0 - 2 * δ) * (Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) =
          (c0 - 2 * δ) * Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ)) := by ring
      linarith only [h1, h2, h3]
    linarith only [hdiff, h1_le, hprod_eq, hpsi_ge, hcard_ge_r]

end Sub.S6403
