import Mathlib
import Audit.A8798
import Audit.A8798s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9422

open scoped Classical

open Filter Finset


open Audit.A8798

set_option maxHeartbeats 1000000 in
/-- Euler factor. -/
noncomputable def efac (P : Set ℕ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ p ∈ P then 1 - 1 / (p : ℝ) else 1

set_option maxHeartbeats 1000000 in
/-- Prime reciprocal indicator. -/
noncomputable def recip (P : Set ℕ) (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ p ∈ P then 1 / (p : ℝ) else 0

set_option maxHeartbeats 1000000 in
lemma efac_mem (P : Set ℕ) (p : ℕ) : 0 ≤ efac P p ∧ efac P p ≤ 1 := by
  unfold efac
  split_ifs with h
  · have hp : (2 : ℝ) ≤ p := by exact_mod_cast h.1.two_le
    have h1p : (1 : ℝ) / p ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    exact ⟨sub_nonneg.mpr h1p, sub_le_self 1 (by positivity)⟩
  · exact ⟨zero_le_one, le_rfl⟩

set_option maxHeartbeats 1000000 in
lemma recip_nonneg (P : Set ℕ) (p : ℕ) : 0 ≤ recip P p := by
  unfold recip; split_ifs <;> positivity

set_option maxHeartbeats 1000000 in
/-- The second version's truncated sum at `x` is `partial28 P ⌊x⌋₊`. -/
lemma partialSum_eq (P : Set ℕ) (x : ℝ) :
    (∑ n ∈ Finset.range (Nat.floor x + 1),
      if okP P n then ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) else 0)
      = partial28 P (Nat.floor x) := by
  classical
  unfold partial28
  rw [Finset.sum_range_succ', ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have h0 : (if okP P 0 then
      ((ArithmeticFunction.moebius 0 : ℤ) : ℝ) / ((0 : ℕ) : ℝ) else 0) = 0 := by simp
  rw [h0, add_zero]
  simp only [Order.succ_eq_add_one, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : okP P (d + 1)
  · simp [h, valP, add_comm]
  · simp [h, valP, add_comm]

set_option maxHeartbeats 1000000 in
lemma toLimit_iff_tendsto (u : ℕ → ℝ) (L : ℝ) :
    toLimit28 u L ↔ Filter.Tendsto u Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    exact ⟨M, fun n hn => by rw [Real.dist_eq]; exact hM n hn⟩
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    exact ⟨M, fun n hn => by have := hM n hn; rwa [Real.dist_eq] at this⟩

set_option maxHeartbeats 1000000 in
/-- Real cutoff versus natural cutoff for `partial28`. -/
lemma tendsto_partialSum_iff (P : Set ℕ) (L : ℝ) :
    Filter.Tendsto (fun x : ℝ => partial28 P (Nat.floor x)) Filter.atTop (nhds L)
      ↔ toLimit28 (partial28 P) L := by
  rw [toLimit_iff_tendsto, Metric.tendsto_atTop, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨X, hX⟩ := h ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt X
    refine ⟨M, fun n hn => ?_⟩
    have h1 := hX (n : ℝ) (le_trans hM.le (by exact_mod_cast hn))
    rwa [Nat.floor_natCast] at h1
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨(M : ℝ), fun x hx => hM (Nat.floor x) (Nat.le_floor hx)⟩

set_option maxHeartbeats 1000000 in
/-- `euler28` is the finite product of `efac` over `range (n+1)`. -/
lemma euler28_eq (P : Set ℕ) (n : ℕ) :
    euler28 P n = ∏ p ∈ Finset.range (n + 1), efac P p := by
  classical
  unfold euler28 primes28 efac
  rw [← Finset.prod_filter]
  apply Finset.prod_congr _ (fun p _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨by omega, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h3.1.pos, by omega⟩, h3⟩

set_option maxHeartbeats 1000000 in
/-- Product of Euler factors is at most one. -/
lemma efac_prod_le_one (P : Set ℕ) (s : Finset ℕ) :
    ∏ p ∈ s, efac P p ≤ 1 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h := efac_mem P a
    have hle := mul_le_mul_of_nonneg_left ih h.1
    rw [mul_one] at hle
    linarith [h.2]

set_option maxHeartbeats 1000000 in
/-- Partial products of factors in `[0,1]` have product `tprod`:
    monotone decreasing to its infimum, then squeeze finset products. -/
lemma hasProd_efac (P : Set ℕ) : HasProd (efac P) (∏' p, efac P p) := by
  classical
  set a : ℕ → ℝ := fun n => ∏ p ∈ Finset.range n, efac P p with ha
  have ha_nonneg : ∀ n, 0 ≤ a n :=
    fun n => Finset.prod_nonneg fun p _ => (efac_mem P p).1
  have ha_anti : Antitone a := by
    apply antitone_nat_of_succ_le
    intro n
    rw [ha]
    simp only [Finset.prod_range_succ]
    have h := efac_mem P n
    nlinarith [ha_nonneg n, h.1, h.2, mul_le_mul_of_nonneg_left h.2 (ha_nonneg n)]
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact ha_nonneg n⟩
  have hlim : Filter.Tendsto a Filter.atTop (nhds (iInf a)) :=
    tendsto_atTop_ciInf ha_anti hbdd
  have hprod : HasProd (efac P) (iInf a) := by
    rw [HasProd]
    show Filter.Tendsto _ Filter.atTop _
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨Finset.range N, fun s hs => ?_⟩
    -- hs : range N ⊆ s
    have hle_upper : ∏ p ∈ s, efac P p ≤ a N := by
      have hsplit := Finset.prod_sdiff hs (f := efac P)
      have hother : ∏ p ∈ s \ Finset.range N, efac P p ≤ 1 := efac_prod_le_one P _
      calc ∏ p ∈ s, efac P p
          = (∏ p ∈ s \ Finset.range N, efac P p) * a N := hsplit.symm
        _ ≤ 1 * a N := mul_le_mul_of_nonneg_right hother (ha_nonneg N)
        _ = a N := one_mul _
    have hge_lower : iInf a ≤ ∏ p ∈ s, efac P p := by
      obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
      have hsplit := Finset.prod_sdiff hM (f := efac P)
      have hother : ∏ p ∈ Finset.range M \ s, efac P p ≤ 1 := efac_prod_le_one P _
      have hs0 : 0 ≤ ∏ p ∈ s, efac P p :=
        Finset.prod_nonneg fun p _ => (efac_mem P p).1
      have h1 : a M ≤ ∏ p ∈ s, efac P p := by
        calc a M = (∏ p ∈ Finset.range M \ s, efac P p)
              * (∏ p ∈ s, efac P p) := hsplit.symm
          _ ≤ 1 * (∏ p ∈ s, efac P p) :=
            mul_le_mul_of_nonneg_right hother hs0
          _ = ∏ p ∈ s, efac P p := one_mul _
      exact le_trans (ciInf_le hbdd M) h1
    have hN' := hN N le_rfl
    rw [Real.dist_eq] at hN' ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr hge_lower)]
    have : a N - iInf a < ε := lt_of_abs_lt hN'
    linarith
  rwa [← hprod.tprod_eq] at hprod

set_option maxHeartbeats 1000000 in
lemma tendsto_euler28 (P : Set ℕ) :
    toLimit28 (euler28 P) (∏' p, efac P p) := by
  rw [toLimit_iff_tendsto]
  have h := (hasProd_efac P).tendsto_prod_nat
  have h2 := h.comp (Filter.tendsto_add_atTop_nat 1)
  refine h2.congr (fun n => ?_)
  exact (euler28_eq P n).symm

set_option maxHeartbeats 1000000 in
/-- Divergence of prime reciprocal sums versus non-summability. -/
lemma sum_recip_range (P : Set ℕ) (n : ℕ) :
    ∑ p ∈ Finset.range (n + 1), recip P p
      = ∑ p ∈ primes28 P n, (1 : ℝ) / p := by
  classical
  unfold primes28 recip
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun p _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨h1, h3⟩; exact ⟨⟨h3.1.pos, by omega⟩, h3⟩
  · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨by omega, h3⟩

set_option maxHeartbeats 1000000 in
lemma diverges_iff (P : Set ℕ) :
    diverges28 P ↔ ¬ Summable (recip P) := by
  constructor
  · intro hdiv hsum
    obtain ⟨n, hn⟩ := hdiv (∑' p, recip P p)
    rw [← sum_recip_range] at hn
    exact not_lt.mpr (hsum.sum_le_tsum (Finset.range (n + 1))
      (fun p _ => recip_nonneg P p)) hn
  · intro hns
    by_contra hdiv
    unfold diverges28 at hdiv
    push_neg at hdiv
    obtain ⟨B, hB⟩ := hdiv
    apply hns
    apply summable_of_sum_range_le (fun p => recip_nonneg P p)
    intro n
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have h0 := hB 0
      simp [primes28] at h0
      linarith [Finset.sum_nonneg (s := primes28 P 0)
        (fun p _ => by positivity : ∀ p ∈ primes28 P 0, (0:ℝ) ≤ 1 / p)]
    | succ m =>
      rw [sum_recip_range]
      exact hB m

set_option maxHeartbeats 1000000 in
/-- Replacing `P` by its prime part changes nothing on either side. -/
lemma primePart (P : Set ℕ) :
    (∀ p ∈ {p | Nat.Prime p ∧ p ∈ P}, Nat.Prime p)
    ∧ (∀ n, okP {p | Nat.Prime p ∧ p ∈ P} n ↔ okP P n)
    ∧ efac {p | Nat.Prime p ∧ p ∈ P} = efac P
    ∧ recip {p | Nat.Prime p ∧ p ∈ P} = recip P
    ∧ partial28 {p | Nat.Prime p ∧ p ∈ P} = partial28 P
    ∧ euler28 {p | Nat.Prime p ∧ p ∈ P} = euler28 P
    ∧ diverges28 {p | Nat.Prime p ∧ p ∈ P} = diverges28 P := by
  classical
  have hok : ∀ n, okP {p | Nat.Prime p ∧ p ∈ P} n ↔ okP P n := by
    intro n
    constructor
    · intro h p hp hd; exact (h p hp hd).2
    · intro h p hp hd; exact ⟨hp, h p hp hd⟩
  have hprimes : ∀ n, primes28 {p | Nat.Prime p ∧ p ∈ P} n = primes28 P n := by
    intro n
    ext p
    simp only [primes28, Finset.mem_filter, Finset.mem_Icc, Set.mem_setOf_eq]
    tauto
  refine ⟨fun p hp => hp.1, hok, ?_, ?_, ?_, ?_, ?_⟩
  · funext p; unfold efac; simp [and_assoc]
  · funext p; unfold recip; simp [and_assoc]
  · funext n
    unfold partial28 valP
    apply Finset.sum_congr rfl
    intro d _
    rw [hok d]
  · funext n; unfold euler28; rw [hprimes n]
  · unfold diverges28; simp_rw [hprimes]

set_option maxHeartbeats 1000000 in
theorem solution : Audit.A8798.claim_2 ↔ Audit.A8798s2.claim_1 := by
  classical
  constructor
  · intro h P _hP
    obtain ⟨⟨L, hE, hPart⟩, hZero⟩ := h P
    have hL : L = ∏' p, efac P p :=
      tendsto_nhds_unique ((toLimit_iff_tendsto _ _).mp hE)
        ((toLimit_iff_tendsto _ _).mp (tendsto_euler28 P))
    constructor
    · show Filter.Tendsto
          (fun x : ℝ => ∑ n ∈ Finset.range (Nat.floor x + 1),
            if okP P n then ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)
            else 0)
          Filter.atTop (nhds (∏' p, efac P p))
      have ht : Filter.Tendsto (fun x : ℝ => partial28 P (Nat.floor x))
          Filter.atTop (nhds (∏' p, efac P p)) := by
        rw [← hL]; exact (tendsto_partialSum_iff P L).mpr hPart
      exact ht.congr (fun x => (partialSum_eq P x).symm)
    · show (Filter.Tendsto
          (fun x : ℝ => ∑ n ∈ Finset.range (Nat.floor x + 1),
            if okP P n then ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)
            else 0)
          Filter.atTop (nhds 0)) ↔ ¬ Summable (recip P)
      have h1 : Filter.Tendsto (fun x : ℝ => partial28 P (Nat.floor x))
            Filter.atTop (nhds 0) ↔ ¬ Summable (recip P) := by
        rw [tendsto_partialSum_iff, hZero, diverges_iff]
      constructor
      · intro ht; exact h1.mp (ht.congr (fun x => partialSum_eq P x))
      · intro hn; exact (h1.mpr hn).congr (fun x => (partialSum_eq P x).symm)
  · intro h P
    obtain ⟨hPprime, -, hefac, hrecip, hpartial, -, -⟩ := primePart P
    obtain ⟨hTend, hZeroS⟩ := h {p | Nat.Prime p ∧ p ∈ P} hPprime
    have hTend' : Filter.Tendsto
        (fun x : ℝ => ∑ n ∈ Finset.range (Nat.floor x + 1),
          if okP {p | Nat.Prime p ∧ p ∈ P} n then
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) else 0)
        Filter.atTop (nhds (∏' p, efac {p | Nat.Prime p ∧ p ∈ P} p)) := hTend
    have hZeroS' : (Filter.Tendsto
        (fun x : ℝ => ∑ n ∈ Finset.range (Nat.floor x + 1),
          if okP {p | Nat.Prime p ∧ p ∈ P} n then
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) else 0)
        Filter.atTop (nhds 0)) ↔ ¬ Summable (recip {p | Nat.Prime p ∧ p ∈ P}) :=
      hZeroS
    refine ⟨⟨∏' p, efac P p, tendsto_euler28 P, ?_⟩, ?_⟩
    · have ht : Filter.Tendsto
          (fun x : ℝ => partial28 {p | Nat.Prime p ∧ p ∈ P} (Nat.floor x))
          Filter.atTop (nhds (∏' p, efac P p)) := by
        rw [← hefac]
        exact hTend'.congr (fun x => partialSum_eq _ x)
      rw [hpartial] at ht
      exact (tendsto_partialSum_iff P _).mp ht
    · have h1 : Filter.Tendsto
            (fun x : ℝ => partial28 {p | Nat.Prime p ∧ p ∈ P} (Nat.floor x))
            Filter.atTop (nhds 0) ↔ ¬ Summable (recip P) := by
        rw [← hrecip]
        constructor
        · intro ht
          exact hZeroS'.mp (ht.congr (fun x => (partialSum_eq _ x).symm))
        · intro hn
          exact (hZeroS'.mpr hn).congr (fun x => partialSum_eq _ x)
      rw [hpartial] at h1
      rw [diverges_iff, ← tendsto_partialSum_iff]
      exact h1

end Sub.S9422
