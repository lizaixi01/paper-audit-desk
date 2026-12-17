import Audit.A4255
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6206

open Audit.A4255
open scoped BigOperators

def ceNext (s a : Fin 2) : Fin 2 :=
  if s = 0 ∧ a = 0 then 0 else 1

def ceTrans (s a s' : Fin 2) : ℝ :=
  if ceNext s a = s' then 1 else 0

noncomputable def ceM : MDPStruct (Fin 2) (Fin 2) where
  reward := fun s _ => if s = 0 then (1 / 10 : ℝ) else 1
  trans := ceTrans
  trans_nonneg := by
    intro s a s'
    unfold ceTrans
    split_ifs <;> norm_num
  trans_sum := by
    intro s a
    rw [Fin.sum_univ_two]
    fin_cases s <;> fin_cases a <;> simp [ceTrans, ceNext]

noncomputable def ceMhat : MDPStruct (Fin 2) (Fin 2) where
  reward := fun s _ => if s = 0 then (1 / 10 : ℝ) else 0
  trans := ceTrans
  trans_nonneg := ceM.trans_nonneg
  trans_sum := ceM.trans_sum

def ceRho : Fin 2 → ℝ := fun s => if s = 0 then 1 else 0

noncomputable def ceBeta : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2

def cePiStar : Fin 2 → Fin 2 → ℝ := fun _ a => if a = 0 then 1 else 0

def ceCounts : Fin 2 → Fin 2 → ℕ := fun s _ => if s = 0 then 800 else 1

lemma ceBeta_policy : IsPolicyFamily ceBeta := by
  intro s
  refine ⟨?_, ?_⟩
  · intro a; unfold ceBeta; norm_num
  · rw [Fin.sum_univ_two]; unfold ceBeta; norm_num

lemma ceBeta_pos : ∀ s a, 0 < ceBeta s a := by
  intro s a; unfold ceBeta; norm_num

lemma cePiStar_policy : IsPolicyFamily cePiStar := by
  intro s
  refine ⟨?_, ?_⟩
  · intro a; fin_cases a <;> simp [cePiStar]
  · rw [Fin.sum_univ_two]; simp [cePiStar]

lemma ceRho_dist : IsStateDist ceRho := by
  refine ⟨?_, ?_⟩
  · intro s; fin_cases s <;> simp [ceRho]
  · rw [Fin.sum_univ_two]; simp [ceRho]

lemma ceMhat_empirical : IsEmpiricalMDP ceMhat ceCounts := by
  refine ⟨fun s _ _ => if s = 0 then (1 / 10 : ℝ) else 0, fun s a _ => ceNext s a, ?_, ?_, ?_⟩
  · intro s a; fin_cases s <;> simp [ceCounts]
  · ext s a
    unfold EmpiricalReward ceMhat
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (ceCounts s a : ℝ) ≠ 0 := by
      fin_cases s <;> simp [ceCounts]
    field_simp [hpos]
  · ext s a s'
    unfold EmpiricalTrans ceMhat ceTrans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (ceCounts s a : ℝ) ≠ 0 := by
      fin_cases s <;> simp [ceCounts]
    split_ifs <;> field_simp [hpos]

lemma ceBeta_counts :
    ∀ s a, ceBeta s a * ((∑ a', ceCounts s a' : ℕ) : ℝ) = (ceCounts s a : ℝ) := by
  intro s a
  rw [Fin.sum_univ_two]
  fin_cases s <;> fin_cases a <;> simp [ceBeta, ceCounts] <;> norm_num

lemma ceReward_err :
    ∀ s a, |ceMhat.reward s a - ceM.reward s a| ≤ (1 : ℝ) / Real.sqrt (ceCounts s a : ℝ) := by
  intro s a
  fin_cases s <;> fin_cases a <;> simp [ceMhat, ceM, ceCounts]

lemma ceTrans_err :
    ∀ s a, (∑ s', |ceMhat.trans s a s' - ceM.trans s a s'|) ≤
      (0 : ℝ) / Real.sqrt (ceCounts s a : ℝ) := by
  intro s a
  simp [ceMhat, ceM]

lemma isStateDist_push {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (q : S → A → ℝ) (hq : IsPolicyFamily q)
    (d : S → ℝ) (hd : IsStateDist d) :
    IsStateDist (PushDist d (PolicyKernel M q)) := by
  refine ⟨?_, ?_⟩
  · intro s'
    apply Finset.sum_nonneg
    intro s _
    apply mul_nonneg (hd.1 s)
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg ((hq s).1 a) (M.trans_nonneg s a s')
  · unfold PushDist PolicyKernel
    calc
      ∑ s', ∑ s, d s * ∑ a, q s a * M.trans s a s'
        = ∑ s, d s * ∑ s', ∑ a, q s a * M.trans s a s' := by
          rw [Finset.sum_comm]
          congr 1; ext s; rw [Finset.mul_sum]
      _ = ∑ s, d s * ∑ a, q s a * ∑ s', M.trans s a s' := by
          congr 1; ext s; congr 1
          rw [Finset.sum_comm]
          congr 1; ext a; rw [Finset.mul_sum]
      _ = ∑ s, d s * 1 := by
          congr 1; ext s; congr 1
          simp_rw [M.trans_sum, mul_one]
          exact (hq s).2
      _ = 1 := by
          simp only [mul_one]
          exact hd.2

lemma isStateDist_iter {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (q : S → A → ℝ) (hq : IsPolicyFamily q)
    (d : S → ℝ) (hd : IsStateDist d) (n : ℕ) :
    IsStateDist (DistIter d (PolicyKernel M q) n) := by
  induction n with
  | zero => exact hd
  | succ n ih => exact isStateDist_push M q hq _ ih

lemma distIter_piStar (n : ℕ) :
    DistIter ceRho (PolicyKernel ceMhat cePiStar) n = ceRho := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [DistIter, ih]
    ext s'
    unfold PushDist PolicyKernel
    rw [Fin.sum_univ_two]
    fin_cases s' <;> simp [ceRho, cePiStar, ceMhat, ceTrans, ceNext, Fin.sum_univ_two]

lemma policyKernel_ceM_eq_ceMhat (q : Fin 2 → Fin 2 → ℝ) :
    PolicyKernel ceM q = PolicyKernel ceMhat q := rfl

lemma tsum_half_pow : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma tsum_quarter_pow : (∑' n : ℕ, (1 / 4 : ℝ) ^ n) = 4 / 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma discountedReturn_ceMhat_piStar :
    DiscountedReturn ceMhat cePiStar ceRho (1 / 2) = 1 / 5 := by
  unfold DiscountedReturn
  have hterm : ∀ n : ℕ,
      (1 / 2 : ℝ) ^ n * ∑ s, DistIter ceRho (PolicyKernel ceMhat cePiStar) n s *
        PolicyReward ceMhat cePiStar s = (1 / 2 : ℝ) ^ n * (1 / 10 : ℝ) := by
    intro n
    rw [distIter_piStar n, Fin.sum_univ_two]
    simp [ceRho, PolicyReward, cePiStar, ceMhat]
  simp_rw [hterm]
  rw [tsum_mul_right, tsum_half_pow]
  norm_num

lemma discountedReturn_ceM_piStar :
    DiscountedReturn ceM cePiStar ceRho (1 / 2) = 1 / 5 := by
  unfold DiscountedReturn
  rw [policyKernel_ceM_eq_ceMhat]
  have hterm : ∀ n : ℕ,
      (1 / 2 : ℝ) ^ n * ∑ s, DistIter ceRho (PolicyKernel ceMhat cePiStar) n s *
        PolicyReward ceM cePiStar s = (1 / 2 : ℝ) ^ n * (1 / 10 : ℝ) := by
    intro n
    rw [distIter_piStar n, Fin.sum_univ_two]
    simp [ceRho, PolicyReward, cePiStar, ceM]
  simp_rw [hterm]
  rw [tsum_mul_right, tsum_half_pow]
  norm_num

lemma cePiStar_maximizes :
    Maximizes (CQLPenalizedObjective ceMhat · ceBeta ceRho (1 / 2) 0) cePiStar := by
  refine ⟨cePiStar_policy, ?_⟩
  intro q hq
  simp only [CQLPenalizedObjective, zero_div, zero_mul, sub_zero]
  rw [discountedReturn_ceMhat_piStar]
  unfold DiscountedReturn
  have hdom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 10 : ℝ)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (1 / 10)
  have hbound : ∀ n : ℕ,
      0 ≤ (1 / 2 : ℝ) ^ n * ∑ s, DistIter ceRho (PolicyKernel ceMhat q) n s *
        PolicyReward ceMhat q s ∧
      (1 / 2 : ℝ) ^ n * ∑ s, DistIter ceRho (PolicyKernel ceMhat q) n s *
        PolicyReward ceMhat q s ≤ (1 / 2 : ℝ) ^ n * (1 / 10 : ℝ) := by
    intro n
    have hd := isStateDist_iter ceMhat q hq ceRho ceRho_dist n
    have hsum : ∑ s, DistIter ceRho (PolicyKernel ceMhat q) n s * PolicyReward ceMhat q s =
        DistIter ceRho (PolicyKernel ceMhat q) n 0 * (1 / 10 : ℝ) := by
      rw [Fin.sum_univ_two]
      have hr0 : PolicyReward ceMhat q 0 = 1 / 10 := by
        unfold PolicyReward
        rw [Fin.sum_univ_two]
        simp only [ceMhat, ↓reduceIte]
        have hq0 := (hq 0).2
        rw [Fin.sum_univ_two] at hq0
        linarith
      have hr1 : PolicyReward ceMhat q 1 = 0 := by
        unfold PolicyReward
        rw [Fin.sum_univ_two]
        simp [ceMhat]
      rw [hr0, hr1]
      ring
    rw [hsum]
    have hd0_nonneg : 0 ≤ DistIter ceRho (PolicyKernel ceMhat q) n 0 := hd.1 0
    have hd1_nonneg : 0 ≤ DistIter ceRho (PolicyKernel ceMhat q) n 1 := hd.1 1
    have hd_sum : DistIter ceRho (PolicyKernel ceMhat q) n 0 +
        DistIter ceRho (PolicyKernel ceMhat q) n 1 = 1 := by
      have := hd.2
      rwa [Fin.sum_univ_two] at this
    have hd0_le : DistIter ceRho (PolicyKernel ceMhat q) n 0 ≤ 1 := by linarith
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    constructor
    · positivity
    · nlinarith
  have hsumm : Summable (fun n : ℕ =>
      (1 / 2 : ℝ) ^ n * ∑ s, DistIter ceRho (PolicyKernel ceMhat q) n s *
        PolicyReward ceMhat q s) :=
    Summable.of_nonneg_of_le (fun n => (hbound n).1) (fun n => (hbound n).2) hdom
  calc
    (∑' n : ℕ, (1 / 2 : ℝ) ^ n * ∑ s, DistIter ceRho (PolicyKernel ceMhat q) n s *
        PolicyReward ceMhat q s)
      ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 / 10 : ℝ) :=
        hsumm.tsum_le_tsum (fun n => (hbound n).2) hdom
    _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ n) * (1 / 10 : ℝ) := tsum_mul_right
    _ = 1 / 5 := by rw [tsum_half_pow]; norm_num

lemma distIter_ceM_beta (n : ℕ) :
    DistIter ceRho (PolicyKernel ceM ceBeta) n 0 = (1 / 2 : ℝ) ^ n ∧
    DistIter ceRho (PolicyKernel ceM ceBeta) n 1 = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp [DistIter, ceRho]
  | succ n ih =>
    constructor
    · rw [DistIter]
      unfold PushDist
      rw [Fin.sum_univ_two, ih.1, ih.2]
      unfold PolicyKernel
      simp [ceBeta, ceM, ceTrans, ceNext, pow_succ]
    · rw [DistIter]
      unfold PushDist
      rw [Fin.sum_univ_two, ih.1, ih.2]
      unfold PolicyKernel
      simp [ceBeta, ceM, ceTrans, ceNext, Fin.sum_univ_two, pow_succ]
      ring

lemma discountedReturn_ceM_beta :
    DiscountedReturn ceM ceBeta ceRho (1 / 2) = 4 / 5 := by
  unfold DiscountedReturn
  have hterm : ∀ n : ℕ,
      (1 / 2 : ℝ) ^ n * ∑ s, DistIter ceRho (PolicyKernel ceM ceBeta) n s *
        PolicyReward ceM ceBeta s =
      (1 / 2 : ℝ) ^ n - (9 / 10 : ℝ) * (1 / 4 : ℝ) ^ n := by
    intro n
    have hd := distIter_ceM_beta n
    rw [Fin.sum_univ_two, hd.1, hd.2]
    have hr0 : PolicyReward ceM ceBeta 0 = 1 / 10 := by
      unfold PolicyReward
      rw [Fin.sum_univ_two]
      simp [ceBeta, ceM]
      norm_num
    have hr1 : PolicyReward ceM ceBeta 1 = 1 := by
      unfold PolicyReward
      rw [Fin.sum_univ_two]
      simp [ceBeta, ceM]
      norm_num
    rw [hr0, hr1]
    have hq : (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = (1 / 4 : ℝ) ^ n := by
      rw [← mul_pow]
      norm_num
    linear_combination -(9 / 10 : ℝ) * hq
  simp_rw [hterm]
  have hs1 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs2 : Summable (fun n : ℕ => (9 / 10 : ℝ) * (1 / 4 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (9 / 10)
  rw [hs1.tsum_sub hs2, tsum_mul_left, tsum_half_pow, tsum_quarter_pow]
  norm_num

lemma occupancy_ceMhat_piStar_zero :
    DiscountedOccupancy ceMhat cePiStar ceRho (1 / 2) 0 = 1 := by
  unfold DiscountedOccupancy
  simp_rw [distIter_piStar]
  simp only [ceRho, ↓reduceIte, mul_one]
  rw [tsum_half_pow]
  norm_num

lemma occupancy_ceMhat_piStar_one :
    DiscountedOccupancy ceMhat cePiStar ceRho (1 / 2) 1 = 0 := by
  unfold DiscountedOccupancy
  simp_rw [distIter_piStar]
  simp [ceRho]

lemma cqlPenalty_piStar_zero :
    CQLStatePenaltySelf cePiStar ceBeta 0 = 1 := by
  unfold CQLStatePenaltySelf CQLPenaltySelf
  rw [Fin.sum_univ_two]
  simp [cePiStar, ceBeta]
  norm_num

lemma samplingTerm_ce :
    SamplingTerm ceM ceMhat cePiStar ceBeta ceRho (1 / 2) 1 0 1 ceCounts = 1 / 10 := by
  unfold SamplingTerm
  rw [Fin.sum_univ_two, occupancy_ceMhat_piStar_zero, occupancy_ceMhat_piStar_one,
    cqlPenalty_piStar_zero]
  simp only [Fintype.card_fin, Fin.sum_univ_two, ceCounts, ↓reduceIte, zero_mul, add_zero, one_mul,
    Nat.cast_ofNat]
  have h1600 : Real.sqrt ((800 + 800 : ℕ) : ℝ) = 40 := by
    rw [show ((800 + 800 : ℕ) : ℝ) = (40 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [h1600, show (1 : ℝ) + 1 = 2 by norm_num]
  have hfrac : Real.sqrt 2 / 40 * Real.sqrt 2 = 1 / 20 := by
    calc
      Real.sqrt 2 / 40 * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) / 40 := by ring
      _ = 2 / 40 := by rw [h2]
      _ = 1 / 20 := by norm_num
  rw [hfrac]
  norm_num

theorem solution : ¬ Audit.A4255.claim_1 := by
  intro h
  have hineq := h (Fin 2) (Fin 2) ceM ceMhat ceBeta cePiStar ceRho
    (1 / 2) 0 1 0 1 ceCounts
    ceBeta_policy ceBeta_pos ceRho_dist
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro s a
      fin_cases s
      · simp [ceM]; norm_num
      · simp [ceM])
    ceMhat_empirical ceBeta_counts ceReward_err ceTrans_err cePiStar_maximizes
  rw [discountedReturn_ceM_piStar, discountedReturn_ceM_beta, samplingTerm_ce] at hineq
  norm_num at hineq

end Sub.S6206
