import Audit.A4253
import Audit.A4253s40

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6437

open scoped Classical

private lemma induced_card_eq {v : ℕ} (H : Multiset (Finset (Fin v))) (U : Finset (Fin v)) :
    (Audit.A4253.bmsInduced H U).card = Audit.A4253s40.inducedMultiEdges H U := by
  unfold Audit.A4253.bmsInduced Audit.A4253s40.inducedMultiEdges
  congr 1

private lemma maxDegree_le_iff {v : ℕ} (H : Multiset (Finset (Fin v))) (l : ℕ) {B : ℝ}
    (hB : 0 ≤ B) :
    (Audit.A4253.bmsMaximumDegree H l : ℝ) ≤ B ↔
      ∀ T : Finset (Fin v), T.card = l → (Audit.A4253s40.multiDeg H T : ℝ) ≤ B := by
  have hdeg_eq : ∀ T : Finset (Fin v),
      (H.filter (fun e => T ⊆ e)).card = Audit.A4253s40.multiDeg H T := by
    intro T
    unfold Audit.A4253s40.multiDeg
    congr 1
  unfold Audit.A4253.bmsMaximumDegree
  constructor
  · intro h T hT
    have hmem : T ∈ (Finset.univ : Finset (Fin v)).powersetCard l :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩
    have hle : (H.filter (fun e => T ⊆ e)).card ≤
        ((Finset.univ : Finset (Fin v)).powersetCard l).sup
          (fun I => (H.filter (fun e => I ⊆ e)).card) :=
      Finset.le_sup (f := fun I => (H.filter (fun e => I ⊆ e)).card) hmem
    have hleR : ((H.filter (fun e => T ⊆ e)).card : ℝ) ≤
        ((((Finset.univ : Finset (Fin v)).powersetCard l).sup
          (fun I => (H.filter (fun e => I ⊆ e)).card) : ℕ) : ℝ) := by exact_mod_cast hle
    have hEq' : (Audit.A4253s40.multiDeg H T : ℝ) = ((H.filter (fun e => T ⊆ e)).card : ℝ) := by
      exact_mod_cast (hdeg_eq T).symm
    rw [hEq']
    exact hleR.trans h
  · intro h
    by_cases hne : ((Finset.univ : Finset (Fin v)).powersetCard l).Nonempty
    · obtain ⟨T, hT, hmax⟩ := Finset.exists_mem_eq_sup _ hne
        (fun I => (H.filter (fun e => I ⊆ e)).card)
      rw [hmax]
      have hTcard : T.card = l := (Finset.mem_powersetCard.mp hT).2
      have hEq : ((H.filter (fun e => T ⊆ e)).card : ℝ) = (Audit.A4253s40.multiDeg H T : ℝ) := by
        exact_mod_cast hdeg_eq T
      rw [hEq]
      exact h T hTcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]
      simpa using hB

private lemma indepNum_eq {v : ℕ} (H : Multiset (Finset (Fin v))) (U : Finset (Fin v))
    (dec : DecidablePred (Audit.A4253.bmsIndependent H)) :
    (@Finset.filter _ _ dec U.powerset).sup Finset.card =
      Audit.A4253s40.inducedIndepNum H U := by
  unfold Audit.A4253s40.inducedIndepNum
  congr 1
  ext I
  simp [Audit.A4253.bmsIndependent, Audit.A4253s40.IsIndepHyper]

private lemma not_indepNum_le_iff {v : ℕ} (H : Multiset (Finset (Fin v))) (U : Finset (Fin v))
    (B : ℝ) (dec : DecidablePred (Audit.A4253.bmsIndependent H)) :
    ¬ ((((@Finset.filter _ _ dec U.powerset).sup Finset.card : ℕ) : ℝ) ≤ B) ↔
      B < (Audit.A4253s40.inducedIndepNum H U : ℝ) := by
  rw [indepNum_eq H U dec]
  exact not_le

private lemma bernoulli_total {v : ℕ} (q : ℝ) :
    (∑ U : Finset (Fin v), q ^ U.card * (1 - q) ^ (v - U.card)) = 1 := by
  have hprod : (∏ _i ∈ (Finset.univ : Finset (Fin v)), (q + (1 - q))) =
      ∑ U ∈ (Finset.univ : Finset (Fin v)).powerset,
        (∏ _i ∈ U, q) * (∏ _i ∈ (Finset.univ : Finset (Fin v)) \ U, (1 - q)) :=
    Finset.prod_add (fun _ => q) (fun _ => 1 - q) Finset.univ
  have hlhs : (∏ _i ∈ (Finset.univ : Finset (Fin v)), (q + (1 - q))) = 1 := by
    simp
  have hpow : (Finset.univ : Finset (Fin v)).powerset = Finset.univ := by
    ext U; simp
  rw [hlhs, hpow] at hprod
  trans (∑ U : Finset (Fin v),
      (∏ _i ∈ U, q) * (∏ _i ∈ (Finset.univ : Finset (Fin v)) \ U, (1 - q)))
  · refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.prod_const, Finset.prod_const]
    have hcard : ((Finset.univ : Finset (Fin v)) \ U).card = v - U.card := by
      simp [Finset.card_sdiff]
    rw [hcard]
  · exact hprod.symm

private lemma one_sub_bernoulli_eq {v : ℕ} (q : ℝ) (P Q : Finset (Fin v) → Prop)
    (hPQ : ∀ U : Finset (Fin v), ¬ P U ↔ Q U) (dec : DecidablePred P) :
    1 - (∑ U ∈ (Finset.univ : Finset (Fin v)).powerset,
      @ite ℝ (P U) (dec U) (q ^ U.card * (1 - q) ^ (v - U.card)) 0) =
      Audit.A4253s40.probSubset v q Q := by
  unfold Audit.A4253s40.probSubset
  have hpow : (Finset.univ : Finset (Fin v)).powerset = Finset.univ := by
    ext U; simp
  rw [hpow]
  have htot := bernoulli_total (v := v) q
  calc 1 - (∑ U : Finset (Fin v), @ite ℝ (P U) (dec U) (q ^ U.card * (1 - q) ^ (v - U.card)) 0)
      = (∑ U : Finset (Fin v), q ^ U.card * (1 - q) ^ (v - U.card)) -
          (∑ U : Finset (Fin v), @ite ℝ (P U) (dec U) (q ^ U.card * (1 - q) ^ (v - U.card)) 0) := by
            rw [htot]
    _ = ∑ U : Finset (Fin v),
          (q ^ U.card * (1 - q) ^ (v - U.card) -
            @ite ℝ (P U) (dec U) (q ^ U.card * (1 - q) ^ (v - U.card)) 0) := by
            rw [← Finset.sum_sub_distrib]
    _ = ∑ U : Finset (Fin v), if Q U then q ^ U.card * (1 - q) ^ (v - U.card) else 0 := by
            refine Finset.sum_congr rfl fun U _ => ?_
            by_cases hP : P U
            · have hQ : ¬ Q U := fun h => ((hPQ U).mpr h) hP
              rw [ite_eq_left hP, ite_eq_right hQ, sub_self]
            · have hQ : Q U := (hPQ U).mp hP
              rw [ite_eq_right hP, ite_eq_left hQ, sub_zero]

private lemma alphaDense_iff (v : ℕ → ℕ) (H : ∀ n : ℕ, Multiset (Finset (Fin (v n)))) (α : ℝ) :
    (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ U : Finset (Fin (v n)), (α + δ) * (v n : ℝ) ≤ (U.card : ℝ) →
        ε * ((H n).card : ℝ) ≤ ((Audit.A4253.bmsInduced (H n) U).card : ℝ)) ↔
      Audit.A4253s40.IsAlphaDense v H α := by
  unfold Audit.A4253s40.IsAlphaDense
  constructor
  · intro h δ hδ
    obtain ⟨ε, hε, N, hN⟩ := h δ hδ
    exact ⟨ε, hε, N, fun n hn U hU => by rw [← induced_card_eq]; exact hN n hn U hU⟩
  · intro h δ hδ
    obtain ⟨ε, hε, N, hN⟩ := h δ hδ
    exact ⟨ε, hε, N, fun n hn U hU => by rw [induced_card_eq]; exact hN n hn U hU⟩

private lemma exists_strictMono_subseq (P : ℕ → Prop) (hP : ∀ N : ℕ, ∃ n ≥ N, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, P (φ m) := by
  let step : ℕ → ℕ := fun k => Classical.choose (hP k)
  have hstep_ge : ∀ k : ℕ, k ≤ step k := fun k => (Classical.choose_spec (hP k)).1
  have hstep_P : ∀ k : ℕ, P (step k) := fun k => (Classical.choose_spec (hP k)).2
  let φ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev => step (prev + 1))
  have hlt : ∀ m : ℕ, φ m < φ (m + 1) := fun m => Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ m)) (hstep_ge (φ m + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ hlt, fun m => ?_⟩
  cases m with
  | zero => exact hstep_P 0
  | succ m => exact hstep_P (φ m + 1)

theorem solution : Audit.A4253.claim_40 ↔ Audit.A4253s40.claim_1 := by
  constructor
  · intro h k v hv H hUnif α hα0 hα1 c hc p hp hDeg hDense δ hδ
    have hDeg' : ∀ᶠ n in Filter.atTop, Audit.A4253.bmsCodegreeBound k (H n) c (p n) := by
      filter_upwards [hDeg] with n hn l hl1 hlk
      have hpn : 0 ≤ p n := (hp n).1
      have hB : 0 ≤ c * (p n) ^ (l - 1) * (((H n).card : ℝ) / (v n : ℝ)) := by positivity
      exact (maxDegree_le_iff (H n) l hB).mpr (hn l hl1 hlk)
    have hDense' := (alphaDense_iff v H α).mpr hDense
    obtain ⟨C₀, b₀, K₀, hC₀, hb₀, hK₀, hq₀⟩ := h k v H hv hUnif α c hα0 hα1 hc p hp hDeg' hDense' δ hδ
    let M₀ : ℝ := max 1 ((2 / b₀) * Real.log (max K₀ 1))
    have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by norm_num) hM₀_ge1
    let γ : ℝ := min (b₀ / 2) (Real.log 2 / M₀)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hγ_pos : 0 < γ := lt_min (by positivity) (div_pos hlog2_pos hM₀_pos)
    refine ⟨C₀, hC₀, γ, hγ_pos, fun q hqProb hCq hqv => ?_⟩
    have hEv₀ := hq₀ q hqProb hCq hqv
    have hEv₀' : ∀ᶠ n in Filter.atTop,
        Audit.A4253s40.probSubset (v n) (q n)
          (fun W => (α + δ) * q n * (v n : ℝ) < (Audit.A4253s40.inducedIndepNum (H n) W : ℝ)) ≤
          K₀ * Real.exp (-b₀ * p n * (v n : ℝ)) := by
      filter_upwards [hEv₀] with n hn
      exact (congrArg (fun x => x ≤ K₀ * Real.exp (-b₀ * p n * (v n : ℝ)))
        (one_sub_bernoulli_eq (q n) _ _
          (fun U => not_indepNum_le_iff (H n) U ((α + δ) * q n * (v n : ℝ)) _) _)).mp hn
    have hSmall : ∀ᶠ n in Filter.atTop,
        p n * (v n : ℝ) < M₀ →
        Audit.A4253s40.probSubset (v n) (q n)
          (fun W => (α + δ) * q n * (v n : ℝ) < (Audit.A4253s40.inducedIndepNum (H n) W : ℝ)) ≤
          (1 : ℝ) / 2 := by
      by_contra hNot
      rw [Filter.eventually_atTop] at hNot
      have hInf : ∀ N : ℕ, ∃ n ≥ N,
          p n * (v n : ℝ) < M₀ ∧
          (1 : ℝ) / 2 < Audit.A4253s40.probSubset (v n) (q n)
            (fun W => (α + δ) * q n * (v n : ℝ) < (Audit.A4253s40.inducedIndepNum (H n) W : ℝ)) := by
        intro N
        by_contra hAll
        apply hNot
        refine ⟨N, fun n hn hlt => ?_⟩
        by_contra hgt
        exact hAll ⟨n, hn, hlt, lt_of_not_ge hgt⟩
      obtain ⟨φ, hφMono, hφProp⟩ := exists_strictMono_subseq _ hInf
      have hφTend : Filter.Tendsto φ Filter.atTop Filter.atTop := hφMono.tendsto_atTop
      let v' : ℕ → ℕ := fun m => v (φ m)
      let H' : ∀ m : ℕ, Audit.A4253.BMSGraph (v' m) := fun m => H (φ m)
      let q' : ℕ → ℝ := fun m => q (φ m)
      let p' : ℕ → ℝ := fun m => Real.sqrt (q' m / (v' m : ℝ))
      have hv' : ∀ m, 0 < v' m := fun m => hv (φ m)
      have hUnif' : ∀ m, Audit.A4253.bmsUniform k (H' m) := fun m => hUnif (φ m)
      have hq'Prob : ∀ m, 0 ≤ q' m ∧ q' m ≤ 1 := fun m => hqProb (φ m)
      have hp'Prob : ∀ m, 0 ≤ p' m ∧ p' m ≤ 1 := by
        intro m
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        have hv1 : (1 : ℝ) ≤ (v' m : ℝ) := by exact_mod_cast hv' m
        have hdiv : q' m / (v' m : ℝ) ≤ 1 := by
          rw [div_le_one (lt_of_lt_of_le (by norm_num) hv1)]
          exact (hq'Prob m).2.trans hv1
        calc Real.sqrt (q' m / (v' m : ℝ)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hdiv
          _ = 1 := Real.sqrt_one
      have hqv' : Filter.Tendsto (fun m => q' m * (v' m : ℝ)) Filter.atTop Filter.atTop :=
        hqv.comp hφTend
      have hp_le_p' : ∀ᶠ m in Filter.atTop, p (φ m) ≤ p' m := by
        have hM2 : ∀ᶠ m in Filter.atTop, M₀ ^ 2 ≤ q' m * (v' m : ℝ) :=
          hqv'.eventually (Filter.eventually_ge_atTop (M₀ ^ 2))
        filter_upwards [hM2] with m hm
        have hvpos : (0 : ℝ) < (v' m : ℝ) := by exact_mod_cast hv' m
        have h1 : p (φ m) * (v' m : ℝ) ≤ Real.sqrt (q' m * (v' m : ℝ)) := by
          calc p (φ m) * (v' m : ℝ) ≤ M₀ := le_of_lt (hφProp m).1
            _ = Real.sqrt (M₀ ^ 2) := (Real.sqrt_sq (le_of_lt hM₀_pos)).symm
            _ ≤ Real.sqrt (q' m * (v' m : ℝ)) := Real.sqrt_le_sqrt hm
        have h2 : p' m * (v' m : ℝ) = Real.sqrt (q' m * (v' m : ℝ)) := by
          dsimp only [p']
          rw [Real.sqrt_div (hq'Prob m).1, div_mul_eq_mul_div,
            Real.sqrt_mul (hq'Prob m).1, mul_div_assoc]
          have hsq : (v' m : ℝ) / Real.sqrt (v' m : ℝ) = Real.sqrt (v' m : ℝ) := by
            rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hvpos)), Real.mul_self_sqrt (le_of_lt hvpos)]
          rw [hsq]
        have h3 : p (φ m) * (v' m : ℝ) ≤ p' m * (v' m : ℝ) := h2 ▸ h1
        exact le_of_mul_le_mul_right h3 hvpos
      have hDegSub : ∀ᶠ m in Filter.atTop, Audit.A4253.bmsCodegreeBound k (H' m) c (p' m) := by
        have hDegComp : ∀ᶠ m in Filter.atTop, Audit.A4253.bmsCodegreeBound k (H' m) c (p (φ m)) :=
          hφTend.eventually hDeg'
        filter_upwards [hDegComp, hp_le_p'] with m hm hple l hl1 hlk
        have hstep := hm l hl1 hlk
        have hpow_le : (p (φ m)) ^ (l - 1) ≤ (p' m) ^ (l - 1) :=
          pow_le_pow_left₀ (hp (φ m)).1 hple (l - 1)
        have hfac : 0 ≤ (((H' m).card : ℝ) / (v' m : ℝ)) := by positivity
        exact hstep.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hc)) hfac)
      have hDenseSub : ∀ δ' : ℝ, 0 < δ' → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ m ≥ N,
          ∀ U : Finset (Fin (v' m)), (α + δ') * (v' m : ℝ) ≤ (U.card : ℝ) →
            ε * ((H' m).card : ℝ) ≤ ((Audit.A4253.bmsInduced (H' m) U).card : ℝ) := by
        intro δ' hδ'
        obtain ⟨ε, hε, N, hN⟩ := hDense' δ' hδ'
        exact ⟨ε, hε, N, fun m hm => hN (φ m) (hm.trans (hφMono.id_le m))⟩
      obtain ⟨C₁, b₁, K₁, hC₁, hb₁, hK₁, hq₁⟩ :=
        h k v' H' hv' hUnif' α c hα0 hα1 hc p' hp'Prob hDegSub hDenseSub δ hδ
      have hC₁p' : ∀ᶠ m in Filter.atTop, C₁ * p' m ≤ q' m := by
        have hge : ∀ᶠ m in Filter.atTop, C₁ ^ 2 ≤ q' m * (v' m : ℝ) :=
          hqv'.eventually (Filter.eventually_ge_atTop (C₁ ^ 2))
        filter_upwards [hge] with m hm
        have hvpos : (0 : ℝ) < (v' m : ℝ) := by exact_mod_cast hv' m
        have hC₁le : C₁ ≤ Real.sqrt (q' m * (v' m : ℝ)) := by
          calc C₁ = Real.sqrt (C₁ ^ 2) := (Real.sqrt_sq (le_of_lt hC₁)).symm
            _ ≤ Real.sqrt (q' m * (v' m : ℝ)) := Real.sqrt_le_sqrt hm
        have hp'mul : p' m * (v' m : ℝ) = Real.sqrt (q' m * (v' m : ℝ)) := by
          dsimp only [p']
          rw [Real.sqrt_div (hq'Prob m).1, div_mul_eq_mul_div,
            Real.sqrt_mul (hq'Prob m).1, mul_div_assoc]
          have hsq : (v' m : ℝ) / Real.sqrt (v' m : ℝ) = Real.sqrt (v' m : ℝ) := by
            rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hvpos)), Real.mul_self_sqrt (le_of_lt hvpos)]
          rw [hsq]
        have hmul : C₁ * p' m * (v' m : ℝ) ≤ q' m * (v' m : ℝ) := by
          rw [mul_assoc, hp'mul]
          calc C₁ * Real.sqrt (q' m * (v' m : ℝ))
              ≤ Real.sqrt (q' m * (v' m : ℝ)) * Real.sqrt (q' m * (v' m : ℝ)) :=
                mul_le_mul_of_nonneg_right hC₁le (Real.sqrt_nonneg _)
            _ = q' m * (v' m : ℝ) := Real.mul_self_sqrt (mul_nonneg (hq'Prob m).1 (le_of_lt hvpos))
        exact le_of_mul_le_mul_right hmul hvpos
      have hEv₁ := hq₁ q' hq'Prob hC₁p' hqv'
      have hEv₁' : ∀ᶠ m in Filter.atTop,
          Audit.A4253s40.probSubset (v' m) (q' m)
            (fun W => (α + δ) * q' m * (v' m : ℝ) < (Audit.A4253s40.inducedIndepNum (H' m) W : ℝ)) ≤
            K₁ * Real.exp (-b₁ * p' m * (v' m : ℝ)) := by
        filter_upwards [hEv₁] with m hm
        exact (congrArg (fun x => x ≤ K₁ * Real.exp (-b₁ * p' m * (v' m : ℝ)))
          (one_sub_bernoulli_eq (q' m) _ _
            (fun U => not_indepNum_le_iff (H' m) U ((α + δ) * q' m * (v' m : ℝ)) _) _)).mp hm
      let B₁ : ℝ := max 1 (Real.log (2 * K₁) / b₁)
      have hBig : ∀ᶠ m in Filter.atTop, B₁ ^ 2 ≤ q' m * (v' m : ℝ) :=
        hqv'.eventually (Filter.eventually_ge_atTop (B₁ ^ 2))
      obtain ⟨m, hm1, hm2⟩ := (hEv₁'.and hBig).exists
      have hvpos : (0 : ℝ) < (v' m : ℝ) := by exact_mod_cast hv' m
      have hB₁_pos : 0 < B₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hp'v : p' m * (v' m : ℝ) = Real.sqrt (q' m * (v' m : ℝ)) := by
        dsimp only [p']
        rw [Real.sqrt_div (hq'Prob m).1, div_mul_eq_mul_div,
          Real.sqrt_mul (hq'Prob m).1, mul_div_assoc]
        have hsq : (v' m : ℝ) / Real.sqrt (v' m : ℝ) = Real.sqrt (v' m : ℝ) := by
          rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hvpos)), Real.mul_self_sqrt (le_of_lt hvpos)]
        rw [hsq]
      have hp'v_ge : B₁ ≤ p' m * (v' m : ℝ) := by
        rw [hp'v]
        calc B₁ = Real.sqrt (B₁ ^ 2) := (Real.sqrt_sq (le_of_lt hB₁_pos)).symm
          _ ≤ Real.sqrt (q' m * (v' m : ℝ)) := Real.sqrt_le_sqrt hm2
      have hlog_le : Real.log (2 * K₁) ≤ b₁ * (p' m * (v' m : ℝ)) := by
        have h1 : Real.log (2 * K₁) / b₁ ≤ p' m * (v' m : ℝ) := (le_max_right _ _).trans hp'v_ge
        linarith [(div_le_iff₀ hb₁).mp h1]
      have hK₁_exp : K₁ * Real.exp (-b₁ * p' m * (v' m : ℝ)) ≤ (1 : ℝ) / 2 := by
        have h2K₁ : 2 * K₁ ≤ Real.exp (b₁ * (p' m * (v' m : ℝ))) := by
          rw [← Real.exp_log (by positivity : 0 < 2 * K₁)]
          exact Real.exp_le_exp.mpr hlog_le
        have hEqExp : Real.exp (-b₁ * p' m * (v' m : ℝ)) =
            (Real.exp (b₁ * (p' m * (v' m : ℝ))))⁻¹ := by
          rw [← Real.exp_neg]
          congr 1
          ring
        rw [hEqExp, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        linarith
      have hBad := hm1.trans hK₁_exp
      linarith [(hφProp m).2]
    filter_upwards [hEv₀', hSmall] with n hn0 hnSmall
    by_cases hlt : p n * (v n : ℝ) < M₀
    · have hhalf : Audit.A4253s40.probSubset (v n) (q n)
          (fun W => (α + δ) * q n * (v n : ℝ) < (Audit.A4253s40.inducedIndepNum (H n) W : ℝ)) ≤
          (1 : ℝ) / 2 := hnSmall hlt
      have hExpHalf : (1 : ℝ) / 2 ≤ Real.exp (-γ * p n * (v n : ℝ)) := by
        have hγM : γ * M₀ ≤ Real.log 2 := by
          calc γ * M₀ ≤ (Real.log 2 / M₀) * M₀ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hM₀_pos)
            _ = Real.log 2 := div_mul_cancel₀ _ (ne_of_gt hM₀_pos)
        have hExpNegLog2 : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
        rw [← hExpNegLog2]
        apply Real.exp_le_exp.mpr
        have hmul : γ * (p n * (v n : ℝ)) ≤ γ * M₀ :=
          mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt hγ_pos)
        linarith
      exact hhalf.trans hExpHalf
    · have hge : M₀ ≤ p n * (v n : ℝ) := le_of_not_gt hlt
      have hK₀_le : K₀ ≤ Real.exp ((b₀ / 2) * (p n * (v n : ℝ))) := by
        have h1 : Real.log (max K₀ 1) ≤ (b₀ / 2) * M₀ := by
          have h2 : (2 / b₀) * Real.log (max K₀ 1) ≤ M₀ := le_max_right _ _
          have h3 : (b₀ / 2) * ((2 / b₀) * Real.log (max K₀ 1)) ≤ (b₀ / 2) * M₀ :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          have hcancel : (b₀ / 2) * ((2 / b₀) * Real.log (max K₀ 1)) = Real.log (max K₀ 1) := by
            field_simp
          linarith
        have h2 : Real.log (max K₀ 1) ≤ (b₀ / 2) * (p n * (v n : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left hge (by positivity))
        calc K₀ ≤ max K₀ 1 := le_max_left _ _
          _ = Real.exp (Real.log (max K₀ 1)) := (Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _))).symm
          _ ≤ Real.exp ((b₀ / 2) * (p n * (v n : ℝ))) := Real.exp_le_exp.mpr h2
      have hstep1 : K₀ * Real.exp (-b₀ * p n * (v n : ℝ)) ≤
          Real.exp (-(b₀ / 2) * (p n * (v n : ℝ))) := by
        calc K₀ * Real.exp (-b₀ * p n * (v n : ℝ))
            ≤ Real.exp ((b₀ / 2) * (p n * (v n : ℝ))) * Real.exp (-b₀ * p n * (v n : ℝ)) :=
              mul_le_mul_of_nonneg_right hK₀_le (le_of_lt (Real.exp_pos _))
          _ = Real.exp ((b₀ / 2) * (p n * (v n : ℝ)) + (-b₀ * p n * (v n : ℝ))) :=
              (Real.exp_add _ _).symm
          _ = Real.exp (-(b₀ / 2) * (p n * (v n : ℝ))) := by congr 1; ring
      have hstep2 : Real.exp (-(b₀ / 2) * (p n * (v n : ℝ))) ≤
          Real.exp (-γ * p n * (v n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hγle : γ ≤ b₀ / 2 := min_le_left _ _
        have hpv_nn : 0 ≤ p n * (v n : ℝ) := mul_nonneg (hp n).1 (Nat.cast_nonneg _)
        have hmul : γ * (p n * (v n : ℝ)) ≤ (b₀ / 2) * (p n * (v n : ℝ)) :=
          mul_le_mul_of_nonneg_right hγle hpv_nn
        linarith
      exact hn0.trans (hstep1.trans hstep2)
  · intro h k v H hv hUnif α c hα0 hα1 hc p hp hDeg hDense δ hδ
    have hDeg' : ∀ᶠ n in Filter.atTop,
        ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ T : Finset (Fin (v n)), T.card = l →
          (Audit.A4253s40.multiDeg (H n) T : ℝ) ≤
            c * (p n) ^ (l - 1) * (((H n).card : ℝ) / (v n : ℝ)) := by
      filter_upwards [hDeg] with n hn l hl1 hlk
      have hpn : 0 ≤ p n := (hp n).1
      have hB : 0 ≤ c * (p n) ^ (l - 1) * (((H n).card : ℝ) / (v n : ℝ)) := by positivity
      exact (maxDegree_le_iff (H n) l hB).mp (hn l hl1 hlk)
    obtain ⟨C, hC, γ, hγ, hq⟩ := h k v hv H hUnif α hα0 hα1 c hc p hp hDeg'
      ((alphaDense_iff v H α).mp hDense) δ hδ
    refine ⟨C, γ, 1, hC, hγ, by norm_num, fun q hqProb hCq hqv => ?_⟩
    have hEv := hq q hqProb hCq hqv
    filter_upwards [hEv] with n hn
    rw [one_mul]
    exact (congrArg (fun x => x ≤ Real.exp (-γ * p n * (v n : ℝ)))
      (one_sub_bernoulli_eq (q n) _ _
        (fun U => not_indepNum_le_iff (H n) U ((α + δ) * q n * (v n : ℝ)) _) _)).mpr hn

end Sub.S6437
