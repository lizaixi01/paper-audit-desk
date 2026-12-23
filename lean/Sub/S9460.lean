import Mathlib
import Audit.A8991

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9460

open Audit.A8991

noncomputable def auxM (α : ℕ → ℝ) (K Δt : ℝ) (n : ℕ) (i : ℕ) : ℝ :=
  α i * K ^ 2 / Δt ^ 2 * Real.log n

noncomputable def auxS {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (Astar : Finset (Fin L)) (ws : ℕ → Fin L → ℝ) (t : ℕ)
    (α : ℕ → ℝ) (K Δt : ℝ) (n : ℕ) (i : ℕ) : Finset (Fin L) :=
  if i = 0 then ucbAct orc ws t \ Astar
  else lowSet orc Astar ws t (auxM α K Δt n i)

noncomputable def auxSbar {L : ℕ} (orc : (Fin L → ℝ) → Finset (Fin L))
    (Astar : Finset (Fin L)) (ws : ℕ → Fin L → ℝ) (t : ℕ)
    (α : ℕ → ℝ) (K Δt : ℝ) (n : ℕ) (i : ℕ) : Finset (Fin L) :=
  (ucbAct orc ws t \ Astar) \ auxS orc Astar ws t α K Δt n i

theorem auxCascade {L : ℕ} (Θ : Finset (Finset (Fin L)))
    (P : MeasureTheory.Measure (Fin L → ℝ)) [MeasureTheory.IsProbabilityMeasure P]
    (Astar : Finset (Fin L)) (orc : (Fin L → ℝ) → Finset (Fin L))
    (α β : ℕ → ℝ)
    (hSemi : IsSemiBandit Θ P) (hOpt : IsUniqueOpt Θ P Astar)
    (hOrc : IsOracle Θ orc) (hCasc : CascadeSeq α β)
    (ws : ℕ → Fin L → ℝ) (n t : ℕ) (ht : 1 ≤ t) (hn : 1 < n)
    (hgap : 0 < gap P Astar (ucbAct orc ws t))
    (hSlt : ∀ i : ℕ, 0 < i →
      ((auxS orc Astar ws t α (maxCard Θ : ℝ)
        (gap P Astar (ucbAct orc ws t)) n i).card : ℝ) <
        β i * (maxCard Θ : ℝ)) :
    ((∑' i : ℕ, ((auxSbar orc Astar ws t α (maxCard Θ : ℝ)
          (gap P Astar (ucbAct orc ws t)) n (i + 1) \
        auxSbar orc Astar ws t α (maxCard Θ : ℝ)
          (gap P Astar (ucbAct orc ws t)) n i).card : ℝ) /
        Real.sqrt (auxM α (maxCard Θ : ℝ)
          (gap P Astar (ucbAct orc ws t)) n (i + 1))) <
      (∑' i : ℕ, (β i - β (i + 1)) * (maxCard Θ : ℝ) /
        Real.sqrt (auxM α (maxCard Θ : ℝ)
          (gap P Astar (ucbAct orc ws t)) n (i + 1)))) ∧
    0 < (maxCard Θ : ℝ) ∧
    (∀ i : ℕ, 1 ≤ i → 0 < auxM α (maxCard Θ : ℝ)
      (gap P Astar (ucbAct orc ws t)) n i) ∧
    (∃ I : ℕ, 1 ≤ I ∧ ∀ i : ℕ, I ≤ i → lowSet orc Astar ws t
      (auxM α (maxCard Θ : ℝ) (gap P Astar (ucbAct orc ws t)) n i) = ∅) ∧
    (∀ i j : ℕ, 1 ≤ i → i < j → auxM α (maxCard Θ : ℝ)
      (gap P Astar (ucbAct orc ws t)) n j <
      auxM α (maxCard Θ : ℝ) (gap P Astar (ucbAct orc ws t)) n i) ∧
    (∀ e : Fin L, 1 ≤ ucbCnt orc ws t e) ∧
    (∀ i : ℕ, 1 ≤ i → Real.sqrt (auxM α (maxCard Θ : ℝ)
      (gap P Astar (ucbAct orc ws t)) n i) =
      Real.sqrt (α i) * ((maxCard Θ : ℝ) * Real.sqrt (Real.log n) /
        gap P Astar (ucbAct orc ws t))) := by
  obtain ⟨hβ0, hβanti, hαanti, hαlim, hβlim, hsumm, hbound⟩ := hCasc
  set K : ℝ := (maxCard Θ : ℝ) with hKdef
  set Δt : ℝ := gap P Astar (ucbAct orc ws t) with hΔdef
  set full : Finset (Fin L) := ucbAct orc ws t \ Astar with hfulldef
  set m : ℕ → ℝ := auxM α K Δt n with hmdef
  set S : ℕ → Finset (Fin L) := auxS orc Astar ws t α K Δt n with hSdef
  set Sbar : ℕ → Finset (Fin L) := fun i => full \ S i with hSbardef
  set a : ℕ → ℝ := fun i => ((S i).card : ℝ) with hadef
  set w : ℕ → ℝ := fun i => 1 / Real.sqrt (m i) with hwdef
  have hlog : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast hn
  have hactΘ : ucbAct orc ws t ∈ Θ := by
    unfold ucbAct ucbChoose
    split_ifs <;> exact (hOrc.1 _).1
  have hcardle : ∀ A ∈ Θ, (A.card : ℝ) ≤ K := by
    intro A hA
    rw [hKdef]
    have h : A.card ≤ maxCard Θ := by
      unfold maxCard
      exact Finset.le_sup hA
    exact_mod_cast h
  have hfullcard : (full.card : ℝ) ≤ K := by
    refine le_trans ?_ (hcardle _ hactΘ)
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hKpos : 0 < K := by
    by_contra hK
    push_neg at hK
    have hK0 : K = 0 := by
      have h1 : (0 : ℝ) ≤ K := by
        rw [hKdef]
        positivity
      linarith
    have hact0 : ucbAct orc ws t = ∅ := by
      have h1 : (ucbAct orc ws t).card = 0 := by
        have h2 := hcardle _ hactΘ
        rw [hK0] at h2
        have h3 : ((ucbAct orc ws t).card : ℝ) = 0 := by
          have h4 : (0 : ℝ) ≤ ((ucbAct orc ws t).card : ℝ) := by positivity
          linarith
        exact_mod_cast h3
      exact Finset.card_eq_zero.mp h1
    have hstar0 : Astar = ∅ := by
      have h1 : Astar.card = 0 := by
        have h2 := hcardle _ hOpt.1
        rw [hK0] at h2
        have h3 : (Astar.card : ℝ) = 0 := by
          have h4 : (0 : ℝ) ≤ (Astar.card : ℝ) := by positivity
          linarith
        exact_mod_cast h3
      exact Finset.card_eq_zero.mp h1
    rw [hΔdef] at hgap
    unfold gap ret at hgap
    rw [hact0, hstar0] at hgap
    simp at hgap
  have hαpos : ∀ i : ℕ, 1 ≤ i → 0 < α i := by
    intro i hi
    by_contra hle
    push_neg at hle
    have hlt : α (i + 1) < α i :=
      hαanti (by simp [hi]) (by simp) (Nat.lt_succ_self i)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hαlim
      (-α (i + 1) / 2) (by linarith)
    set j : ℕ := max N (i + 1) with hjdef
    have hjN : N ≤ j := le_max_left _ _
    have hji : i + 1 ≤ j := le_max_right _ _
    have hαj : α j ≤ α (i + 1) := by
      rcases eq_or_lt_of_le hji with h | h
      · rw [← h]
      · exact le_of_lt (hαanti (by simp) (by simp; omega) h)
    have hdist := hN j hjN
    rw [dist_zero_right] at hdist
    have := abs_lt.mp hdist
    linarith
  have hβpos : ∀ i : ℕ, 0 < β i := by
    intro i
    by_contra hle
    push_neg at hle
    have hlt : β (i + 1) < β i := hβanti (Nat.lt_succ_self i)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hβlim
      (-β (i + 1) / 2) (by linarith)
    set j : ℕ := max N (i + 1) with hjdef
    have hjN : N ≤ j := le_max_left _ _
    have hji : i + 1 ≤ j := le_max_right _ _
    have hβj : β j ≤ β (i + 1) := by
      rcases eq_or_lt_of_le hji with h | h
      · rw [← h]
      · exact le_of_lt (hβanti h)
    have hdist := hN j hjN
    rw [dist_zero_right] at hdist
    have := abs_lt.mp hdist
    linarith
  have hC0 : (0 : ℝ) < K ^ 2 / Δt ^ 2 * Real.log n := by positivity
  have hm_eq : ∀ i : ℕ, m i = α i * (K ^ 2 / Δt ^ 2 * Real.log n) := by
    intro i
    rw [hmdef]
    unfold auxM
    ring
  have hmpos : ∀ i : ℕ, 1 ≤ i → 0 < m i := by
    intro i hi
    rw [hm_eq]
    exact mul_pos (hαpos i hi) hC0
  have hmanti : ∀ i j : ℕ, 1 ≤ i → i < j → m j < m i := by
    intro i j hi hij
    rw [hm_eq, hm_eq]
    apply mul_lt_mul_of_pos_right _ hC0
    exact hαanti (by simp [hi]) (by simp; omega) hij
  have hwpos : ∀ i : ℕ, 1 ≤ i → 0 < w i := by
    intro i hi
    rw [hwdef]
    simp only
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (hmpos i hi))
  have hwmono : ∀ i : ℕ, 1 ≤ i → w i < w (i + 1) := by
    intro i hi
    rw [hwdef]
    simp only
    apply one_div_lt_one_div_of_lt
    · exact Real.sqrt_pos.mpr (hmpos (i + 1) (by omega))
    · exact Real.sqrt_lt_sqrt (hmpos (i + 1) (by omega)).le
        (hmanti i (i + 1) hi (Nat.lt_succ_self i))
  have hsqrtm : ∀ i : ℕ, 1 ≤ i →
      Real.sqrt (m i) = Real.sqrt (α i) * (K * Real.sqrt (Real.log n) / Δt) := by
    intro i hi
    have h1 : m i = α i * (K * Real.sqrt (Real.log n) / Δt) ^ 2 := by
      rw [hm_eq]
      rw [div_pow, mul_pow, Real.sq_sqrt hlog.le]
      ring
    rw [h1, Real.sqrt_mul (hαpos i hi).le, Real.sqrt_sq]
    positivity
  have hcnt : ∀ e : Fin L, 1 ≤ ucbCnt orc ws t e := by
    have hcntk : ∀ k : ℕ, ∀ e : Fin L, 1 ≤ (ucbSt orc ws k).cnt e := by
      intro k
      induction k with
      | zero =>
          intro e
          simp [ucbSt, initState]
      | succ k ih =>
          intro e
          have hstep : ucbSt orc ws (k + 1) =
              ucbUpdate (ucbSt orc ws k)
                (ucbChoose orc (k + 1) (ucbSt orc ws k)) (ws (k + 1)) := rfl
          rw [hstep]
          unfold ucbUpdate
          by_cases hun : (ucbSt orc ws k).unobs.Nonempty
          · rw [if_pos hun]
            exact ih e
          · rw [if_neg hun]
            have hih := ih e
            show 1 ≤ (if e ∈ ucbChoose orc (k + 1) (ucbSt orc ws k)
              then (ucbSt orc ws k).cnt e + 1 else (ucbSt orc ws k).cnt e)
            split_ifs <;> omega
    intro e
    unfold ucbCnt
    exact hcntk _ e
  have hSsub : ∀ i : ℕ, S i ⊆ full := by
    intro i
    rw [hSdef]
    unfold auxS
    split_ifs
    · exact Finset.Subset.refl _
    · unfold lowSet
      exact Finset.filter_subset _ _
  have hS0 : S 0 = full := by
    rw [hSdef]
    unfold auxS
    simp [hfulldef]
  have hSlow : ∀ i : ℕ, 1 ≤ i → S i = lowSet orc Astar ws t (m i) := by
    intro i hi
    rw [hSdef, hmdef]
    unfold auxS
    rw [if_neg (by omega : i ≠ 0)]
  have hSanti : ∀ i j : ℕ, 1 ≤ i → i ≤ j → S j ⊆ S i := by
    intro i j hi hij
    rw [hSlow i hi, hSlow j (by omega)]
    intro e he
    have he' : e ∈ full ∧ (ucbCnt orc ws t e : ℝ) ≤ m j := by
      simpa [lowSet, hfulldef] using he
    have hle : m j ≤ m i := by
      rcases eq_or_lt_of_le hij with h | h
      · rw [← h]
      · exact (hmanti i j hi h).le
    show e ∈ lowSet orc Astar ws t (m i)
    simp only [lowSet, Finset.mem_filter, hfulldef]
    exact ⟨he'.1, le_trans he'.2 hle⟩
  have hexI : ∃ I : ℕ, 1 ≤ I ∧ m I < 1 := by
    have hmlim : Filter.Tendsto m Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun i => α i * (K ^ 2 / Δt ^ 2 * Real.log n))
          Filter.atTop (nhds (0 * (K ^ 2 / Δt ^ 2 * Real.log n))) :=
        hαlim.mul_const _
      simp only [zero_mul] at h1
      exact h1.congr (fun i => (hm_eq i).symm)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmlim 1 one_pos
    refine ⟨max N 1, le_max_right _ _, ?_⟩
    have hdist := hN (max N 1) (le_max_left _ _)
    rw [dist_zero_right] at hdist
    exact lt_of_abs_lt hdist
  obtain ⟨I, hI1, hmI⟩ := hexI
  have hSempty : ∀ i : ℕ, I ≤ i → S i = ∅ := by
    intro i hi
    rw [hSlow i (by omega)]
    unfold lowSet
    apply Finset.filter_false_of_mem
    intro e _
    have hmi : m i ≤ m I := by
      rcases eq_or_lt_of_le hi with h | h
      · rw [← h]
      · exact (hmanti I i hI1 h).le
    have hcnt1 : (1 : ℝ) ≤ (ucbCnt orc ws t e : ℝ) := by
      exact_mod_cast hcnt e
    intro hle
    linarith
  have hSbarfull : ∀ i : ℕ, I ≤ i → Sbar i = full := by
    intro i hi
    rw [hSbardef]
    simp only
    rw [hSempty i hi, Finset.sdiff_empty]
  have hSbar0 : Sbar 0 = ∅ := by
    rw [hSbardef]
    simp only
    rw [hS0, Finset.sdiff_self]
  have hlhs0 : (((Sbar 1 \ Sbar 0).card : ℝ)) =
      (full.card : ℝ) - a 1 := by
    rw [hSbar0, Finset.sdiff_empty, hSbardef]
    simp only
    rw [Finset.card_sdiff_of_subset (hSsub 1)]
    rw [Nat.cast_sub (Finset.card_le_card (hSsub 1))]
  have hlhsi : ∀ i : ℕ, 1 ≤ i →
      (((Sbar (i + 1) \ Sbar i).card : ℝ)) = a i - a (i + 1) := by
    intro i hi
    have hset : Sbar (i + 1) \ Sbar i = S i \ S (i + 1) := by
      rw [hSbardef]
      simp only
      ext e
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hfull1, hnot1⟩, hnot2⟩
        refine ⟨?_, hnot1⟩
        by_contra hnoti
        exact hnot2 ⟨hfull1, hnoti⟩
      · rintro ⟨hi1, hnot1⟩
        exact ⟨⟨hSsub i hi1, hnot1⟩, fun h => h.2 hi1⟩
    rw [hset, Finset.card_sdiff_of_subset (hSanti i (i + 1) hi (Nat.le_succ i))]
    rw [Nat.cast_sub (Finset.card_le_card
      (hSanti i (i + 1) hi (Nat.le_succ i)))]
  set lhs : ℕ → ℝ := fun i =>
    (((Sbar (i + 1) \ Sbar i).card : ℝ)) / Real.sqrt (m (i + 1)) with hlhsdef
  set rhs : ℕ → ℝ := fun i =>
    (β i - β (i + 1)) * K / Real.sqrt (m (i + 1)) with hrhsdef
  have hlhs_eq : ∀ i : ℕ, lhs i =
      (((Sbar (i + 1) \ Sbar i).card : ℝ)) * w (i + 1) := by
    intro i
    rw [hlhsdef, hwdef]
    simp only
    rw [div_eq_mul_one_div]
  have hrhs_eq : ∀ i : ℕ, rhs i = (β i - β (i + 1)) * K * w (i + 1) := by
    intro i
    rw [hrhsdef, hwdef]
    simp only
    rw [div_eq_mul_one_div, mul_assoc]
  have hrhs_summ : Summable rhs := by
    have heq : ∀ i : ℕ, rhs i = (Δt / Real.sqrt (Real.log n)) *
        ((β i - β (i + 1)) / Real.sqrt (α (i + 1))) := by
      intro i
      rw [hrhs_eq, hwdef]
      simp only
      rw [hsqrtm (i + 1) (by omega)]
      have hα1 : Real.sqrt (α (i + 1)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (hαpos (i + 1) (by omega))
      have hlog1 : Real.sqrt (Real.log (n : ℝ)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr hlog
      field_simp
    exact (hsumm.mul_left _).congr (fun i => (heq i).symm)
  have hrhs_nonneg : ∀ i : ℕ, 0 ≤ rhs i := by
    intro i
    rw [hrhs_eq]
    have hdiff : 0 ≤ β i - β (i + 1) := by
      have := hβanti (Nat.lt_succ_self i)
      linarith
    positivity
  have hlhs_nonneg : ∀ i : ℕ, 0 ≤ lhs i := by
    intro i
    rw [hlhs_eq]
    positivity
  have hdiff_id : ∀ N : ℕ, 1 ≤ N →
      (∑ i ∈ Finset.range N, (rhs i - lhs i)) =
        (K - (full.card : ℝ)) * w 1 +
          (∑ i ∈ Finset.Ico 1 N, (β i * K - a i) * (w (i + 1) - w i)) -
          β N * K * w N + a N * w N := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
        simp only [Finset.range_one, Finset.sum_singleton, Finset.Ico_self,
          Finset.sum_empty, add_zero]
        rw [hrhs_eq, hlhs_eq, hlhs0, hβ0]
        ring
    | succ N hN ih =>
        rw [Finset.sum_range_succ, ih,
          Finset.sum_Ico_succ_top hN]
        rw [hrhs_eq, hlhs_eq, hlhsi N hN]
        ring
  have htail_bound : ∀ N : ℕ, 1 ≤ N →
      β N / Real.sqrt (α N) ≤
        ∑' k : ℕ, (β (k + N) - β (k + N + 1)) /
          Real.sqrt (α (k + N + 1)) := by
    intro N hN
    have htail_summ : Summable (fun k : ℕ =>
        (β (k + N) - β (k + N + 1)) / Real.sqrt (α (k + N + 1))) := by
      have h := (summable_nat_add_iff N).mpr hsumm
      refine h.congr (fun k => ?_)
      congr 2 <;> ring_nf
    have hpartial : ∀ M : ℕ,
        (β N - β (N + M)) / Real.sqrt (α N) ≤
          ∑' k : ℕ, (β (k + N) - β (k + N + 1)) /
            Real.sqrt (α (k + N + 1)) := by
      intro M
      have hterm : ∀ k : ℕ, k < M →
          (β (N + k) - β (N + k + 1)) / Real.sqrt (α N) ≤
            (β (k + N) - β (k + N + 1)) / Real.sqrt (α (k + N + 1)) := by
        intro k _
        have hdiff : 0 ≤ β (N + k) - β (N + k + 1) := by
          have := hβanti (show N + k < N + k + 1 by omega)
          linarith
        have hsqrtle : Real.sqrt (α (k + N + 1)) ≤ Real.sqrt (α N) := by
          apply Real.sqrt_le_sqrt
          have hlt : α (k + N + 1) < α N :=
            hαanti (by simp only [Set.mem_Ici]; omega) (by simp only [Set.mem_Ici]; omega) (by omega)
          exact hlt.le
        have hpos : 0 < Real.sqrt (α (k + N + 1)) :=
          Real.sqrt_pos.mpr (hαpos _ (by omega))
        have heq1 : N + k = k + N := by ring
        rw [heq1] at hdiff ⊢
        exact div_le_div_of_nonneg_left hdiff hpos hsqrtle
      have hsum1 : (∑ k ∈ Finset.range M,
            (β (N + k) - β (N + k + 1)) / Real.sqrt (α N)) ≤
          ∑ k ∈ Finset.range M,
            (β (k + N) - β (k + N + 1)) / Real.sqrt (α (k + N + 1)) :=
        Finset.sum_le_sum (fun k hk =>
          hterm k (Finset.mem_range.mp hk))
      have htele : (∑ k ∈ Finset.range M,
            (β (N + k) - β (N + k + 1)) / Real.sqrt (α N)) =
          (β N - β (N + M)) / Real.sqrt (α N) := by
        rw [← Finset.sum_div]
        congr 1
        have h := Finset.sum_range_sub' (fun k => β (N + k)) M
        simp only [Nat.add_zero] at h
        rw [← h]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [htele] at hsum1
      refine le_trans hsum1 ?_
      apply Summable.sum_le_tsum _ _ htail_summ
      intro k _
      have hdiff : 0 ≤ β (k + N) - β (k + N + 1) := by
        have := hβanti (show k + N < k + N + 1 by omega)
        linarith
      positivity
    have hlim : Filter.Tendsto
        (fun M : ℕ => (β N - β (N + M)) / Real.sqrt (α N))
        Filter.atTop (nhds (β N / Real.sqrt (α N))) := by
      have h1 : Filter.Tendsto (fun M : ℕ => β (N + M))
          Filter.atTop (nhds 0) :=
        hβlim.comp (Filter.tendsto_atTop_atTop.mpr
          (fun b => ⟨b, fun a ha => by omega⟩))
      have h2 := (Filter.Tendsto.const_sub (β N) h1).div_const
        (Real.sqrt (α N))
      simpa using h2
    exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds
      (Filter.Eventually.of_forall hpartial)
  have hβw_lim : Filter.Tendsto (fun N : ℕ => β N * K * w N)
      Filter.atTop (nhds 0) := by
    have heq : ∀ N : ℕ, 1 ≤ N → β N * K * w N =
        (Δt / Real.sqrt (Real.log n)) * (β N / Real.sqrt (α N)) := by
      intro N hN
      rw [hwdef]
      simp only
      rw [hsqrtm N hN]
      have hα1 : Real.sqrt (α N) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (hαpos N hN)
      have hlog1 : Real.sqrt (Real.log (n : ℝ)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr hlog
      field_simp
    have htail_lim : Filter.Tendsto
        (fun N : ℕ => ∑' k : ℕ, (β (k + N) - β (k + N + 1)) /
          Real.sqrt (α (k + N + 1))) Filter.atTop (nhds 0) := by
      have h := tendsto_sum_nat_add
        (fun i : ℕ => (β i - β (i + 1)) / Real.sqrt (α (i + 1)))
      refine h.congr (fun N => ?_)
      apply tsum_congr
      intro k
      congr 2 <;> ring_nf
    have hsqueeze : Filter.Tendsto
        (fun N : ℕ => (Δt / Real.sqrt (Real.log n)) *
          (β N / Real.sqrt (α N))) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm'
        (a := fun N : ℕ => (Δt / Real.sqrt (Real.log n)) *
          (∑' k : ℕ, (β (k + N) - β (k + N + 1)) /
            Real.sqrt (α (k + N + 1)))) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hC : (0 : ℝ) ≤ Δt / Real.sqrt (Real.log n) := by positivity
        have hnn : 0 ≤ (Δt / Real.sqrt (Real.log n)) *
            (β N / Real.sqrt (α N)) :=
          mul_nonneg hC (div_nonneg (hβpos N).le (Real.sqrt_nonneg _))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (htail_bound N hN) hC
      · have h := htail_lim.const_mul (Δt / Real.sqrt (Real.log n))
        simpa using h
    refine hsqueeze.congr' ?_
    exact Filter.eventuallyEq_of_mem (Filter.eventually_ge_atTop 1)
      (fun N hN => (heq N hN).symm)
  set δ : ℝ := (β 1 * K - a 1) * (w 2 - w 1) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    apply mul_pos
    · have h := hSlt 1 one_pos
      have hSeq : S 1 = auxS orc Astar ws t α K Δt n 1 := rfl
      rw [hadef]
      simp only
      linarith [h]
    · have h := hwmono 1 le_rfl
      linarith
  obtain ⟨N, hNge, hNsmall⟩ : ∃ N : ℕ, max I 2 ≤ N ∧ β N * K * w N < δ := by
    have hev : ∀ᶠ N : ℕ in Filter.atTop, β N * K * w N < δ :=
      hβw_lim.eventually (gt_mem_nhds hδpos)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    exact ⟨max N (max I 2), le_max_right _ _,
      hN _ (le_max_left _ _)⟩
  have hNI : I ≤ N := le_trans (le_max_left I 2) hNge
  have hN2 : 2 ≤ N := le_trans (le_max_right I 2) hNge
  have haN : a N = 0 := by
    rw [hadef]
    simp only
    rw [hSempty N hNI]
    simp
  have hsum_pos : 0 < ∑ i ∈ Finset.range N, (rhs i - lhs i) := by
    rw [hdiff_id N (by omega), haN]
    simp only [zero_mul, add_zero]
    have hterm1 : δ ≤ ∑ i ∈ Finset.Ico 1 N,
        (β i * K - a i) * (w (i + 1) - w i) := by
      have hmem : 1 ∈ Finset.Ico 1 N :=
        Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have h := Finset.single_le_sum
        (f := fun i => (β i * K - a i) * (w (i + 1) - w i))
        (fun i hi => by
          have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
          have hlt := hSlt i (by omega)
          have hSeq : S i = auxS orc Astar ws t α K Δt n i := rfl
          have h1 : a i < β i * K := by
            rw [hadef]
            simp only
            exact hlt
          have h2 : w i < w (i + 1) := hwmono i hi1
          positivity) hmem
      refine le_trans ?_ h
      rw [hδdef]
    have hfirst : (0 : ℝ) ≤ (K - (full.card : ℝ)) * w 1 := by
      apply mul_nonneg _ (hwpos 1 le_rfl).le
      linarith [hfullcard]
    linarith
  have hlhs_tsum : (∑' i : ℕ, lhs i) = ∑ i ∈ Finset.range N, lhs i := by
    apply tsum_eq_sum
    intro i hi
    rw [Finset.mem_range] at hi
    push_neg at hi
    rw [hlhs_eq, hSbarfull (i + 1) (by omega), hSbarfull i (by omega)]
    simp
  have hrhs_tsum : (∑ i ∈ Finset.range N, rhs i) ≤ ∑' i : ℕ, rhs i :=
    Summable.sum_le_tsum _ (fun i _ => hrhs_nonneg i) hrhs_summ
  have hmain : (∑' i : ℕ, lhs i) < ∑' i : ℕ, rhs i := by
    rw [hlhs_tsum]
    have hsum_eq : (∑ i ∈ Finset.range N, (rhs i - lhs i)) =
        (∑ i ∈ Finset.range N, rhs i) -
          (∑ i ∈ Finset.range N, lhs i) :=
      Finset.sum_sub_distrib _ _
    linarith
  refine ⟨?_, hKpos, fun i hi => hmpos i hi, ⟨I, hI1, ?_⟩,
    fun i j hi hij => hmanti i j hi hij, hcnt,
    fun i hi => hsqrtm i hi⟩
  · have hgoal_eq : (∑' i : ℕ, ((auxSbar orc Astar ws t α K Δt n (i + 1) \
          auxSbar orc Astar ws t α K Δt n i).card : ℝ) /
        Real.sqrt (m (i + 1))) = ∑' i : ℕ, lhs i := by
      apply tsum_congr
      intro i
      rw [hlhs_eq]
      show ((Sbar (i + 1) \ Sbar i).card : ℝ) / Real.sqrt (m (i + 1)) =
        ((Sbar (i + 1) \ Sbar i).card : ℝ) * w (i + 1)
      rw [hwdef]
      simp only
      exact div_eq_mul_one_div _ _
    rw [hgoal_eq]
    exact hmain
  · intro i hi
    rw [← hSlow i (by omega), hSempty i hi]

theorem prove_claim_5 : claim_5 := by
  intro L Θ P instP Astar orc α β hSemi hOpt hOrc hCasc ws n t ht hFev
  obtain ⟨hFev1, hgap⟩ := hFev
  set K : ℝ := (maxCard Θ : ℝ) with hKdef
  set Δt : ℝ := gap P Astar (ucbAct orc ws t) with hΔdef
  set full : Finset (Fin L) := ucbAct orc ws t \ Astar with hfulldef
  show ∃ i : ℕ, 1 ≤ i ∧
      (∀ j : ℕ, 1 ≤ j → j < i →
        ((lowSet orc Astar ws t (auxM α K Δt n j)).card : ℝ) < β j * K) ∧
      β i * K ≤ ((lowSet orc Astar ws t (auxM α K Δt n i)).card : ℝ)
  by_contra hcon
  push_neg at hcon
  have hlt_all : ∀ i : ℕ, 1 ≤ i →
      ((lowSet orc Astar ws t (auxM α K Δt n i)).card : ℝ) < β i * K := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
        intro hi
        exact hcon i hi (fun j hj1 hji => ih j hji hj1)
  have hSlow : ∀ i : ℕ, 1 ≤ i →
      auxS orc Astar ws t α K Δt n i =
        lowSet orc Astar ws t (auxM α K Δt n i) := by
    intro i hi
    unfold auxS
    rw [if_neg (by omega : i ≠ 0)]
  have hSlt : ∀ i : ℕ, 0 < i →
      ((auxS orc Astar ws t α K Δt n i).card : ℝ) < β i * K := by
    intro i hi
    rw [hSlow i hi]
    exact hlt_all i hi
  have hn : 1 < n := by
    by_contra hn
    push_neg at hn
    have hlog : Real.log (n : ℝ) ≤ 0 :=
      Real.log_nonpos (by positivity) (by exact_mod_cast hn)
    have hconf : ∀ e : Fin L, confRad (n : ℝ) (ucbCnt orc ws t e) = 0 := by
      intro e
      unfold confRad
      apply Real.sqrt_eq_zero_of_nonpos
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      linarith
    simp only [hconf, Finset.sum_const_zero, mul_zero] at hFev1
    linarith
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast hn)
  obtain ⟨hmain, hKpos, hmpos, ⟨I, hI1, hIempty⟩, hmanti, hcnt, hsqrtm⟩ :=
    auxCascade Θ P Astar orc α β hSemi hOpt hOrc hCasc ws n t ht hn hgap hSlt
  obtain ⟨hβ0, hβanti, hαanti, hαlim, hβlim, hsumm, hbound⟩ := hCasc
  have hαpos : ∀ i : ℕ, 1 ≤ i → 0 < α i := by
    intro i hi
    by_contra hle
    push_neg at hle
    have hlt : α (i + 1) < α i :=
      hαanti (by simp only [Set.mem_Ici]; omega)
        (by simp only [Set.mem_Ici]; omega) (Nat.lt_succ_self i)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hαlim
      (-α (i + 1) / 2) (by linarith)
    set j : ℕ := max N (i + 1) with hjdef
    have hjN : N ≤ j := le_max_left _ _
    have hji : i + 1 ≤ j := le_max_right _ _
    have hαj : α j ≤ α (i + 1) := by
      rcases eq_or_lt_of_le hji with h | h
      · rw [← h]
      · exact le_of_lt (hαanti (by simp only [Set.mem_Ici]; omega)
          (by simp only [Set.mem_Ici]; omega) h)
    have hdist := hN j hjN
    rw [dist_zero_right] at hdist
    have habs := abs_lt.mp hdist
    linarith
  set Sbar : ℕ → Finset (Fin L) :=
    fun i => auxSbar orc Astar ws t α K Δt n i with hSbardef
  have hSbar_eq : ∀ i : ℕ, Sbar i =
      full \ auxS orc Astar ws t α K Δt n i := fun i => rfl
  have hSbar0 : Sbar 0 = ∅ := by
    rw [hSbar_eq]
    have h0 : auxS orc Astar ws t α K Δt n 0 = full := rfl
    rw [h0, Finset.sdiff_self]
  have hSbarfull : ∀ i : ℕ, I ≤ i → Sbar i = full := by
    intro i hi
    rw [hSbar_eq, hSlow i (by omega), hIempty i hi, Finset.sdiff_empty]
  have hSbar_mono_step : ∀ i : ℕ, Sbar i ⊆ Sbar (i + 1) := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [hSbar0]
      exact Finset.empty_subset _
    · have hi : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      intro e he
      rw [hSbar_eq] at he ⊢
      have he' := Finset.mem_sdiff.mp he
      refine Finset.mem_sdiff.mpr ⟨he'.1, ?_⟩
      intro he2
      apply he'.2
      rw [hSlow i hi]
      rw [hSlow (i + 1) (by omega)] at he2
      have he2' : e ∈ full ∧
          (ucbCnt orc ws t e : ℝ) ≤ auxM α K Δt n (i + 1) := by
        simpa [lowSet, hfulldef] using he2
      show e ∈ lowSet orc Astar ws t (auxM α K Δt n i)
      simp only [lowSet, Finset.mem_filter, hfulldef]
      exact ⟨he2'.1, le_trans he2'.2
        (hmanti i (i + 1) hi (Nat.lt_succ_self i)).le⟩
  have htele : ∀ J : ℕ,
      (∑ i ∈ Finset.range J, ∑ e ∈ Sbar (i + 1) \ Sbar i,
        1 / Real.sqrt (ucbCnt orc ws t e : ℝ)) =
        ∑ e ∈ Sbar J, 1 / Real.sqrt (ucbCnt orc ws t e : ℝ) := by
    intro J
    induction J with
    | zero => simp [hSbar0]
    | succ J ih =>
        rw [Finset.sum_range_succ, ih, add_comm,
          Finset.sum_sdiff (hSbar_mono_step J)]
  have hlayer_le : ∀ i : ℕ,
      (∑ e ∈ Sbar (i + 1) \ Sbar i,
        1 / Real.sqrt (ucbCnt orc ws t e : ℝ)) ≤
        ((Sbar (i + 1) \ Sbar i).card : ℝ) /
          Real.sqrt (auxM α K Δt n (i + 1)) := by
    intro i
    rw [div_eq_mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro e he
    have heS : e ∈ Sbar (i + 1) := (Finset.mem_sdiff.mp he).1
    rw [hSbar_eq] at heS
    have hefull : e ∈ full := (Finset.mem_sdiff.mp heS).1
    have henot : e ∉ auxS orc Astar ws t α K Δt n (i + 1) :=
      (Finset.mem_sdiff.mp heS).2
    rw [hSlow (i + 1) (by omega)] at henot
    have hcntgt : auxM α K Δt n (i + 1) < (ucbCnt orc ws t e : ℝ) := by
      by_contra hle
      push_neg at hle
      apply henot
      show e ∈ lowSet orc Astar ws t (auxM α K Δt n (i + 1))
      simp only [lowSet, Finset.mem_filter, hfulldef]
      exact ⟨hefull, hle⟩
    exact one_div_le_one_div_of_le
      (Real.sqrt_pos.mpr (hmpos (i + 1) (by omega)))
      (Real.sqrt_le_sqrt hcntgt.le)
  have hsum_le_tsum :
      (∑ e ∈ full, 1 / Real.sqrt (ucbCnt orc ws t e : ℝ)) ≤
        ∑' i : ℕ, ((Sbar (i + 1) \ Sbar i).card : ℝ) /
          Real.sqrt (auxM α K Δt n (i + 1)) := by
    calc (∑ e ∈ full, 1 / Real.sqrt (ucbCnt orc ws t e : ℝ)) =
          ∑ i ∈ Finset.range I, ∑ e ∈ Sbar (i + 1) \ Sbar i,
            1 / Real.sqrt (ucbCnt orc ws t e : ℝ) := by
          rw [htele I, hSbarfull I le_rfl]
      _ ≤ ∑ i ∈ Finset.range I, ((Sbar (i + 1) \ Sbar i).card : ℝ) /
            Real.sqrt (auxM α K Δt n (i + 1)) :=
          Finset.sum_le_sum (fun i _ => hlayer_le i)
      _ ≤ ∑' i : ℕ, ((Sbar (i + 1) \ Sbar i).card : ℝ) /
            Real.sqrt (auxM α K Δt n (i + 1)) := by
          apply Summable.sum_le_tsum
          · intro i _
            exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
          · apply summable_of_ne_finset_zero (s := Finset.range I)
            intro i hi
            rw [Finset.mem_range] at hi
            push_neg at hi
            rw [hSbarfull (i + 1) (by omega), hSbarfull i hi]
            simp
  have hrhs_eq : ∀ i : ℕ,
      (β i - β (i + 1)) * K / Real.sqrt (auxM α K Δt n (i + 1)) =
        (Δt / Real.sqrt (Real.log n)) *
          ((β i - β (i + 1)) / Real.sqrt (α (i + 1))) := by
    intro i
    rw [hsqrtm (i + 1) (by omega)]
    have h1 : Real.sqrt (α (i + 1)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (hαpos (i + 1) (by omega))
    have h2 : Real.sqrt (Real.log (n : ℝ)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr hlog
    field_simp
    ring
  have hrhs_tsum :
      (∑' i : ℕ, (β i - β (i + 1)) * K /
          Real.sqrt (auxM α K Δt n (i + 1))) =
        (Δt / Real.sqrt (Real.log n)) *
          ∑' i : ℕ, (β i - β (i + 1)) / Real.sqrt (α (i + 1)) := by
    rw [← tsum_mul_left]
    exact tsum_congr hrhs_eq
  have htsum_le : (∑' i : ℕ, (β i - β (i + 1)) / Real.sqrt (α (i + 1))) ≤
      1 / Real.sqrt 6 := by
    have h6 : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    rw [le_div_iff₀ h6]
    have h := hbound
    rw [mul_comm] at h
    linarith
  have hconf_eq : ∀ e : Fin L,
      confRad (n : ℝ) (ucbCnt orc ws t e) =
        Real.sqrt (1.5 * Real.log n) *
          (1 / Real.sqrt (ucbCnt orc ws t e : ℝ)) := by
    intro e
    unfold confRad
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 1.5 * Real.log n)]
    rw [div_eq_mul_one_div]
  have hfinal : Δt < Δt := by
    calc Δt ≤ 2 * ∑ e ∈ full, confRad (n : ℝ) (ucbCnt orc ws t e) := hFev1
      _ = (2 * Real.sqrt (1.5 * Real.log n)) *
            ∑ e ∈ full, 1 / Real.sqrt (ucbCnt orc ws t e : ℝ) := by
          have hsumconf : (∑ e ∈ full, confRad (n : ℝ) (ucbCnt orc ws t e)) =
              Real.sqrt (1.5 * Real.log n) *
                ∑ e ∈ full, 1 / Real.sqrt (ucbCnt orc ws t e : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            exact hconf_eq e
          rw [hsumconf]
          ring
      _ ≤ (2 * Real.sqrt (1.5 * Real.log n)) *
            (∑' i : ℕ, ((Sbar (i + 1) \ Sbar i).card : ℝ) /
              Real.sqrt (auxM α K Δt n (i + 1))) := by
          apply mul_le_mul_of_nonneg_left hsum_le_tsum
          positivity
      _ < (2 * Real.sqrt (1.5 * Real.log n)) *
            (∑' i : ℕ, (β i - β (i + 1)) * K /
              Real.sqrt (auxM α K Δt n (i + 1))) := by
          apply mul_lt_mul_of_pos_left _ (by positivity)
          exact hmain
      _ ≤ (2 * Real.sqrt (1.5 * Real.log n)) *
            ((Δt / Real.sqrt (Real.log n)) * (1 / Real.sqrt 6)) := by
          rw [hrhs_tsum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left htsum_le
          positivity
      _ = Δt := by
          have hB : Real.sqrt (1.5 * Real.log n) =
              Real.sqrt (3 / 2) * Real.sqrt (Real.log n) := by
            rw [show (1.5 : ℝ) * Real.log n = (3 / 2) * Real.log n by ring,
              Real.sqrt_mul (by norm_num)]
          have h6 : Real.sqrt 6 = 2 * Real.sqrt (3 / 2) := by
            rw [show (6 : ℝ) = 4 * (3 / 2) by norm_num,
              Real.sqrt_mul (by norm_num)]
            norm_num
          have hlog1 : Real.sqrt (Real.log (n : ℝ)) ≠ 0 :=
            Real.sqrt_ne_zero'.mpr hlog
          have h32 : Real.sqrt (3 / 2 : ℝ) ≠ 0 :=
            Real.sqrt_ne_zero'.mpr (by norm_num)
          rw [hB, h6]
          field_simp
  exact absurd hfinal (lt_irrefl Δt)

end Sub.S9460
