import Mathlib
import Audit.A8808
import Audit.A8808s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9415

open Finset
open scoped Classical

set_option maxHeartbeats 1000000 in
noncomputable def w493_ratio {X : Type} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) (w : ℕ) : ℝ :=
  (((powersetCard w (univ : Finset X)).filter (Audit.A8808.koHit H)).card : ℝ) /
    ((powersetCard w (univ : Finset X)).card : ℝ)

set_option maxHeartbeats 1000000 in
lemma w493_card_extend {X : Type} [Fintype X] [DecidableEq X]
    {A : Finset X} {w : ℕ} (hA : A.card = w) :
    ((powersetCard (w + 1) (univ : Finset X)).filter (fun B => A ⊆ B)).card =
      Fintype.card X - w := by
  have hEq : (powersetCard (w + 1) (univ : Finset X)).filter (fun B => A ⊆ B) =
      (univ \ A).image (fun x => insert x A) := by
    ext B
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and,
      mem_image, mem_sdiff, mem_univ]
    constructor
    · rintro ⟨hcard, hsub⟩
      have hdiff : (B \ A).card = 1 := by
        rw [card_sdiff, Finset.inter_eq_left.mpr hsub, hcard, hA]
        omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
      have hxB : x ∈ B := by
        have : x ∈ B \ A := by rw [hx]; exact mem_singleton_self x
        exact (mem_sdiff.mp this).1
      have hxA : x ∉ A := by
        have : x ∈ B \ A := by rw [hx]; exact mem_singleton_self x
        exact (mem_sdiff.mp this).2
      refine ⟨x, hxA, ?_⟩
      ext y
      simp only [mem_insert]
      constructor
      · rintro (rfl | hyA)
        · exact hxB
        · exact hsub hyA
      · intro hy
        by_cases hyA : y ∈ A
        · exact Or.inr hyA
        · left
          have : y ∈ B \ A := mem_sdiff.mpr ⟨hy, hyA⟩
          rw [hx] at this
          exact mem_singleton.mp this
    · rintro ⟨x, hxA, rfl⟩
      constructor
      · rw [card_insert_of_notMem hxA, hA]
      · exact subset_insert x A
  rw [hEq, card_image_of_injOn]
  · rw [card_sdiff, Finset.inter_univ, card_univ, hA]
  · intro x hx y hy hxy
    by_contra hne
    have hxA : x ∉ A := (mem_sdiff.mp hx).2
    change insert x A = insert y A at hxy
    have : x ∈ insert y A := by rw [← hxy]; exact mem_insert_self x A
    rcases mem_insert.mp this with h | h
    · exact hne h
    · exact hxA h

set_option maxHeartbeats 1000000 in
lemma w493_pair_eq {X : Type} [Fintype X] [DecidableEq X]
    {S : Finset (Finset X)} {w : ℕ} (hS : ∀ A ∈ S, A.card = w) :
    ((S ×ˢ powersetCard (w + 1) (univ : Finset X)).filter
        (fun q => q.1 ⊆ q.2)).card =
      (Fintype.card X - w) * S.card := by
  rw [card_filter, sum_product]
  rw [Finset.sum_congr rfl (fun A hA => by
    rw [← card_filter, w493_card_extend (hS A hA)] : ∀ A ∈ S,
      (∑ B ∈ powersetCard (w + 1) (univ : Finset X), if A ⊆ B then 1 else 0) =
        Fintype.card X - w)]
  rw [sum_const, smul_eq_mul, mul_comm]

set_option maxHeartbeats 1000000 in
lemma w493_pair_le {X : Type} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {w : ℕ} :
    (((powersetCard w (univ : Finset X)).filter (Audit.A8808.koHit H) ×ˢ
        powersetCard (w + 1) (univ : Finset X)).filter
        (fun q => q.1 ⊆ q.2)).card ≤
      (w + 1) * ((powersetCard (w + 1) (univ : Finset X)).filter
        (Audit.A8808.koHit H)).card := by
  set Gw := (powersetCard w (univ : Finset X)).filter (Audit.A8808.koHit H) with hGw
  set Aw1 := powersetCard (w + 1) (univ : Finset X) with hAw1
  set Gw1 := Aw1.filter (Audit.A8808.koHit H) with hGw1
  have hcard : ((Gw ×ˢ Aw1).filter (fun q => q.1 ⊆ q.2)).card =
      ∑ B ∈ Aw1, (Gw.filter (fun A => A ⊆ B)).card := by
    rw [card_filter, sum_product_right]
    apply sum_congr rfl
    intro B _
    rw [card_filter]
  rw [hcard]
  calc ∑ B ∈ Aw1, (Gw.filter (fun A => A ⊆ B)).card
      ≤ ∑ B ∈ Aw1, (if Audit.A8808.koHit H B then w + 1 else 0) := by
        apply sum_le_sum
        intro B hB
        by_cases hgood : Audit.A8808.koHit H B
        · rw [if_pos hgood]
          have hsub : Gw.filter (fun A => A ⊆ B) ⊆ powersetCard w B := by
            intro A hA
            rw [mem_filter] at hA
            rw [mem_powersetCard]
            refine ⟨hA.2, ?_⟩
            have := (mem_filter.mp hA.1).1
            exact (mem_powersetCard.mp this).2
          calc (Gw.filter (fun A => A ⊆ B)).card
              ≤ (powersetCard w B).card := card_le_card hsub
            _ = B.card.choose w := card_powersetCard w B
            _ = w + 1 := by
                have hBcard : B.card = w + 1 :=
                  (mem_powersetCard.mp hB).2
                rw [hBcard, Nat.choose_succ_self_right]
        · rw [if_neg hgood]
          have hempty : Gw.filter (fun A => A ⊆ B) = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro A hA
            rw [mem_filter] at hA
            apply hgood
            obtain ⟨e, heH, heA⟩ := (mem_filter.mp hA.1).2
            exact ⟨e, heH, heA.trans hA.2⟩
          rw [hempty, card_empty]
    _ = ∑ B ∈ Gw1, (w + 1) := by rw [← sum_filter]
    _ = (w + 1) * Gw1.card := by
        rw [sum_const, smul_eq_mul, mul_comm]

set_option maxHeartbeats 1000000 in
lemma w493_ratio_step {X : Type} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) {w : ℕ} (hw : w < Fintype.card X) :
    w493_ratio H w ≤ w493_ratio H (w + 1) := by
  set n := Fintype.card X with hn
  set Gw := ((powersetCard w (univ : Finset X)).filter (Audit.A8808.koHit H)).card with hGw
  set Aw := (powersetCard w (univ : Finset X)).card with hAw
  set Gw1 := ((powersetCard (w + 1) (univ : Finset X)).filter
    (Audit.A8808.koHit H)).card with hGw1
  set Aw1 := (powersetCard (w + 1) (univ : Finset X)).card with hAw1
  have hAwpos : 0 < Aw := by
    rw [hAw, card_powersetCard, card_univ]
    exact Nat.choose_pos (le_of_lt hw)
  have hAw1pos : 0 < Aw1 := by
    rw [hAw1, card_powersetCard, card_univ]
    exact Nat.choose_pos hw
  have hineq : (n - w) * Gw ≤ (w + 1) * Gw1 := by
    have h1 := w493_pair_le (H := H) (w := w)
    have h2 := w493_pair_eq (S :=
      (powersetCard w (univ : Finset X)).filter (Audit.A8808.koHit H)) (w := w)
      (fun A hA => (mem_powersetCard.mp (mem_filter.mp hA).1).2)
    show (Fintype.card X - w) *
          ((powersetCard w (univ : Finset X)).filter
            (Audit.A8808.koHit H)).card ≤
        (w + 1) * ((powersetCard (w + 1) (univ : Finset X)).filter
          (Audit.A8808.koHit H)).card
    rw [← h2]
    exact h1
  have htotal : (n - w) * Aw = (w + 1) * Aw1 := by
    have h1 := w493_pair_eq (S := powersetCard w (univ : Finset X)) (w := w)
      (fun A hA => (mem_powersetCard.mp hA).2)
    have h2 : ((powersetCard w (univ : Finset X) ×ˢ powersetCard (w + 1) (univ : Finset X)).filter
        (fun q => q.1 ⊆ q.2)).card = (w + 1) * Aw1 := by
      rw [card_filter, sum_product_right]
      have hinner : ∀ B ∈ powersetCard (w + 1) (univ : Finset X),
          (∑ A ∈ powersetCard w (univ : Finset X), if A ⊆ B then 1 else 0) = w + 1 := by
        intro B hB
        rw [← card_filter]
        have hsub : (powersetCard w (univ : Finset X)).filter (fun A => A ⊆ B) =
            powersetCard w B := by
          ext A
          simp [mem_powersetCard, and_comm, and_left_comm]
        rw [hsub, card_powersetCard, (mem_powersetCard.mp hB).2,
          Nat.choose_succ_self_right]
      rw [sum_congr rfl hinner, sum_const, smul_eq_mul, mul_comm]
    show (Fintype.card X - w) * (powersetCard w (univ : Finset X)).card =
        (w + 1) * Aw1
    rw [← h1]
    exact h2
  have hcross : Gw * Aw1 ≤ Gw1 * Aw := by
    have hpos : 0 < n - w := Nat.sub_pos_of_lt hw
    have h3 : (n - w) * (Gw * Aw1) ≤ (n - w) * (Gw1 * Aw) := by
      calc (n - w) * (Gw * Aw1) = ((n - w) * Gw) * Aw1 := by ring
        _ ≤ ((w + 1) * Gw1) * Aw1 :=
            Nat.mul_le_mul_right Aw1 hineq
        _ = Gw1 * ((w + 1) * Aw1) := by ring
        _ = Gw1 * ((n - w) * Aw) := by rw [← htotal]
        _ = (n - w) * (Gw1 * Aw) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hpos
  unfold w493_ratio
  rw [div_le_div_iff₀ (by exact_mod_cast hAwpos) (by exact_mod_cast hAw1pos)]
  exact_mod_cast hcross

set_option maxHeartbeats 1000000 in
lemma w493_ratio_mono {X : Type} [Fintype X] [DecidableEq X]
    (H : Finset (Finset X)) {w v : ℕ} (hwv : w ≤ v)
    (hv : v ≤ Fintype.card X) :
    w493_ratio H w ≤ w493_ratio H v := by
  induction v, hwv using Nat.le_induction with
  | base => exact le_rfl
  | succ m hwm ih =>
      exact le_trans (ih (le_trans (Nat.le_succ m) hv))
        (w493_ratio_step H (by omega))

set_option maxHeartbeats 1000000 in
lemma w493_powersetCard_card_pos {X : Type} [Fintype X] [DecidableEq X]
    {w : ℕ} (hw : w ≤ Fintype.card X) :
    0 < (powersetCard w (univ : Finset X)).card := by
  rw [card_powersetCard, card_univ]
  exact Nat.choose_pos hw

set_option maxHeartbeats 1000000 in
lemma w493_ratio_of_mul {X : Type} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {w : ℕ} (hw : w ≤ Fintype.card X)
    {c : ℝ}
    (h : c * ((powersetCard w (univ : Finset X)).card : ℝ) ≤
      (((powersetCard w (univ : Finset X)).filter (Audit.A8808.koHit H)).card : ℝ)) :
    c ≤ w493_ratio H w := by
  unfold w493_ratio
  rw [le_div_iff₀ (by exact_mod_cast w493_powersetCard_card_pos hw)]
  linarith [h]

set_option maxHeartbeats 1000000 in
lemma w493_mul_of_ratio {X : Type} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {w : ℕ} (hw : w ≤ Fintype.card X)
    {c : ℝ} (h : c ≤ w493_ratio H w) :
    c * ((powersetCard w (univ : Finset X)).card : ℝ) ≤
      (((powersetCard w (univ : Finset X)).filter (Audit.A8808.koHit H)).card : ℝ) := by
  unfold w493_ratio at h
  rw [le_div_iff₀ (by exact_mod_cast w493_powersetCard_card_pos hw)] at h
  linarith [h]

set_option maxHeartbeats 1000000 in
theorem solution : Audit.A8808.claim_3 ↔ Audit.A8808s3.claim_1 := by
  constructor
  · rintro ⟨L, hL, hor⟩
    have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ (ℓ : ℕ), 2 ≤ ℓ → N ≤ ℓ →
        ∀ (X : Type) [Fintype X] [DecidableEq X]
          (H : Finset (Finset X)) (p : ℝ),
          0 ≤ p → p ≤ 1 → H.Nonempty →
          (∀ e ∈ H, e.card ≤ ℓ) →
          (¬ ∃ G : Finset (Finset X),
            (∀ e ∈ H, ∃ s ∈ G, s ⊆ e) ∧
            (∑ s ∈ G, p ^ s.card) ≤ (1 / 2 : ℝ)) →
          (1 - (1 / 2 : ℝ) ^ k) *
              ((powersetCard
                (min (Fintype.card X)
                  ⌈L * p * Real.logb 2 (ℓ : ℝ) * (Fintype.card X : ℝ)⌉₊)
                (univ : Finset X)).card : ℝ) ≤
            (((powersetCard
                (min (Fintype.card X)
                  ⌈L * p * Real.logb 2 (ℓ : ℝ) * (Fintype.card X : ℝ)⌉₊)
                (univ : Finset X)).filter (Audit.A8808.koHit H)).card : ℝ) := by
      intro k
      by_cases hk : k = 0
      · refine ⟨0, fun ℓ _ _ X _ _ H p _ _ _ _ _ => ?_⟩
        subst hk
        simp
      · obtain ⟨l0, hl0⟩ := hor ((1 / 2 : ℝ) ^ k) (by positivity)
        refine ⟨⌈l0⌉₊, fun ℓ hℓ2 hℓN X _ _ H p hp0 hp1 hHne hbound
          hsmall => ?_⟩
        have hl0le : l0 ≤ (ℓ : ℝ) :=
          le_trans (Nat.le_ceil l0) (by exact_mod_cast hℓN)
        have h := hl0 (ℓ : ℝ) (by exact_mod_cast hℓ2) hl0le X H p hp0 hp1
          hHne
          (fun e he => by
            exact_mod_cast hbound e he)
          (fun hko => hsmall (by
            obtain ⟨G, hcov, hsum⟩ := hko
            exact ⟨G, fun e he => hcov e he, hsum⟩))
        simpa [Audit.A8808.koSamples, Audit.A8808.koSize] using h
    choose N hN using hex
    set M : ℕ → ℕ := fun k => if k = 0 then 0 else N k + k with hM
    set εseq : ℕ → ℝ := fun ℓ =>
      (1 / 2 : ℝ) ^ (Nat.findGreatest (fun k => M k ≤ ℓ) ℓ) with hεseq
    have hεtend : Filter.Tendsto εseq Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 / 2 : ℝ) ^ K < ε :=
        exists_pow_lt_of_lt_one hε (by norm_num)
      refine ⟨max (M K) K, fun ℓ hℓ => ?_⟩
      have hKℓ : K ≤ ℓ := le_trans (le_max_right _ _) hℓ
      have hMK : M K ≤ ℓ := le_trans (le_max_left _ _) hℓ
      have hge : K ≤ Nat.findGreatest (fun k => M k ≤ ℓ) ℓ :=
        Nat.le_findGreatest hKℓ hMK
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc εseq ℓ ≤ (1 / 2 : ℝ) ^ K :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
        _ < ε := hK
    set C : ℝ := max 2 (2 / L) with hC
    have hC2 : 2 ≤ C := le_max_left _ _
    have hCL : 2 / L ≤ C := le_max_right _ _
    have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hC2
    refine ⟨C * L / Real.log 2, by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity, εseq, hεtend, ?_⟩
    intro ℓ hℓ2 X _ _ p hp0 hp1 H hHne hbound hsmall
    set n := Fintype.card X with hn
    set k := Nat.findGreatest (fun k => M k ≤ ℓ) ℓ with hk
    set t : ℝ := L * p * Real.logb 2 (ℓ : ℝ) * (n : ℝ) with ht
    set mo : ℕ := min n ⌈t⌉₊ with hmo
    set ms : ℕ := min n ⌊C * t⌋₊ with hms
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have harg : (C * L / Real.log 2) * p * Real.log (ℓ : ℝ) * (n : ℝ) =
        C * t := by
      rw [ht, Real.logb]
      field_simp [ne_of_gt hlog2pos]
    have hgoal : 1 - εseq ℓ ≤ w493_ratio H ms := by
      by_cases hempty : ∅ ∈ H
      · have hfilter : (powersetCard ms (univ : Finset X)).filter
            (Audit.A8808.koHit H) = powersetCard ms (univ : Finset X) := by
          rw [filter_true_of_mem]
          intro A _
          exact ⟨∅, hempty, empty_subset A⟩
        unfold w493_ratio
        rw [hfilter, div_self (by
          exact_mod_cast ne_of_gt (w493_powersetCard_card_pos
            (min_le_left n _)))]
        have h0 : (0 : ℝ) ≤ εseq ℓ := by
          unfold εseq
          positivity
        exact sub_le_self 1 h0
      by_cases hk0 : k = 0
      · have hε1 : εseq ℓ = 1 := by
          rw [hεseq]
          dsimp only []
          rw [← hk, hk0]
          norm_num
        rw [hε1]
        have hnn : 0 ≤ w493_ratio H ms := by
          unfold w493_ratio
          positivity
        linarith
      have hMk : M k ≤ ℓ := by
        rw [hk]
        exact Nat.findGreatest_spec (P := fun k => M k ≤ ℓ) (Nat.zero_le ℓ) (by
          show M 0 ≤ ℓ
          rw [show M 0 = 0 from rfl]
          exact Nat.zero_le ℓ)
      have hNk : N k ≤ ℓ := by
        have : M k = N k + k := by simp [hM, hk0]
        omega
      have horig := hN k ℓ hℓ2 hNk X H p hp0 hp1 hHne hbound hsmall
      have hratio_o : 1 - εseq ℓ ≤ w493_ratio H mo := by
        apply w493_ratio_of_mul (min_le_left n _)
        have hεk : εseq ℓ = (1 / 2 : ℝ) ^ k := rfl
        rw [hεk]
        simpa [← hn, ← ht, ← hmo] using horig
      by_cases hsize : mo ≤ ms
      · exact le_trans hratio_o
          (w493_ratio_mono H hsize (min_le_left n _))
      · exfalso
        have hmsmo : ms < mo := Nat.lt_of_not_ge hsize
        have hfloorceil : ⌊C * t⌋₊ < ⌈t⌉₊ := by
          by_contra hcon
          push_neg at hcon
          exact absurd (min_le_min le_rfl hcon) (not_le_of_gt hmsmo)
        have hlogb1 : 1 ≤ Real.logb 2 (ℓ : ℝ) := by
          have h := (Real.logb_le_logb (y := (ℓ : ℝ)) (by norm_num : (1 : ℝ) < 2)
            (by norm_num : (0 : ℝ) < 2)
            (by exact_mod_cast (by omega : 0 < ℓ))).mpr
            (by exact_mod_cast hℓ2)
          rwa [Real.logb_self_eq_one (by norm_num)] at h
        have ht0 : 0 ≤ t := by
          rw [ht]
          have hlogbnn : 0 ≤ Real.logb 2 (ℓ : ℝ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ ℓ))
          positivity
        have hCt1 : C * t < 1 := by
          by_cases ht1 : 1 ≤ t
          · exfalso
            have hceil : (⌈t⌉₊ : ℝ) ≤ C * t := by
              have h1 : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
              nlinarith [hC2, ht1, ht0]
            have h2 : ⌈t⌉₊ ≤ ⌊C * t⌋₊ := Nat.le_floor hceil
            omega
          · push_neg at ht1
            have hceil1 : ⌈t⌉₊ ≤ 1 := Nat.ceil_le.mpr (le_of_lt ht1)
            by_contra hcon
            push_neg at hcon
            have hfloor1 : 1 ≤ ⌊C * t⌋₊ := Nat.le_floor (by
              simpa using hcon)
            omega
        have hpn : (n : ℝ) * p < 1 / 2 := by
          have hLpn : L * p * (n : ℝ) ≤ t := by
            have heq : t = (L * p * (n : ℝ)) * Real.logb 2 (ℓ : ℝ) := by
              rw [ht]; ring
            rw [heq]
            have hnn : 0 ≤ L * p * (n : ℝ) := by positivity
            calc L * p * (n : ℝ) = (L * p * (n : ℝ)) * 1 := by ring
              _ ≤ (L * p * (n : ℝ)) * Real.logb 2 (ℓ : ℝ) :=
                  mul_le_mul_of_nonneg_left hlogb1 hnn
          have hCLt : (2 / L) * t ≤ C * t :=
            mul_le_mul_of_nonneg_right hCL ht0
          have htL : t < L / 2 := by
            have h1 : (2 / L) * t < 1 := lt_of_le_of_lt hCLt hCt1
            rw [div_mul_eq_mul_div, div_lt_one hL] at h1
            linarith
          have h2 : L * ((n : ℝ) * p) < L * (1 / 2) := by
            have : L * ((n : ℝ) * p) = L * p * (n : ℝ) := by ring
            rw [this]
            linarith [hLpn, htL]
          exact lt_of_mul_lt_mul_left h2 (le_of_lt hL)
        apply hsmall
        refine ⟨powersetCard 1 (univ : Finset X), ?_, ?_⟩
        · intro e he
          have hene : e ≠ ∅ := fun h => hempty (h ▸ he)
          obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty hene
          exact ⟨{x}, by simp [mem_powersetCard], by
            rw [singleton_subset_iff]; exact hx⟩
        · have hsum : (∑ s ∈ powersetCard 1 (univ : Finset X), p ^ s.card) =
              (n : ℝ) * p := by
            rw [sum_congr rfl (fun s hs => by
              rw [(mem_powersetCard.mp hs).2, pow_one] :
              ∀ s ∈ powersetCard 1 (univ : Finset X), p ^ s.card = p)]
            rw [sum_const, card_powersetCard, card_univ, Nat.choose_one_right]
            simp [nsmul_eq_mul, hn]
          rw [hsum]
          linarith [hpn]
    dsimp only []
    rw [harg, ← hms]
    have hall : (Finset.powerset (univ : Finset X)).filter
        (fun A => A.card = ms) = powersetCard ms (univ : Finset X) := by
      ext A
      simp [mem_powersetCard, and_comm]
    have hgood : (powersetCard ms (univ : Finset X)).filter
        (fun A => ∃ e ∈ H, e ⊆ A) =
        (powersetCard ms (univ : Finset X)).filter
          (Audit.A8808.koHit H) := by
      ext A
      simp [Audit.A8808.koHit]
    rw [hall, hgood]
    unfold w493_ratio at hgoal
    exact hgoal
  · rintro ⟨L', hL', εseq, hεtend, hε'⟩
    refine ⟨2 * L', by linarith, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hεtend) ε hε
    refine ⟨max 2 (N : ℝ), fun l hl2 hlmax X _ _ H p hp0 hp1 hHne
      hbound hsmall => ?_⟩
    have hlN : (N : ℝ) ≤ l := le_trans (le_max_right 2 (N : ℝ)) hlmax
    set ℓ : ℕ := ⌈l⌉₊ with hℓdef
    have hℓ2 : 2 ≤ ℓ := by
      have h := Nat.ceil_mono hl2
      simpa [hℓdef] using h
    have hℓN : N ≤ ℓ := by
      have h := Nat.ceil_mono hlN
      simpa [hℓdef] using h
    have hbound' : ∀ e ∈ H, e.card ≤ ℓ := by
      intro e he
      have h1 : (e.card : ℝ) ≤ l := hbound e he
      have h2 : (e.card : ℝ) ≤ (ℓ : ℝ) :=
        le_trans h1 (Nat.le_ceil l)
      exact_mod_cast h2
    have hsmall' : ¬ ∃ G : Finset (Finset X),
        (∀ e ∈ H, ∃ s ∈ G, s ⊆ e) ∧
        (∑ s ∈ G, p ^ s.card) ≤ (1 / 2 : ℝ) := by
      rintro ⟨G, hcov, hsum⟩
      exact hsmall ⟨G, fun e he => hcov e he, hsum⟩
    have hs := hε' ℓ hℓ2 X p hp0 hp1 H hHne hbound' hsmall'
    set n := Fintype.card X with hn
    set ms : ℕ := min n ⌊L' * p * Real.log (ℓ : ℝ) * (n : ℝ)⌋₊ with hms
    set mo : ℕ := min n ⌈2 * L' * p * Real.logb 2 l * (n : ℝ)⌉₊ with hmo
    have hs' : 1 - εseq ℓ ≤ w493_ratio H ms := by
      dsimp only [] at hs
      have hall : (Finset.powerset (univ : Finset X)).filter
          (fun A => A.card = ms) = powersetCard ms (univ : Finset X) := by
        ext A
        simp [mem_powersetCard, and_comm]
      have hgood : (powersetCard ms (univ : Finset X)).filter
          (fun A => ∃ e ∈ H, e ⊆ A) =
          (powersetCard ms (univ : Finset X)).filter
            (Audit.A8808.koHit H) := by
        ext A
        simp [Audit.A8808.koHit]
      rw [hall, hgood] at hs
      unfold w493_ratio
      exact hs
    have hεℓ : εseq ℓ < ε := by
      have h := hN ℓ hℓN
      rw [dist_zero_right] at h
      exact lt_of_abs_lt h
    have hlogineq : Real.log (ℓ : ℝ) ≤ 2 * Real.logb 2 l := by
      have hlpos : 0 < l := lt_of_lt_of_le (by norm_num) hl2
      have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
      have hℓle : (ℓ : ℝ) ≤ 2 * l := by
        have h1 : (ℓ : ℝ) < l + 1 := Nat.ceil_lt_add_one (le_of_lt hlpos)
        linarith
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2lt1 : Real.log 2 < 1 :=
        lt_trans Real.log_two_lt_d9 (by norm_num)
      have hlogle : Real.log 2 ≤ Real.log l :=
        Real.log_le_log (by norm_num) hl2
      calc Real.log (ℓ : ℝ) ≤ Real.log (2 * l) :=
            Real.log_le_log hℓpos hℓle
        _ = Real.log 2 + Real.log l := by
            rw [Real.log_mul (by norm_num) (ne_of_gt hlpos)]
        _ ≤ 2 * Real.logb 2 l := by
            rw [Real.logb, show 2 * (Real.log l / Real.log 2) =
              (2 * Real.log l) / Real.log 2 from by ring,
              le_div_iff₀ hlog2pos]
            have h1 : (Real.log 2 + Real.log l) * Real.log 2 ≤
                (Real.log l + Real.log l) * 1 :=
              mul_le_mul (by linarith) (le_of_lt hlog2lt1)
                (le_of_lt hlog2pos) (by
                  have : 0 ≤ Real.log l :=
                    le_trans (le_of_lt hlog2pos) hlogle
                  linarith)
            linarith
    have hsize : ms ≤ mo := by
      apply min_le_min le_rfl
      have harg : L' * p * Real.log (ℓ : ℝ) * (n : ℝ) ≤
          2 * L' * p * Real.logb 2 l * (n : ℝ) := by
        have hnn : 0 ≤ L' * p * (n : ℝ) := by positivity
        have heq1 : L' * p * Real.log (ℓ : ℝ) * (n : ℝ) =
            (L' * p * (n : ℝ)) * Real.log (ℓ : ℝ) := by ring
        have heq2 : 2 * L' * p * Real.logb 2 l * (n : ℝ) =
            (L' * p * (n : ℝ)) * (2 * Real.logb 2 l) := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left hlogineq hnn
      exact le_trans (Nat.floor_le_ceil _) (Nat.ceil_mono harg)
    have hratio : 1 - ε ≤ w493_ratio H mo :=
      le_trans (by linarith [hεℓ])
        (le_trans hs' (w493_ratio_mono H hsize (min_le_left n _)))
    have hmul := w493_mul_of_ratio (min_le_left n _) hratio
    dsimp only []
    exact hmul

end Sub.S9415
