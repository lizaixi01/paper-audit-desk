import Mathlib
import Audit.A5249

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5966

open scoped Classical

theorem p4_roundDiff {α : Type*} (S T : Finset α) (hS : S.Nonempty) (hT : T.Nonempty)
    (nu l : α → ℝ) (gamma : ℝ) (a : α) (haS : a ∈ S) (haT : a ∈ T)
    (hmin : ∀ i ∈ S, l a ≤ l i) (h : ∀ i, |l i - nu i| ≤ gamma) :
    (T.image nu).min' (hT.image nu) - (S.image nu).min' (hS.image nu) ≤ 2 * gamma := by
  have hmT : (T.image nu).min' (hT.image nu) ≤ nu a := by
    apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨a, haT, rfl⟩
  have hmS : l a - gamma ≤ (S.image nu).min' (hS.image nu) := by
    apply Finset.le_min'
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hiabs := h i
      rw [abs_le] at hiabs
      have hle := hmin i hi
      linarith
  have hnu : nu a ≤ l a + gamma := by
    have := h a
    rw [abs_le] at this
    linarith
  linarith

theorem p4_armBdd {l : ℕ → ℝ} {nu : ℝ} (hl : Filter.Tendsto l Filter.atTop (nhds nu)) (t : ℕ) :
    BddAbove {r : ℝ | ∃ tau : ℕ, max 1 t ≤ tau ∧ r = |l tau - nu|} := by
  have hb := Metric.isBounded_range_of_tendsto l hl
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨C + |nu|, ?_⟩
  rintro r ⟨tau, htau, rfl⟩
  have hnorm := hC (l tau) ⟨tau, rfl⟩
  rw [Real.norm_eq_abs] at hnorm
  have h1 : l tau - nu ≤ |l tau| + |nu| := by
    have h2 := le_abs_self (l tau)
    have h3 := neg_le_abs nu
    linarith
  have h2 : nu - l tau ≤ |l tau| + |nu| := by
    have h3 := le_abs_self nu
    have h4 := neg_le_abs (l tau)
    linarith
  calc |l tau - nu| ≤ |l tau| + |nu| := abs_sub_le_iff.mpr ⟨h1, h2⟩
    _ ≤ C + |nu| := by linarith

theorem p4_armAnti {l : ℕ → ℝ} {nu : ℝ} (hl : Filter.Tendsto l Filter.atTop (nhds nu))
    {t u : ℕ} (htu : t ≤ u) :
    Audit.A5249.armGamma l nu u ≤ Audit.A5249.armGamma l nu t := by
  unfold Audit.A5249.armGamma
  apply Real.sSup_le
  · rintro r ⟨tau, htau, rfl⟩
    apply le_csSup (p4_armBdd hl t)
    exact ⟨tau, le_trans (max_le_max le_rfl htu) htau, rfl⟩
  · apply Real.sSup_nonneg
    rintro r ⟨tau, htau, rfl⟩
    exact abs_nonneg _

theorem p4_gammaAnti {n : ℕ} (hn0 : 0 < n) (l : Fin n → ℕ → ℝ) (nu : Fin n → ℝ)
    (hl : ∀ i, Filter.Tendsto (l i) Filter.atTop (nhds (nu i))) {t u : ℕ} (htu : t ≤ u) :
    Audit.A5249.gammaBar hn0 l nu u ≤ Audit.A5249.gammaBar hn0 l nu t := by
  unfold Audit.A5249.gammaBar
  apply (Finset.sup'_le_iff _ _).mpr
  intro i hi
  exact (p4_armAnti (hl i) htu).trans
    (Finset.le_sup' (fun j : Fin n => Audit.A5249.armGamma (l j) (nu j) t) hi)

theorem p4_telescope (m : ℕ → ℝ) : ∀ r : ℕ,
    m r - m 0 = ∑ k ∈ Finset.range r, (m (k + 1) - m k)
  | 0 => by simp
  | r + 1 => by
      rw [Finset.sum_range_succ, ← p4_telescope m r]
      ring
theorem p4_absLe {n : ℕ} (hn0 : 0 < n) (l : Fin n → ℕ → ℝ) (nu : Fin n → ℝ)
    (hl : ∀ i, Filter.Tendsto (l i) Filter.atTop (nhds (nu i))) (t : ℕ) (ht : 1 ≤ t) (i : Fin n) :
    |l i t - nu i| ≤ Audit.A5249.gammaBar hn0 l nu t := by
  have hmem : |l i t - nu i| ∈
      {r : ℝ | ∃ tau : ℕ, max 1 t ≤ tau ∧ r = |l i tau - nu i|} := by
    refine ⟨t, ?_, rfl⟩
    exact le_of_eq (max_eq_right ht)
  have hle := le_csSup (p4_armBdd (hl i) t) hmem
  exact hle.trans (Finset.le_sup'
    (fun j : Fin n => Audit.A5249.armGamma (l j) (nu j) t) (Finset.mem_univ i))

theorem p4_shPullsGe {n : ℕ} (hn : 2 ≤ n) {l : Fin n → ℕ → ℝ} {B : ℕ}
    {S : ℕ → Finset (Fin n)} (hS : Audit.A5249.IsSHRun hn l B S) (k : ℕ) :
    B / (n * Nat.clog 2 n) ≤ Audit.A5249.shCumPulls B S k := by
  unfold Audit.A5249.shCumPulls
  have hclog : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have hcard0 : (S 0).card ≤ n := by rw [hS.1]; simp
  have hcpos : 0 < (S 0).card * Nat.clog 2 n := by
    have h2 : 0 < (S 0).card := by
      rw [hS.1]
      simpa using Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hn
    exact Nat.mul_pos h2 hclog
  have h0 : (S 0).card = n := by rw [hS.1]; simp
  have hterm : B / ((S 0).card * Nat.clog 2 n) = B / (n * Nat.clog 2 n) := by rw [h0]
  have hsingle := Finset.single_le_sum (s := Finset.range (k + 1))
    (f := fun j => B / ((S j).card * Nat.clog 2 n)) (fun j hj => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.succ_pos k))
  simpa [hterm] using hsingle

theorem p4_minSurvives {n : ℕ} (hn : 2 ≤ n) {l : Fin n → ℕ → ℝ} {B : ℕ}
    {S : ℕ → Finset (Fin n)} (hS : Audit.A5249.IsSHRun hn l B S) {k : ℕ}
    (hk : k < Nat.clog 2 n) :
    ∃ a ∈ S k, (∀ i ∈ S k, l a (Audit.A5249.shCumPulls B S k) ≤ l i (Audit.A5249.shCumPulls B S k)) ∧
      a ∈ S (k + 1) := by
  obtain ⟨hcard, sigma, hsorted, hfilter⟩ := hS.2 k hk
  have hSne : (S k).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image (S k) (fun i => l i (Audit.A5249.shCumPulls B S k)) hSne
  let mid : Fin (S k).card := ⟨(S k).card / 2 - 1, by omega⟩
  have hmed_mem : (sigma mid).1 ∈ S k := (sigma mid).2
  have hale : l a (Audit.A5249.shCumPulls B S k) ≤ l (sigma mid).1 (Audit.A5249.shCumPulls B S k) :=
    hamin _ hmed_mem
  refine ⟨a, haS, hamin, ?_⟩
  rw [hfilter]
  exact Finset.mem_filter.mpr ⟨haS, hale⟩
theorem prove_claim_4 : Audit.A5249.claim_4 := by
  classical
  intro n hn B l nu hl hnu
  dsimp only
  constructor
  · intro hB S iSH hS hlast
    let clog : ℕ := Nat.clog 2 n
    let hn0 : 0 < n := by omega
    let t0 : ℕ := B / (n * clog)
    let gamma : ℝ := Audit.A5249.gammaBar hn0 l nu t0
    have hclog : 0 < clog := Nat.clog_pos (by norm_num) (by omega)
    have hden : 0 < n * clog := Nat.mul_pos hn0 hclog
    have ht0 : 1 ≤ t0 := by
      dsimp [t0]
      exact Nat.div_pos hB hden
    have hSne : ∀ k ≤ clog, (S k).Nonempty := by
      intro k hk
      rcases lt_or_eq_of_le hk with hlt | heq
      · obtain ⟨hcard, sigma, hs, hf⟩ := hS.2 k hlt
        exact Finset.card_pos.mp (by omega)
      · subst k
        rw [hlast]
        exact ⟨iSH, by simp⟩
    let m : ℕ → ℝ := fun k =>
      if h : k ≤ clog then ((S k).image nu).min' ((hSne k h).image nu) else 0
    have hm0 : m 0 = nu ⟨0, hn0⟩ := by
      have hS0 : S 0 = Finset.univ := hS.1
      have hnu0 : ((S 0).image nu).min' ((hSne 0 (by omega)).image nu) = nu ⟨0, hn0⟩ := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(⟨0, hn0⟩ : Fin n), by rw [hS0]; exact Finset.mem_univ _, rfl⟩)
        · apply Finset.le_min'
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact hnu i
      simpa [m, hS0] using hnu0
    have hmclog : m clog = nu iSH := by
      change (if h : clog ≤ clog then ((S clog).image nu).min' ((hSne clog h).image nu) else 0) = nu iSH
      rw [dif_pos (le_refl clog)]
      apply le_antisymm
      · apply Finset.min'_le
        exact Finset.mem_image.mpr ⟨iSH, by rw [hlast]; simp, rfl⟩
      · apply Finset.le_min'
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        rw [hlast] at hj
        simp at hj
        subst j
        exact le_rfl
    have hstep : ∀ k < clog, m (k + 1) - m k ≤ 2 * gamma := by
      intro k hk
      have hk0 : k ≤ clog := le_of_lt hk
      have hk1 : k + 1 ≤ clog := by omega
      obtain ⟨a, haS, hamin, haT⟩ := p4_minSurvives hn hS hk
      have hmk : m k = ((S k).image nu).min' ((hSne k hk0).image nu) := by
        change (if h : k ≤ clog then ((S k).image nu).min' ((hSne k h).image nu) else 0) = _
        rw [dif_pos hk0]
      have hmk1 : m (k + 1) = ((S (k + 1)).image nu).min' ((hSne (k + 1) hk1).image nu) := by
        change (if h : k + 1 ≤ clog then ((S (k + 1)).image nu).min' ((hSne (k + 1) h).image nu) else 0) = _
        rw [dif_pos hk1]
      have hRge : t0 ≤ Audit.A5249.shCumPulls B S k := by
        dsimp [t0, clog]
        exact p4_shPullsGe hn hS k
      have hR1 : 1 ≤ Audit.A5249.shCumPulls B S k := le_trans ht0 hRge
      have hround := p4_roundDiff (S k) (S (k + 1)) (hSne k hk0) (hSne (k + 1) hk1)
        nu (fun i => l i (Audit.A5249.shCumPulls B S k)) gamma a haS haT hamin
        (fun i => (p4_absLe hn0 l nu hl (Audit.A5249.shCumPulls B S k) hR1 i).trans
          (p4_gammaAnti hn0 l nu hl hRge))
      rw [hmk1, hmk]
      exact hround
    have hsum : (∑ k ∈ Finset.range clog, (m (k + 1) - m k)) ≤
        ∑ k ∈ Finset.range clog, (2 * gamma) := by
      apply Finset.sum_le_sum
      intro k hk
      exact hstep k (Finset.mem_range.mp hk)
    have htelescope := p4_telescope m clog
    have hmain : m clog - m 0 ≤ (clog : ℝ) * (2 * gamma) := by
      rw [htelescope]
      calc (∑ k ∈ Finset.range clog, (m (k + 1) - m k))
          ≤ ∑ k ∈ Finset.range clog, (2 * gamma) := hsum
        _ = (clog : ℝ) * (2 * gamma) := by simp
    rw [hmclog, hm0] at hmain
    dsimp [gamma, t0, clog] at hmain ⊢
    linarith
  · intro hdvd hBn iU hout
    have hn0 : 0 < n := by omega
    have ht : 1 ≤ B / n := Nat.div_pos hBn hn0
    let gamma : ℝ := Audit.A5249.gammaBar hn0 l nu (B / n)
    have hiU := p4_absLe hn0 l nu hl (B / n) ht iU
    have h0 := p4_absLe hn0 l nu hl (B / n) ht ⟨0, hn0⟩
    rw [abs_le] at hiU h0
    have hle := hout ⟨0, hn0⟩
    constructor
    · linarith
    · linarith

end Sub.S5966
