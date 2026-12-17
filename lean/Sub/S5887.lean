import Mathlib
import Audit.A5249

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5887

open scoped Classical

theorem solution : Audit.A5249.claim_3 := by
  intro n hn B hdiv hBn nu hnu hmono
  let T : ℕ := B / n
  let alpha : ℝ := (nu ⟨1, by omega⟩ - nu ⟨0, by omega⟩) / 2
  let nuMax : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun i => nu i)
  let C : ℝ := nuMax + alpha + 1
  let l : Fin n → ℕ → ℝ := fun i t => if t ≤ T then C else nu i
  have hnpos : 0 < n := by omega
  have hT1 : 1 ≤ T := by dsimp [T]; exact Nat.div_pos hBn hnpos
  have halpha : 0 < alpha := by dsimp [alpha]; linarith
  have hnuMax : ∀ i : Fin n, nu i ≤ nuMax := by
    intro i
    exact Finset.le_sup' (f := fun i : Fin n => nu i) (Finset.mem_univ i)
  have hCgt : ∀ i : Fin n, nu i < C := by
    intro i
    have := hnuMax i
    dsimp [C]
    linarith
  have arm_gt_t : ∀ t : ℕ, 1 ≤ t → t ≤ T →
      alpha < Audit.A5249.armGamma (l ⟨1, by omega⟩) (nu ⟨1, by omega⟩) t := by
    intro t ht1 htT
    unfold Audit.A5249.armGamma
    have hmem : C - nu ⟨1, by omega⟩ ∈
        {r : ℝ | ∃ tau : ℕ, max 1 t ≤ tau ∧ r = |l ⟨1, by omega⟩ tau - nu ⟨1, by omega⟩|} := by
      refine ⟨t, ?_, ?_⟩
      · exact le_of_eq (max_eq_right ht1)
      · dsimp [l]
        rw [if_pos htT, abs_of_nonneg]
        linarith [hCgt ⟨1, by omega⟩]
    have hle := le_csSup
      ⟨C - nu ⟨1, by omega⟩, by
        rintro r ⟨τ, hτ, rfl⟩
        dsimp [l]
        split_ifs with h
        · rw [abs_of_nonneg]; linarith [hCgt ⟨1, by omega⟩]
        · simp only [sub_self, abs_zero]; linarith [hCgt ⟨1, by omega⟩]⟩ hmem
    have hgap : alpha < C - nu ⟨1, by omega⟩ := by
      have := hnuMax ⟨1, by omega⟩
      dsimp [C]; linarith
    exact lt_of_lt_of_le hgap hle
  have gamma_gt : ∀ t : ℕ, 1 ≤ t → t ≤ T → alpha < Audit.A5249.gammaBar hnpos l nu t := by
    intro t ht1 htT
    unfold Audit.A5249.gammaBar
    have hle := Finset.le_sup' (f := fun i : Fin n => Audit.A5249.armGamma (l i) (nu i) t)
      (Finset.mem_univ (⟨1, by omega⟩ : Fin n))
    exact lt_of_lt_of_le (arm_gt_t t ht1 htT) hle
  have gamma_zero : ∀ t : ℕ, T < t → Audit.A5249.gammaBar hnpos l nu t = 0 := by
    intro t ht
    unfold Audit.A5249.gammaBar
    have hz : ∀ i : Fin n, Audit.A5249.armGamma (l i) (nu i) t = 0 := by
      intro i
      apply le_antisymm
      · apply Real.sSup_le
        · rintro r ⟨τ, hτ, rfl⟩
          have htτ : t ≤ τ := le_trans (le_max_right 1 t) hτ
          have hTτ : T < τ := lt_of_lt_of_le ht htτ
          simp [l, not_le_of_gt hTτ]
        · norm_num
      · apply le_csSup
        · refine ⟨0, ?_⟩
          rintro r ⟨τ, hτ, rfl⟩
          have htτ : t ≤ τ := le_trans (le_max_right 1 t) hτ
          have hTτ : T < τ := lt_of_lt_of_le ht htτ
          simp [l, not_le_of_gt hTτ]
        · refine ⟨t, ?_, ?_⟩
          · exact le_of_eq (max_eq_right (le_trans hT1 (le_of_lt ht)))
          · simp [l, not_le_of_gt ht]
    simp [hz]

  have gamma_inv : Audit.A5249.gammaBarInv hnpos l nu alpha = T + 1 := by
    unfold Audit.A5249.gammaBarInv
    apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨by omega, ?_⟩
      rw [gamma_zero (T + 1) (Nat.lt_succ_self T)]
      exact le_of_lt halpha
    · have hS : {t : ℕ | 1 ≤ t ∧ Audit.A5249.gammaBar hnpos l nu t ≤ alpha}.Nonempty := by
        refine ⟨T + 1, by omega, ?_⟩
        rw [gamma_zero (T + 1) (Nat.lt_succ_self T)]
        exact le_of_lt halpha
      have hmem := Nat.sInf_mem hS
      by_contra hnot
      have hsle : sInf {t : ℕ | 1 ≤ t ∧ Audit.A5249.gammaBar hnpos l nu t ≤ alpha} ≤ T := by omega
      have h1 : 1 ≤ sInf {t : ℕ | 1 ≤ t ∧ Audit.A5249.gammaBar hnpos l nu t ≤ alpha} := hmem.1
      have hgt := gamma_gt _ h1 hsle
      have hle := hmem.2
      linarith

  refine ⟨l, ?_, ?_⟩
  · intro i
    apply Filter.EventuallyEq.tendsto
    filter_upwards [Filter.eventually_ge_atTop (T + 1)] with t ht
    have htT : ¬ t ≤ T := by omega
    simp [l, htT]
  · intro hB
    refine ⟨⟨1, by omega⟩, ?_, ?_⟩
    · intro j
      simp [l, T]
    · intro h
      have hv := congrArg (fun x : Fin n => x.val) h
      simp at hv

end Sub.S5887
