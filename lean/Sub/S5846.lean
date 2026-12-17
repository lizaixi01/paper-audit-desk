import Mathlib
import Audit.A5249

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5846

open scoped Classical

noncomputable def lBad (i : Fin 2) (t : ℕ) : ℝ :=
  if i = 0 then (if t = 2 then 1 else 0) else (if t = 2 then 1 else 2)

def nuBad : Fin 2 → ℝ := fun i => if i = 0 then 0 else 2

theorem nuBad_mono : Monotone nuBad := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [nuBad] at hij ⊢ <;> linarith

theorem tendsto_lBad (i : Fin 2) : Filter.Tendsto (lBad i) Filter.atTop (nhds (nuBad i)) := by
  apply Filter.EventuallyEq.tendsto
  filter_upwards [Filter.eventually_ge_atTop 3] with t ht
  fin_cases i <;> simp [lBad, nuBad, show t ≠ 2 by omega]

theorem armGamma_le_one (i : Fin 2) :
    Audit.A5249.armGamma (lBad i) (nuBad i) 1 ≤ 1 := by
  apply Real.sSup_le
  · rintro r ⟨τ, hτ, rfl⟩
    fin_cases i <;> simp [lBad, nuBad] <;> split_ifs <;> norm_num
  · norm_num

theorem gammaBar_one_le :
    Audit.A5249.gammaBar (by norm_num : (0:ℕ) < 2) lBad nuBad 1 ≤ 1 := by
  unfold Audit.A5249.gammaBar
  apply (Finset.sup'_le_iff _ _).mpr
  intro i hi
  exact armGamma_le_one i

theorem gammaBarInv_one_le :
    Audit.A5249.gammaBarInv (by norm_num : (0:ℕ) < 2) lBad nuBad 1 ≤ 1 := by
  unfold Audit.A5249.gammaBarInv
  apply Nat.sInf_le
  exact ⟨by norm_num, gammaBar_one_le⟩

theorem solution : ¬ Audit.A5249.claim_2 := by
  intro h
  have hz := h 2 (by norm_num) lBad nuBad (fun i => tendsto_lBad i)
    (by norm_num [nuBad]) nuBad_mono
  have hzle : (Finset.univ.filter (fun i : Fin 2 => 0 < i.val)).sup'
      ⟨⟨1, by decide⟩, by simp⟩
      (fun i => 2 * Audit.A5249.gammaBarInv (by norm_num : (0:ℕ) < 2) lBad nuBad
        ((nuBad i - nuBad ⟨0, by norm_num⟩) / 2)) ≤ 2 := by
    apply (Finset.sup'_le_iff _ _).mpr
    intro i hi
    have hi1 : i = (1 : Fin 2) := by
      fin_cases i <;> simp at hi ⊢
    subst hi1
    have halpha : (nuBad (1 : Fin 2) - nuBad ⟨0, by norm_num⟩) / 2 = 1 := by norm_num [nuBad]
    rw [halpha]
    have hg := gammaBarInv_one_le
    nlinarith
  have hzlt : (Finset.univ.filter (fun i : Fin 2 => 0 < i.val)).sup'
      ⟨⟨1, by decide⟩, by simp⟩
      (fun i => 2 * Audit.A5249.gammaBarInv (by norm_num : (0:ℕ) < 2) lBad nuBad
        ((nuBad i - nuBad ⟨0, by norm_num⟩) / 2)) < 4 := by
    have := hzle
    omega
  have hout : Audit.A5249.IsUniformOutput lBad 4 (1 : Fin 2) := by
    intro j
    fin_cases j <;> norm_num [lBad]
  have hres := hz 4 (by norm_num) hzlt (1 : Fin 2) hout
  exact (by decide : (1 : Fin 2) ≠ 0) hres

end Sub.S5846
