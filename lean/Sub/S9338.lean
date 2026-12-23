import Mathlib
import Audit.A7504

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9338

open Finset
open Audit.A7504

theorem sn_small_aux (n : ℕ) (hn : n ≤ 3) : Sn n pat1342 = n.factorial := by
  classical
  unfold Sn
  have hcard : Fintype.card {p : Equiv.Perm (Fin n) // Avoids p pat1342} =
      Fintype.card (Equiv.Perm (Fin n)) := by
    apply Fintype.card_congr
    refine ⟨fun p => p.val, fun p => ⟨p, ?_⟩, fun p => ?_, fun p => rfl⟩
    · intro hcontains
      obtain ⟨e, he, -⟩ := hcontains
      have h01 : e 0 < e 1 := he (by decide)
      have h12 : e 1 < e 2 := he (by decide)
      have h23 : e 2 < e 3 := he (by decide)
      have h3 := (e 3).isLt
      simp only [Fin.lt_def] at h01 h12 h23
      omega
    · exact Subtype.ext rfl
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

theorem coeff_fser_aux (n : ℕ) :
    PowerSeries.coeff n Fser = if n = 0 then 0 else tn n := by
  unfold Fser
  rw [PowerSeries.coeff_mk]

theorem refute_claim_5 : ¬ Audit.A7504.claim_5 := by
  intro h
  have hEq := h.1
  have hconst : PowerSeries.constantCoeff (1 - Fser) ≠ 0 := by
    have h0 : PowerSeries.coeff 0 Fser = 0 := by
      rw [coeff_fser_aux]
      simp
    have hc0 : PowerSeries.constantCoeff Fser = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact h0
    rw [map_sub, map_one, hc0]
    norm_num
  have hmul : (1 - Fser) * Hser = 1 := by
    rw [hEq]
    exact PowerSeries.mul_inv_cancel _ hconst
  have hcoeff : ∀ n : ℕ,
      PowerSeries.coeff n ((1 - Fser) * Hser) =
        PowerSeries.coeff n (1 : PowerSeries ℚ) := by
    intro n
    rw [hmul]
  have hF : ∀ n : ℕ, n ≤ 2 → PowerSeries.coeff n Fser =
      [0, 1, 3].getD n 0 := by
    intro n hn
    interval_cases n <;> norm_num [coeff_fser_aux, tn]
  have hH : ∀ n : ℕ, n ≤ 2 → PowerSeries.coeff n Hser =
      [1, 1, 2].getD n 0 := by
    intro n hn
    have hSn : Sn n pat1342 = n.factorial := sn_small_aux n (by omega)
    unfold Hser
    rw [PowerSeries.coeff_mk, hSn]
    interval_cases n <;> norm_num
  have h2 := hcoeff 2
  rw [PowerSeries.coeff_mul] at h2
  norm_num [Finset.HasAntidiagonal.antidiagonal, map_sub] at h2
  have hcF : PowerSeries.constantCoeff Fser = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hF 0 (by norm_num)
  have hcH : PowerSeries.constantCoeff Hser = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hH 0 (by norm_num)
  rw [hcF, hcH, hF 1 (by norm_num), hF 2 (by norm_num),
    hH 1 (by norm_num), hH 2 (by norm_num)] at h2
  norm_num at h2

end Sub.S9338
