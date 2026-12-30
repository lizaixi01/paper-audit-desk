import Mathlib
import Audit.A3491

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11092

open Audit.A3491 Finset
open scoped Classical

theorem leBound (c : ℝ) (hc : 0 < c) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 2 ≤ N ∧
      let a := ((N : ℝ) - 1) / N
      2 * (N : ℝ) + 1 <
        Real.exp (c * (Real.sqrt a / Real.log (1 / a)) * Real.sqrt (Real.log (N : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max (max (N₀ : ℝ) 2) (Real.exp ((10 / c) ^ 2)))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hN
  obtain ⟨h₀, hgt⟩ := max_lt_iff.mp h₁
  have hpos : (0 : ℝ) < N := by linarith
  have hd : 0 < (N : ℝ) - 1 := by linarith
  refine ⟨N, by exact_mod_cast h₀.le, by exact_mod_cast hgt.le, ?_⟩
  let a := ((N : ℝ) - 1) / N
  have ha : 0 < a := div_pos hd hpos
  have hlt : a < 1 := (div_lt_iff₀ hpos).2 (by linarith)
  have hs : 1 / 2 ≤ Real.sqrt a := by
    have h : (1 / 2 : ℝ) ^ 2 ≤ a := (le_div_iff₀ hpos).2 (by linarith)
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using Real.sqrt_le_sqrt h
  have hx : 0 < Real.log (1 / a) :=
    Real.log_pos ((lt_div_iff₀ ha).2 (by linarith))
  have hy : Real.log (1 / a) ≤ 1 / ((N : ℝ) - 1) := by
    refine (Real.log_le_sub_one_of_pos (one_div_pos.mpr ha)).trans_eq ?_
    dsimp [a]
    field_simp
    ring
  have hz : ((N : ℝ) - 1) / 2 ≤ Real.sqrt a / Real.log (1 / a) := by
    apply (le_div_iff₀ hx).2
    calc
      _ ≤ ((N : ℝ) - 1) / 2 * (1 / ((N : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      _ = 1 / 2 := by field_simp
      _ ≤ Real.sqrt a := hs
  have hlarge : 10 ≤ c * Real.sqrt (Real.log N) := by
    have h := Real.log_le_log (Real.exp_pos _) h₂.le
    rw [Real.log_exp] at h
    rw [mul_comm, ← div_le_iff₀ hc]
    simpa only [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 10 / c)] using Real.sqrt_le_sqrt h
  have hmain : 2 * (N : ℝ) <
      c * (Real.sqrt a / Real.log (1 / a)) * Real.sqrt (Real.log N) := by
    calc
      _ < 10 * (((N : ℝ) - 1) / 2) := by linarith
      _ ≤ (c * Real.sqrt (Real.log N)) * (Real.sqrt a / Real.log (1 / a)) :=
        mul_le_mul hlarge hz (by positivity) (by positivity)
      _ = _ := by ring
  exact (add_lt_add_left hmain 1).trans_le (Real.add_one_le_exp _)

-- [REPAIR] L62-66: the constants and the threshold are uniform in the density. We use proper subsets, with c1 = c2 = 1 and the exact density (N-1)/N strictly between zero and one.
-- [REPAIR] L65 prints log(1/a), distinct from the regularized logarithm defined on L116 and used in L636-648. The argument does not apply to that regularized version or to densities bounded away from one.
-- [REPAIR] L63-64: a progression has distinct terms. In the integers a decreasing one can be reversed. Both sets are positive, so the starting point is natural.
theorem refute_claim_24 : ¬ claim_24 := by
  intro h
  obtain ⟨c,M,hc,_,hs⟩ := h 1 1 one_pos le_rfl
  obtain ⟨N,hN,hn,he⟩ := leBound c hc M
  let A := Finset.Icc 1 (N-1)
  let a := ((N:ℝ)-1)/N
  have hnr : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (N:ℝ) := by linarith
  have ha : 0 < a := div_pos (by linarith) hn0
  have hau : a < 1 := (div_lt_one hn0).mpr (by linarith)
  have hsub : A ⊆ Finset.Icc 1 N := Icc_subset_Icc le_rfl (Nat.sub_le N 1)
  have hcard : 1 * a * (N:ℝ) = (A.card:ℝ) := by
    rw [one_mul, show a * (N:ℝ) = (N:ℝ)-1 from div_mul_cancel₀ _ hn0.ne']
    rw [show A.card = N-1 by unfold A; rw [Nat.card_Icc]; omega, Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨x,d,L,hd,hl,hap⟩ := hs N hN a ha hau A A hsub hsub hcard.le le_rfl hcard.ge
  have hi : 2*N+1 < L := by exact_mod_cast (lt_of_lt_of_le he hl)
  obtain ⟨u,hu,v,hv,huv⟩ := mem_image₂.mp (hap _ hi)
  have hu' := (mem_Icc.mp hu).2
  have hv' := (mem_Icc.mp hv).2
  have hbig : 2*N+1 ≤ (2*N+1) * d := Nat.le_mul_of_pos_right _ hd
  omega

end Sub.S11092
