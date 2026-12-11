import Mathlib
import Audit.A1731

set_option autoImplicit false

namespace Sub.S1731h1

theorem solution : ¬ Audit.A1731.claim_1 := by
  intro hclaim
  have hmono : StrictMono (fun j : Fin 2 => j) := by
    intro a b hab
    exact hab
  have heq := hclaim 2 2 (fun j : Fin 2 => j) hmono
  have hp0 : (fun i : Fin 2 => if i.val = 0 then (2 : ℝ) else 0) 0 = 2 := rfl
  have hp1 : (fun i : Fin 2 => if i.val = 0 then (2 : ℝ) else 0) 1 = 0 := rfl
  have hp_nonneg : ∀ i, 0 ≤ (fun i : Fin 2 => if i.val = 0 then (2 : ℝ) else 0) i := by
    intro i
    show 0 ≤ (if i.val = 0 then (2 : ℝ) else 0)
    split_ifs <;> norm_num
  have hsum : (∑ i, (fun i : Fin 2 => if i.val = 0 then (2 : ℝ) else 0) i) =
      ((2 : Nat) : ℝ) := by
    simp [Fin.sum_univ_two, hp0, hp1]
  have hpmem : (fun i : Fin 2 => if i.val = 0 then (2 : ℝ) else 0) ∈
      Audit.A1731.printedRegion (fun j : Fin 2 => j) := by
    refine ⟨hp_nonneg, hsum, ?_⟩
    intro j
    have h0mem : (0 : Fin 2) ∈
        Finset.univ.filter (fun i => i ≤ (fun j : Fin 2 => j) j) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩
      show (0 : Fin 2).val ≤ j.val
      exact Nat.zero_le _
    have hle : (fun i : Fin 2 => if i.val = 0 then (2 : ℝ) else 0) 0 ≤
        ∑ i ∈ Finset.univ.filter (fun i => i ≤ (fun j : Fin 2 => j) j),
          (fun i : Fin 2 => if i.val = 0 then (2 : ℝ) else 0) i :=
      Finset.single_le_sum (fun i _ => hp_nonneg i) h0mem
    rw [hp0] at hle
    have hv : j.val ≤ 1 := by
      have hlt := j.isLt
      omega
    have hvR : (j.val : ℝ) ≤ 1 := by exact_mod_cast hv
    linarith
  have hsubset : Audit.A1731.schubertBases (fun j : Fin 2 => j) ⊆
      {x : Fin 2 → ℝ | x 0 ≤ 1} := by
    intro x hx
    obtain ⟨t, _htmono, _htle, hxeq⟩ := hx
    have hx0 : x 0 ≤ 1 := by
      rw [hxeq 0]
      split_ifs <;> norm_num
    exact hx0
  have hhalf_convex : Convex ℝ {x : Fin 2 → ℝ | x 0 ≤ 1} := by
    intro x hx y hy a b ha hb hab
    have hx0 : x 0 ≤ 1 := hx
    have hy0 : y 0 ≤ 1 := hy
    have h1 : a * x 0 ≤ a * 1 := mul_le_mul_of_nonneg_left hx0 ha
    have h2 : b * y 0 ≤ b * 1 := mul_le_mul_of_nonneg_left hy0 hb
    show (a • x + b • y) 0 ≤ 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hsub : convexHull ℝ (Audit.A1731.schubertBases (fun j : Fin 2 => j)) ⊆
      {x : Fin 2 → ℝ | x 0 ≤ 1} :=
    convexHull_min hsubset hhalf_convex
  have hphull : (fun i : Fin 2 => if i.val = 0 then (2 : ℝ) else 0) ∈
      convexHull ℝ (Audit.A1731.schubertBases (fun j : Fin 2 => j)) := by
    rw [heq]
    exact hpmem
  have hp_le : (fun i : Fin 2 => if i.val = 0 then (2 : ℝ) else 0) 0 ≤ 1 :=
    hsub hphull
  rw [hp0] at hp_le
  norm_num at hp_le

end Sub.S1731h1
