import Mathlib
import Audit.A3034
import Audit.A3034s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3034s20

theorem solution : Audit.A3034.claim_20 ↔ Audit.A3034s20.claim_1 := by
  have hgen : ∀ (f : ℕ → ℂ) (m : ℕ),
      (∏ i ∈ Finset.range m, f (i + 1)) = ∏ n ∈ Finset.Icc 1 m, f n := by
    intro f m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
  have hprod : ∀ (l : ℝ) (z : ℂ) (m : ℕ),
      Audit.A3034.prodOne (fun n => (m : ℂ) ^ (-Audit.A3034.param l) * Audit.A3034.twoLin l z n) m =
        ∏ n ∈ Finset.Icc 1 m, (m : ℂ) ^ (-(l : ℂ)⁻¹) * (1 + z / (n : ℂ)) * (1 + ((l : ℂ)⁻¹ - z) / (n : ℂ)) := by
    intro l z m
    have h1 : Audit.A3034.prodOne (fun n => (m : ℂ) ^ (-Audit.A3034.param l) * Audit.A3034.twoLin l z n) m =
        ∏ i ∈ Finset.range m, ((m : ℂ) ^ (-(l : ℂ)⁻¹) * (1 + z / ((i + 1 : ℕ) : ℂ)) * (1 + ((l : ℂ)⁻¹ - z) / ((i + 1 : ℕ) : ℂ))) := by
      unfold Audit.A3034.prodOne Audit.A3034.twoLin Audit.A3034.linG Audit.A3034.param
      apply Finset.prod_congr rfl
      intro i _
      ring
    rw [h1]
    exact hgen (fun n : ℕ => (m : ℂ) ^ (-(l : ℂ)⁻¹) * (1 + z / (n : ℂ)) * (1 + ((l : ℂ)⁻¹ - z) / (n : ℂ))) m
  constructor
  · intro h lam hlam0 hlam1 z hz1 hz2
    have hlne : (lam : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hlam0
    have hzne : z ≠ 0 := by
      have h0 := hz1 0
      simpa using h0
    have hreg : Audit.A3034.regD lam z := by
      constructor
      · exact hz1
      · intro k hk
        apply hz2 k
        unfold Audit.A3034.param at hk
        linear_combination -hk
    have hparamz : Audit.A3034.param lam - z ≠ 0 := by
      have h0 := hreg.2 0
      simpa using h0
    have hparam_ne : ∀ k : ℕ, (lam : ℂ)⁻¹ ≠ -(k : ℂ) := by
      intro k hk
      have heq : ((lam⁻¹ : ℝ) : ℂ) = -(k : ℂ) := by
        rw [Complex.ofReal_inv]
        exact hk
      have hre := congrArg Complex.re heq
      simp at hre
      have hpos : 0 < lam⁻¹ := inv_pos.mpr hlam0
      have hnn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
      linarith
    have hgamma : Complex.Gamma (Audit.A3034.param lam) ≠ 0 := by
      unfold Audit.A3034.param
      exact Complex.Gamma_ne_zero hparam_ne
    have hcpow : (lam : ℂ) ^ z ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hlne]
      exact Complex.exp_ne_zero _
    have hdcoef : Audit.A3034.dCoef lam z ≠ 0 := by
      unfold Audit.A3034.dCoef
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hcpow hgamma) hzne) ?_
      unfold Audit.A3034.param at hparamz ⊢
      exact hparamz
    have ht := h lam ⟨hlam0, hlam1⟩ z hreg
    have htP : Filter.Tendsto
        (fun m : ℕ => ∏ n ∈ Finset.Icc 1 m, (m : ℂ) ^ (-(lam : ℂ)⁻¹) * (1 + z / (n : ℂ)) * (1 + ((lam : ℂ)⁻¹ - z) / (n : ℂ)))
        Filter.atTop (nhds ((Audit.A3034.dCoef lam z)⁻¹ * (Audit.A3034.dgamma lam z)⁻¹)) := by
      have h1 := ht.const_mul (Audit.A3034.dCoef lam z)⁻¹
      have hfun : (fun m : ℕ => (Audit.A3034.dCoef lam z)⁻¹ *
          (Audit.A3034.dCoef lam z * Audit.A3034.prodOne (fun n => (m : ℂ) ^ (-Audit.A3034.param lam) * Audit.A3034.twoLin lam z n) m)) =
          (fun m : ℕ => ∏ n ∈ Finset.Icc 1 m, (m : ℂ) ^ (-(lam : ℂ)⁻¹) * (1 + z / (n : ℂ)) * (1 + ((lam : ℂ)⁻¹ - z) / (n : ℂ))) := by
        funext m
        rw [hprod lam z m, ← mul_assoc, inv_mul_cancel₀ hdcoef, one_mul]
      rw [hfun] at h1
      exact h1
    refine ⟨(Audit.A3034.dCoef lam z)⁻¹ * (Audit.A3034.dgamma lam z)⁻¹, htP, ?_⟩
    have hleft : (1 / ((lam : ℂ) ^ (-z) * Complex.Gamma z * Complex.Gamma ((lam : ℂ)⁻¹ - z) / Complex.Gamma ((lam : ℂ)⁻¹))) =
        (Audit.A3034.dgamma lam z)⁻¹ := by
      unfold Audit.A3034.dgamma Audit.A3034.param
      rw [one_div]
      congr 1
      ring
    have hright : (lam : ℂ) ^ z * z * ((lam : ℂ)⁻¹ - z) * Complex.Gamma ((lam : ℂ)⁻¹) *
        ((Audit.A3034.dCoef lam z)⁻¹ * (Audit.A3034.dgamma lam z)⁻¹) =
        Audit.A3034.dCoef lam z * ((Audit.A3034.dCoef lam z)⁻¹ * (Audit.A3034.dgamma lam z)⁻¹) := by
      unfold Audit.A3034.dCoef Audit.A3034.param
      ring
    rw [hleft, hright, ← mul_assoc, mul_inv_cancel₀ hdcoef, one_mul]
  · intro h l hl z hz
    have hz2 : ∀ n : ℕ, z ≠ (l : ℂ)⁻¹ + (n : ℂ) := by
      intro n hn
      apply hz.2 n
      unfold Audit.A3034.param
      rw [hn]
      ring
    obtain ⟨L, htP, hLeq⟩ := h l hl.1 hl.2 z hz.1 hz2
    have hleft : (1 / ((l : ℂ) ^ (-z) * Complex.Gamma z * Complex.Gamma ((l : ℂ)⁻¹ - z) / Complex.Gamma ((l : ℂ)⁻¹))) =
        (Audit.A3034.dgamma l z)⁻¹ := by
      unfold Audit.A3034.dgamma Audit.A3034.param
      rw [one_div]
      congr 1
      ring
    have hright : (l : ℂ) ^ z * z * ((l : ℂ)⁻¹ - z) * Complex.Gamma ((l : ℂ)⁻¹) * L =
        Audit.A3034.dCoef l z * L := by
      unfold Audit.A3034.dCoef Audit.A3034.param
      ring
    have hlimcoef : Audit.A3034.dCoef l z * L = (Audit.A3034.dgamma l z)⁻¹ := by
      rw [← hright, ← hleft]
      exact hLeq.symm
    have h1 := htP.const_mul (Audit.A3034.dCoef l z)
    have hfun : (fun m : ℕ => Audit.A3034.dCoef l z *
        (∏ n ∈ Finset.Icc 1 m, (m : ℂ) ^ (-(l : ℂ)⁻¹) * (1 + z / (n : ℂ)) * (1 + ((l : ℂ)⁻¹ - z) / (n : ℂ)))) =
        (fun m : ℕ => Audit.A3034.dCoef l z *
          Audit.A3034.prodOne (fun n => (m : ℂ) ^ (-Audit.A3034.param l) * Audit.A3034.twoLin l z n) m) := by
      funext m
      rw [hprod l z m]
    rw [hfun, hlimcoef] at h1
    exact h1

end Sub.S3034s20
