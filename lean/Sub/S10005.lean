import Audit.A9833
import Audit.A9833s1
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10005

open Complex Filter Audit.A9833 Audit.A9833s1
open scoped Topology

theorem coeffAgree (a : ℝ) (z : ℂ) :
    dCoef a z = (a : ℂ)^z * z * ((a : ℂ)⁻¹ - z) * Gamma ((a : ℂ)⁻¹) := by
  unfold dCoef param
  ring

theorem normAgree (a : ℝ) (z : ℂ) :
    adjusted a z = (fun m : ℕ => (m:ℂ)^(-param a) * prodOne (twoLin a z) m) := by
  funext m
  simp only [adjusted,param,prodOne,twoLin,linG,Nat.cast_add,Nat.cast_one]

theorem dgAgree (a : ℝ) (z : ℂ) : (dg a z)⁻¹ = 1 / dgamma a z := by
  rw [one_div]
  unfold dg dgamma param
  rw [← mul_div_assoc]

theorem adjustSwap (a : ℝ) (z : ℂ) :
    adjusted a (param a - z) = adjusted a z := by
  funext m
  unfold adjusted param
  simp only [sub_sub_cancel]
  congr 1
  exact Finset.prod_congr rfl (fun _ _ => mul_comm _ _)

theorem zeroTerm (a : ℝ) (m : ℕ) :
    param a * adjusted a 0 m = (Complex.GammaSeq (param a) m)⁻¹ := by
  have ht (j : ℕ) : 1 + param a / ((j:ℂ)+1) =
      (param a + (↑(j+1:ℕ) : ℂ)) / ((j:ℂ)+1) := by
    have hv : (j:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    push_cast
    rw [add_div,div_self hv,add_comm]
  have hf : (∏ j ∈ Finset.range m, ((j:ℂ) + 1)) = (m.factorial : ℂ) := by
    rw [Nat.factorial_eq_prod_range_add_one]
    push_cast
    rfl
  rw [normAgree]
  dsimp only [prodOne,twoLin,linG]
  simp only [zero_div, add_zero, one_mul, sub_zero, Nat.cast_add,Nat.cast_one]
  simp_rw [ht]
  rw [Finset.prod_div_distrib,hf,Complex.cpow_neg,Complex.GammaSeq,
    Finset.prod_range_succ', Nat.cast_zero,add_zero]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem endpoint (a : ℝ) (ha : 0 < a) :
    ∃ w, Tendsto (adjusted a 0) atTop (𝓝 w) := by
  have hp : 0 < (param a).re := by
    rw [param, ← Complex.ofReal_inv,Complex.ofReal_re]
    exact inv_pos.mpr ha
  have hn : param a ≠ 0 := by
    intro he
    rw [he,Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  have h := (Complex.GammaSeq_tendsto_Gamma (param a)).inv₀
    (Complex.Gamma_ne_zero_of_re_pos hp)
  refine ⟨_,(h.const_mul (param a)⁻¹).congr' ?_⟩
  filter_upwards with m
  exact (congrArg ((param a)⁻¹ * ·) (zeroTerm a m).symm).trans (inv_mul_cancel_left₀ hn _)

theorem negPoint (a : ℝ) (k : ℕ) (hk : 0 < k) :
    Tendsto (adjusted a (-(k:ℂ))) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with m hm
  unfold adjusted
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (show k-1 < m by omega)),mul_zero]
  have he : (↑(k-1:ℕ):ℂ)+1 = (k:ℂ) := by exact_mod_cast Nat.sub_add_cancel hk
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [he,neg_div,div_self hn,add_neg_cancel,zero_mul]

theorem poleData (a : ℝ) (ha : 0 < a) (z : ℂ) (hz : ¬regD a z) :
    dg a z = 0 ∧ ∃ w, Tendsto (adjusted a z) atTop (𝓝 w) ∧ dCoef a z * w = 0 := by
  unfold regD regG at hz
  by_cases h : ∀ k : ℕ, z ≠ -(k:ℂ)
  · have hv : ¬∀ k : ℕ, param a - z ≠ -(k:ℂ) := fun h' => hz ⟨h,h'⟩
    obtain ⟨k,he⟩ := not_forall.mp hv
    replace he := not_not.mp he
    constructor
    · change (a:ℂ)^(-z) * (Gamma z * Gamma (param a - z) / Gamma (param a)) = 0
      rw [he,Complex.Gamma_neg_nat_eq_zero,mul_zero,zero_div,mul_zero]
    rw [← adjustSwap,he]
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · obtain ⟨w,hw⟩ := endpoint a ha
      rw [Nat.cast_zero,neg_zero] at he ⊢
      exact ⟨w, hw, by rw [dCoef,he,mul_zero,zero_mul]⟩
    · exact ⟨0,negPoint a k hk,mul_zero _⟩
  · obtain ⟨k,he⟩ := not_forall.mp h
    replace he := not_not.mp he
    subst z
    constructor
    · rw [dg,Complex.Gamma_neg_nat_eq_zero,zero_mul,zero_div,mul_zero]
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · obtain ⟨w,hw⟩ := endpoint a ha
      rw [Nat.cast_zero,neg_zero]
      exact ⟨w, hw, by rw [dCoef,mul_zero,zero_mul,zero_mul]⟩
    · exact ⟨0,negPoint a k hk,mul_zero _⟩

theorem solution : Audit.A9833.claim_1 ↔ Audit.A9833s1.claim_1 := by
  constructor
  · intro h a ha hb z
    by_cases hz : regD a z
    · obtain ⟨w,hw,he⟩ := h a ⟨ha,hb⟩ z hz
      exact ⟨w, by rwa [normAgree],by rwa [dgAgree,← coeffAgree]⟩
    · obtain ⟨hd,w,hw,he⟩ := poleData a ha z hz
      exact ⟨w,hw,by rw [hd,inv_zero,← coeffAgree,he]⟩
  · intro h a ha z _
    obtain ⟨w,hw,he⟩ := h a ha.1 ha.2 z
    rw [normAgree] at hw
    rw [dgAgree,← coeffAgree] at he
    exact ⟨w,hw,he⟩

end Sub.S10005
