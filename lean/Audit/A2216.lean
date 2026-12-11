import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2216

def printedDist (eta w d x₁ y₁ x₂ y₂ : ℚ) :=
  |x₁-x₂|+eta⁻¹*w⁻¹*(min x₁ x₂*(w-d)+d)*|y₁-y₂|

def claim_1 : Prop := ∀ eta w d : ℚ, 0<w → 0<d → w≤eta → d≤eta →
  printedDist eta w d 0 0 0 w = d

def claim_2 : Prop := ∀ eta w d : ℚ, 0<eta → 0<w → 0<d →
  printedDist eta w d 0 0 0 w=d/eta

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hbad := h 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [printedDist] at hbad

theorem prove_claim_2 : claim_2 := by
  intro eta w d he hw hd
  simp only [printedDist,sub_self,abs_zero,min_self,zero_mul,zero_add,zero_sub,abs_neg,abs_of_pos hw]
  calc
    eta⁻¹ * w⁻¹ * d * w = (d * eta⁻¹) * (w⁻¹ * w) := by ac_rfl
    _ = d / eta := by rw [inv_mul_cancel₀ (ne_of_gt hw), mul_one, div_eq_mul_inv]

end Audit.A2216
