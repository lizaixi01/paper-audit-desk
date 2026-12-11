import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Audit.A2237

def qfac (a b k : ℕ) : ZMod 121 :=
  ((List.range k).map (fun j => 1-(3:ZMod 121)^(a+b*j))).prod
def leftDen (k : ℕ) := qfac 2 2 k ^ 2 * qfac 4 4 k
def rightDen := qfac 4 4 1 ^ 2
def leftValue : ZMod 121 :=
  ((List.range 3).map (fun k => qfac 1 2 k ^ 2 * qfac 2 4 k *
       (3:ZMod 121)^(2*k) * (leftDen k)⁻¹)).sum
def rightValue : ZMod 121 := qfac 2 4 1 ^ 2 * rightDen⁻¹
def claim_1 : Prop := leftValue=rightValue
def claim_2 : Prop :=
  (1+3+3^2+3^3+3^4 : ZMod 121)=0 ∧
  (∀ k : Fin 3, leftDen k.val*(leftDen k.val)⁻¹=1) ∧
  rightDen*rightDen⁻¹=1 ∧ leftValue=86 ∧ rightValue=23

theorem refute_claim_1 : ¬ claim_1 := by unfold claim_1; decide +kernel
theorem prove_claim_2 : claim_2 := by unfold claim_2; decide +kernel

end Audit.A2237
