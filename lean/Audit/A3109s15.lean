import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3109s15

structure OperatorSystem where
  carrier : Type
  leOp : carrier → carrier → Prop
  leOfReal : ℝ → carrier → Prop
  leOpReal : carrier → ℝ → Prop
  strictPos : carrier → Prop
  addOp : carrier → carrier → carrier
  mulOp : carrier → carrier → carrier
  invOp : carrier → carrier
  sqrtOp : carrier → carrier
  rpowOp : carrier → ℝ → carrier
  smulOp : ℝ → carrier → carrier

def arithMean (S : OperatorSystem) (v : ℝ) (A B : S.carrier) : S.carrier :=
  S.addOp (S.smulOp (1 - v) A) (S.smulOp v B)

def geomMean (S : OperatorSystem) (v : ℝ) (A B : S.carrier) : S.carrier :=
  S.mulOp (S.sqrtOp A)
    (S.mulOp
      (S.rpowOp
        (S.mulOp (S.mulOp (S.sqrtOp (S.invOp A)) B) (S.sqrtOp (S.invOp A))) v)
      (S.sqrtOp A))

noncomputable def genExp (r x : ℝ) : ℝ :=
  (1 + r * x) ^ (1 / r)

def claim_1 : Prop :=
  ∀ (S : OperatorSystem) (A B : S.carrier) (v r₁ r₂ m m' M' M : ℝ),
    0 ≤ v →
    v ≤ 1 →
    -1 ≤ r₁ →
    r₁ < 0 →
    0 < r₂ →
    r₂ ≤ 1 →
    S.strictPos A →
    S.strictPos B →
    ((0 < m ∧ S.leOfReal m A ∧ S.leOpReal A m' ∧ m' < M' ∧ S.leOfReal M' B ∧ S.leOpReal B M) ∨
      (0 < m ∧ S.leOfReal m B ∧ S.leOpReal B m' ∧ m' < M' ∧ S.leOfReal M' A ∧ S.leOpReal A M)) →
    S.leOp
      (S.smulOp (genExp r₁ (v * (1 - v) / 2 * ((M / m - 1) / (M / m)) ^ 2)) (geomMean S v A B))
      (arithMean S v A B) ∧
    S.leOp
      (arithMean S v A B)
      (S.smulOp (genExp r₂ (v * (1 - v) / 2 * (M' / m' - 1) ^ 2)) (geomMean S v A B))

end Audit.A3109s15
