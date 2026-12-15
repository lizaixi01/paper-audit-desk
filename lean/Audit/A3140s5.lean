import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s5

/-- The primitive p-th root of unity exp(2*pi*i*a/p) attached to a in ZMod p. -/
noncomputable def ωp (p : ℕ) (a : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℕ) : ℝ) / (p : ℝ)))

/-- The claim of Theorem 1: for odd m, the code from a quadratic Bent function
    is a three-weight code of length p^(m-1)-1 and dimension m with the weight
    distribution of Table 1. -/
def claim_1 : Prop :=
  ∀ (p m : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F],
    Nat.Prime p → p ≠ 2 → Odd m → Fintype.card F = p ^ m →
    ∀ (Q : F → ZMod p) (tr : F →ₗ[ZMod p] ZMod p),
      (∀ (c : ZMod p) (x : F), Q (c • x) = c ^ 2 * Q x) →
      (∀ x y z : F,
        Q (x + y + z) = Q (x + y) + Q (x + z) + Q (y + z) - Q x - Q y - Q z) →
      (∀ a : F,
        ‖∑ x : F, ωp p (Q x - tr (a * x))‖ ^ 2 = (p ^ m : ℝ)) →
      let D : Finset F := Finset.univ.filter (fun x => x ≠ 0 ∧ Q x = 0)
      let w : F → ℕ :=
        fun b => Fintype.card {d : {x // x ∈ D} // tr (b * (d : F)) ≠ 0}
      D.card = p ^ (m - 1) - 1 ∧
      Function.Injective (fun b : F => fun d : {x // x ∈ D} => tr (b * (d : F))) ∧
      (∀ b : F,
        w b = 0 ∨
        w b = (p - 1) * (p ^ (m - 2) - p ^ ((m - 3) / 2)) ∨
        w b = (p - 1) * p ^ (m - 2) ∨
        w b = (p - 1) * (p ^ (m - 2) + p ^ ((m - 3) / 2))) ∧
      Fintype.card {b : F // w b = (p - 1) * (p ^ (m - 2) - p ^ ((m - 3) / 2))} =
        ((p - 1) / 2) * (p ^ (m - 1) + p ^ ((m - 1) / 2)) ∧
      Fintype.card {b : F // w b = (p - 1) * p ^ (m - 2)} = p ^ (m - 1) - 1 ∧
      Fintype.card {b : F // w b = (p - 1) * (p ^ (m - 2) + p ^ ((m - 3) / 2))} =
        ((p - 1) / 2) * (p ^ (m - 1) - p ^ ((m - 1) / 2)) ∧
      Fintype.card {b : F // w b = 0} = 1

end Audit.A3140s5
