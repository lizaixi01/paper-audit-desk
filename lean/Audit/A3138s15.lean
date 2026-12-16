import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s15

noncomputable def local_factor (D : ℕ) (p : ℕ) [Fact (Nat.Prime p)]
    (P : MvPolynomial (Fin D) ℤ) : ℚ :=
  let Pp := P.map (Int.castRingHom (ZMod p))
  let zeroSet := Finset.filter (fun x : Fin D → ZMod p => MvPolynomial.eval x Pp = 0)
    (Finset.univ : Finset (Fin D → ZMod p))
  (zeroSet.card : ℚ) / (p ^ D : ℚ)

def claim_1 : Prop :=
  ∀ (d D : ℕ), ∃ (C : ℝ), 0 ≤ C ∧
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (P : MvPolynomial (Fin D) ℤ),
      MvPolynomial.totalDegree P ≤ d →
      (∃ (i : Fin D) (P₀ P₁ : MvPolynomial (Fin D) (ZMod p)),
        1 ≤ i.val + 1 ∧ i.val + 1 ≤ d ∧
        MvPolynomial.degreeOf i P₀ = 0 ∧
        MvPolynomial.degreeOf i P₁ = 0 ∧
        P.map (Int.castRingHom (ZMod p)) = P₁ * MvPolynomial.X i + P₀ ∧
        P₁ ≠ 0 ∧
        IsCoprime P₀ P₁) →
      |(local_factor D p P : ℝ) - 1 / (p : ℝ)| ≤ C / (p : ℝ) ^ 2

end Audit.A3138s15
