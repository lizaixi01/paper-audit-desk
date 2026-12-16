import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s14

noncomputable def redP (D p : ℕ) (P : MvPolynomial (Fin D) ℤ) :
    MvPolynomial (Fin D) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) P

noncomputable def localFactorC (D J p : ℕ) [NeZero p]
    (P : Fin J → MvPolynomial (Fin D) ℤ) : ℝ :=
  (∑ x : Fin D → ZMod p,
      ∏ j : Fin J, (if MvPolynomial.eval x (redP D p (P j)) = 0 then (1 : ℝ) else 0))
    / (Fintype.card (Fin D → ZMod p) : ℝ)

noncomputable def localFactorCbar (D J p : ℕ) [NeZero p]
    (P : Fin J → MvPolynomial (Fin D) ℤ) : ℝ :=
  (∑ x : Fin D → ZMod p,
      ∏ j : Fin J, (if MvPolynomial.eval x (redP D p (P j)) ≠ 0 then (1 : ℝ) else 0))
    / (Fintype.card (Fin D → ZMod p) : ℝ)

def vanishesIdentically (D p : ℕ) (P : MvPolynomial (Fin D) ℤ) : Prop :=
  redP D p P = 0

def isNonzeroConstantMod (D p : ℕ) (P : MvPolynomial (Fin D) ℤ) : Prop :=
  ∃ a : ZMod p, a ≠ 0 ∧ redP D p P = MvPolynomial.C a

def isNonconstantMod (D p : ℕ) (P : MvPolynomial (Fin D) ℤ) : Prop :=
  ∀ a : ZMod p, redP D p P ≠ MvPolynomial.C a

def jointlyCoprimeMod (D J p : ℕ) (P : Fin J → MvPolynomial (Fin D) ℤ) : Prop :=
  ∀ q : MvPolynomial (Fin D) (ZMod p), Irreducible q → ∃ j : Fin J, ¬ (q ∣ redP D p (P j))

def claim_1 : Prop :=
  ∀ (D d : ℕ), ∃ C : ℝ, 0 < C ∧
    ∀ (J : ℕ) (P : Fin J → MvPolynomial (Fin D) ℤ) (p : ℕ) [Fact (Nat.Prime p)],
      (∀ j : Fin J, (P j).totalDegree ≤ d) →
      ((∀ j : Fin J, vanishesIdentically D p (P j)) → localFactorC D J p P = 1) ∧
      ((∃ j : Fin J, vanishesIdentically D p (P j)) → localFactorCbar D J p P = 0) ∧
      ((∃ j : Fin J, isNonzeroConstantMod D p (P j)) → localFactorC D J p P = 0) ∧
      ((∃ j : Fin J, isNonconstantMod D p (P j)) → localFactorC D J p P ≤ C / (p : ℝ)) ∧
      (jointlyCoprimeMod D J p P → localFactorC D J p P ≤ C / (p : ℝ) ^ 2)

end Audit.A3138s14
