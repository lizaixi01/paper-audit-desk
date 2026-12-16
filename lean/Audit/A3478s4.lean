import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s4

def IsLattice (eps : ℝ) (w : ℂ) : Prop :=
  ∃ m n : ℤ, w = ((m : ℂ) + (n : ℂ) * Complex.I) * (eps : ℂ) ^ 2

def IsRounding (eps : ℝ) (g r : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsLattice eps (r n) ∧
    ∀ w : ℂ, IsLattice eps w → ‖g n - r n‖ ≤ ‖g n - w‖

noncomputable def PrimeSet (eps : ℝ) (H : ℕ) : Finset ℕ :=
  (Finset.range (Nat.ceil (eps ^ 2 * (H : ℝ)) + 1)).filter
    (fun p => Nat.Prime p ∧ (eps ^ 2 / 2) * (H : ℝ) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ eps ^ 2 * (H : ℝ))

noncomputable def PH (eps : ℝ) (H : ℕ) : ℕ :=
  ∏ p ∈ PrimeSet eps H, p

noncomputable def Fval (eps : ℝ) (H : ℕ) (a : ℕ) (b h : ℤ)
    (g1 g2 x1 x2 : ℕ → ℂ) (y : Fin (PH eps H)) : ℂ :=
  ∑ p ∈ PrimeSet eps H, ∑ j ∈ Finset.Icc 1 H,
    if (1 ≤ (j : ℤ) + (p : ℤ) * h ∧ (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
        Int.ModEq ((a : ℤ) * (p : ℤ))
          ((a : ℤ) * ((Fin.val y : ℕ) : ℤ) + (j : ℤ)) ((p : ℤ) * b)) then
      star (g1 p) * star (g2 p) * x1 j *
        x2 (((j : ℤ) + (p : ℤ) * h).toNat)
    else 0

noncomputable def Eset (eps : ℝ) (H : ℕ) (a : ℕ) (b h : ℤ)
    (g1 g2 x1 x2 : ℕ → ℂ) : Finset (Fin (PH eps H)) :=
  Finset.filter
    (fun y => eps ^ 2 * (H : ℝ) / Real.log (H : ℝ) ≤
      ‖Fval eps H a b h g1 g2 x1 x2 y -
        ((PH eps H : ℂ))⁻¹ * ∑ y' : Fin (PH eps H),
          Fval eps H a b h g1 g2 x1 x2 y'‖)
    Finset.univ

def claim_1 : Prop :=
  ∀ (a : ℕ) (b h : ℤ) (eps : ℝ) (Hminus Hplus H : ℕ)
    (A Xtop Omega : ℝ) (g1 g2 r1 r2 x1 x2 : ℕ → ℂ),
    1 ≤ a → h ≠ 0 → 0 < eps → eps ≤ 1 →
    3 ≤ Hminus → Hminus ≤ H → H ≤ Hplus → a ∣ H →
    A ≤ Omega → 1 ≤ Omega → Omega ≤ Xtop →
    (∀ n : ℕ, 1 ≤ n → ‖g1 n‖ = 1) →
    (∀ n : ℕ, 1 ≤ n → ‖g2 n‖ = 1) →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → g1 (m * n) = g1 m * g1 n) →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → g2 (m * n) = g2 m * g2 n) →
    IsRounding eps g1 r1 → IsRounding eps g2 r2 →
    (∃ m : ℕ, Xtop / Omega < (m : ℝ) ∧ (m : ℝ) ≤ Xtop ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ H →
        x1 j = r1 (a * m + j) ∧ x2 j = r2 (a * m + j)) →
    ((Eset eps H a b h g1 g2 x1 x2).card : ℝ) ≤
      Real.exp (-(eps ^ 7 * (H : ℝ) / Real.log (H : ℝ))) * (PH eps H : ℝ)

end Audit.A3478s4
