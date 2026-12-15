import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s4

noncomputable def Pset (ε : ℝ) (H : ℕ) : Finset ℕ :=
  (Finset.Icc 1 H).filter (fun p => Nat.Prime p ∧ ε ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ ε ^ 2 * (H : ℝ))

noncomputable def PHprod (ε : ℝ) (H : ℕ) : ℕ :=
  (Pset ε H).prod (fun p => p)

noncomputable def Ffun (ε : ℝ) (H : ℕ) (a b h : ℤ) (c : ℕ → ℂ) (x : Fin 2 → ℤ → ℂ) (y : ℕ) : ℂ :=
  ∑ p ∈ Pset ε H, c p * ∑ j ∈ Finset.Icc (1 : ℤ) (H : ℤ),
    (if (1 ≤ j + (p : ℤ) * h ∧ j + (p : ℤ) * h ≤ (H : ℤ) ∧ a * (y : ℤ) + j ≡ (p : ℤ) * b [ZMOD a * (p : ℤ)])
      then x 0 j * x 1 (j + (p : ℤ) * h)
      else 0)

noncomputable def Exset (ε : ℝ) (H : ℕ) (a b h : ℤ) (c : ℕ → ℂ) (x : Fin 2 → ℤ → ℂ) : Finset (Fin (PHprod ε H)) :=
  Finset.univ.filter (fun y =>
    ε ^ 2 * (H : ℝ) / Real.log (H : ℝ) ≤
      ‖Ffun ε H a b h c x y.val -
        (1 : ℝ) / (PHprod ε H : ℝ) * ∑ y' : Fin (PHprod ε H), Ffun ε H a b h c x y'.val‖)

noncomputable def claim_1 : Prop :=
  ∀ (H : ℕ) (ε : ℝ) (a : ℕ) (b h : ℤ) (c : ℕ → ℂ) (x : Fin 2 → ℤ → ℂ),
    1 < H →
    0 < ε →
    ε < 1 →
    0 < a →
    h ≠ 0 →
    (∀ p : ℕ, p ∈ Pset ε H → ‖c p‖ = 1) →
    (∀ i : Fin 2, ∀ j : ℤ, 1 ≤ j → j ≤ (H : ℤ) →
      ∃ m n : ℤ, x i j = ((m : ℂ) + (n : ℂ) * Complex.I) * (ε : ℂ) ^ 2) →
    ((Exset ε H (a : ℤ) b h c x).card : ℝ) ≤
      Real.exp (-(ε ^ 7 * (H : ℝ) / Real.log (H : ℝ))) * (PHprod ε H : ℝ)

end Audit.A3478s4
