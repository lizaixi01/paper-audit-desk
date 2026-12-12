import Mathlib

set_option autoImplicit false

namespace Audit.A2400s1

def subdivAdj (a b : ℕ) : Matrix (Fin (a + b + 1)) (Fin (a + b + 1)) ℝ :=
  Matrix.of fun i j =>
    if ((i.val < a ∧ a ≤ j.val ∧ j.val < a + b ∧ ¬ (i.val = 0 ∧ j.val = a)) ∨
        (j.val < a ∧ a ≤ i.val ∧ i.val < a + b ∧ ¬ (j.val = 0 ∧ i.val = a)) ∨
        (i.val = a + b ∧ (j.val = 0 ∨ j.val = a)) ∨
        (j.val = a + b ∧ (i.val = 0 ∨ i.val = a))) then (1 : ℝ) else 0

noncomputable def lamSub (a b : ℕ) : ℝ :=
  if h : (subdivAdj a b).IsHermitian then sSup (Set.range fun i => h.eigenvalues i) else 0

def halfFloorNat (n : ℤ) : ℕ :=
  Int.toNat ⌊((n : ℚ) - 1) / 2⌋

def halfCeilNat (n : ℤ) : ℕ :=
  Int.toNat ⌈((n : ℚ) - 1) / 2⌉

def claim_1 : Prop :=
  ∀ n s t : ℤ,
    t ≥ s →
    s ≥ 1 →
    s + t = n - 5 →
    lamSub (halfFloorNat n) (halfCeilNat n) ≥
      lamSub (Int.toNat (s + 2)) (Int.toNat (t + 2)) ∧
    (lamSub (halfFloorNat n) (halfCeilNat n) =
      lamSub (Int.toNat (s + 2)) (Int.toNat (t + 2)) ↔
    (s, t) = (⌊((n : ℚ) - 1) / 2⌋, ⌈((n : ℚ) - 1) / 2⌉))

end Audit.A2400s1
