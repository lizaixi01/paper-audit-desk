import Mathlib

set_option autoImplicit false

namespace Audit.A1747s2

def g1 (n : ℕ) : ℚ :=
  1 + Finset.sum (Finset.Icc 1 (3 * n)) (fun k => 2 * (k : ℚ))

def g2 (n : ℕ) : ℚ :=
  Finset.sum (Finset.Icc 1 n)
    (fun s =>
      2 + Finset.sum (Finset.Icc 1 (3 * s - 2)) (fun k => 2 * (k : ℚ)) +
        Finset.sum (Finset.Icc 1 (3 * n + 2 - 3 * s)) (fun k => 2 * (k : ℚ)))

def g3 (n : ℕ) : ℚ :=
  Finset.sum (Finset.Icc 1 n)
    (fun s =>
      2 + Finset.sum (Finset.Icc 1 (3 * s - 1)) (fun k => 2 * (k : ℚ)) +
        Finset.sum (Finset.Icc 1 (3 * n + 1 - 3 * s)) (fun k => 2 * (k : ℚ)))

def g4 (n : ℕ) : ℚ :=
  Finset.sum (Finset.Icc 1 (n - 1))
    (fun s =>
      1 + Finset.sum (Finset.Icc 1 (3 * s)) (fun k => 2 * (k : ℚ)) +
        Finset.sum (Finset.Icc 1 (3 * n - 3 * s)) (fun k => 2 * (k : ℚ)))

def WienerOn (n : ℕ) : ℚ :=
  (4 * g1 n + 2 * g2 n + 2 * g3 n + 2 * g4 n) / 2

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    g1 n = 1 + Finset.sum (Finset.Icc 1 (3 * n)) (fun k => 2 * (k : ℚ)) ∧
    g1 n = 1 + 3 * (n : ℚ) + 9 * (n : ℚ) ^ 2 ∧
    g2 n =
      Finset.sum (Finset.Icc 1 n)
        (fun s =>
          2 + Finset.sum (Finset.Icc 1 (3 * s - 2)) (fun k => 2 * (k : ℚ)) +
            Finset.sum (Finset.Icc 1 (3 * n + 2 - 3 * s)) (fun k => 2 * (k : ℚ))) ∧
    g2 n = 2 * (n : ℚ) * (1 + 3 * (n : ℚ) + 3 * (n : ℚ) ^ 2) ∧
    g3 n =
      Finset.sum (Finset.Icc 1 n)
        (fun s =>
          2 + Finset.sum (Finset.Icc 1 (3 * s - 1)) (fun k => 2 * (k : ℚ)) +
            Finset.sum (Finset.Icc 1 (3 * n + 1 - 3 * s)) (fun k => 2 * (k : ℚ))) ∧
    g3 n = (n : ℚ) * (1 + 3 * (n : ℚ) + 6 * (n : ℚ) ^ 2) ∧
    g4 n =
      Finset.sum (Finset.Icc 1 (n - 1))
        (fun s =>
          1 + Finset.sum (Finset.Icc 1 (3 * s)) (fun k => 2 * (k : ℚ)) +
            Finset.sum (Finset.Icc 1 (3 * n - 3 * s)) (fun k => 2 * (k : ℚ))) ∧
    g4 n = -1 + (n : ℚ) - 6 * (n : ℚ) ^ 2 + 6 * (n : ℚ) ^ 3 ∧
    WienerOn n = (4 * g1 n + 2 * g2 n + 2 * g3 n + 2 * g4 n) / 2 ∧
    WienerOn n = 1 + 10 * (n : ℚ) + 21 * (n : ℚ) ^ 2 + 18 * (n : ℚ) ^ 3

end Audit.A1747s2
