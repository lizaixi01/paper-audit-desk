import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s23

open scoped BigOperators

noncomputable def maxEntryAbs (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {x : ℝ | ∃ i j : Fin n, x = |A i j|}

def basisMatrix {n : ℕ} (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = a ∧ j = b then (1 : ℝ) else 0

noncomputable def projT {n : ℕ} (PU PV : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  PU * X + X * PV - (PU * X) * PV

noncomputable def pEntry {n : ℕ} (PU PV : Matrix (Fin n) (Fin n) ℝ)
    (a' b' a b : Fin n) : ℝ :=
  projT PU PV (basisMatrix a' b') a b

noncomputable def hMatrix {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ)
    (p : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let PU : Matrix (Fin n) (Fin n) ℝ := U * Matrix.transpose U
  let PV : Matrix (Fin n) (Fin n) ℝ := V * Matrix.transpose V
  let E : Matrix (Fin n) (Fin n) ℝ := U * Matrix.transpose V
  fun a b =>
    p⁻¹ * (∑ a' : Fin n, ∑ b' : Fin n,
      if a' = a ∧ b' = b then (0 : ℝ)
      else E a' b' * pEntry PU PV a' b' a' b' * pEntry PU PV a' b' a b)

noncomputable def polarMatrix {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U * Matrix.transpose V

def claim_1 : Prop :=
  ∀ (n r m : ℕ) (mu0 : ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ),
    0 < n →
    0 < r →
    r ≤ n →
    0 < m →
    m ≤ n ^ 2 →
    0 < mu0 →
    Matrix.transpose U * U = (1 : Matrix (Fin r) (Fin r) ℝ) →
    Matrix.transpose V * V = (1 : Matrix (Fin r) (Fin r) ℝ) →
    (∀ i : Fin n, (∑ k : Fin r, U i k * U i k) ≤ mu0 * (r : ℝ) / (n : ℝ)) →
    (∀ i : Fin n, (∑ k : Fin r, V i k * V i k) ≤ mu0 * (r : ℝ) / (n : ℝ)) →
    (∃ mu1 : ℝ, 1 ≤ mu1 ∧ ∀ i j : Fin n,
      |(polarMatrix U V) i j| ≤
        mu1 * Real.sqrt ((r : ℝ) / ((n : ℝ) * (n : ℝ)))) →
    let p : ℝ := (m : ℝ) / (n : ℝ) ^ 2
    let E : Matrix (Fin n) (Fin n) ℝ := polarMatrix U V
    let H : Matrix (Fin n) (Fin n) ℝ := hMatrix U V p
    maxEntryAbs n H ≤
      ((mu0 * (r : ℝ)) / ((n : ℝ) * p)) *
        (3 * maxEntryAbs n E + 2 * ((mu0 * (r : ℝ)) / (n : ℝ)))

end Audit.A10219s23
