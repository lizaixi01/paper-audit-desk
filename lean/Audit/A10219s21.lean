import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s21

open scoped Classical

noncomputable def projSpan (n r : ℕ) (u : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k : Fin r, u k i * u k j

noncomputable def projT (n r : ℕ) (u v : Fin r → Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (projSpan n r u * X) + (X * projSpan n r v) -
    ((projSpan n r u * X) * projSpan n r v)

noncomputable def basisMat (n : ℕ) (a b : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = a then (if j = b then (1 : ℝ) else 0) else 0

noncomputable def frobInner (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

noncomputable def maxEntryAbs (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hn : 0 < n then
    (Finset.univ : Finset (Fin n × Fin n)).sup'
      ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
      (fun ij => |A ij.1 ij.2|)
  else 0

noncomputable def Q (n r : ℕ) (u v : Fin r → Fin n → ℝ) (p : ℝ)
    (delta : Fin n → Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun a b =>
    p⁻¹ * ∑ a' : Fin n, ∑ b' : Fin n,
      if (a', b') ≠ (a, b) then
        ((if delta a' b' = true then (1 : ℝ) else 0) - p) * X a' b' *
          frobInner n (projT n r u v (basisMat n a' b')) (basisMat n a b)
      else 0

noncomputable def bernoulliWeight (n : ℕ) (p : ℝ)
    (delta : Fin n → Fin n → Bool) : ℝ :=
  ∏ a : Fin n, ∏ b : Fin n, if delta a b = true then p else 1 - p

noncomputable def bernoulliProb (n : ℕ) (p : ℝ)
    (event : (Fin n → Fin n → Bool) → Prop) : ℝ :=
  ∑ delta : Fin n → Fin n → Bool,
    if event delta then bernoulliWeight n p delta else 0

noncomputable def bernsteinScale (n r : ℕ) (mu0 p : ℝ) : ℝ :=
  Real.sqrt (mu0 * (r : ℝ) / ((n : ℝ) * p))

noncomputable def bernsteinTail (n r : ℕ) (u v : Fin r → Fin n → ℝ)
    (mu0 p : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) : ℝ :=
  bernoulliProb n p (fun delta =>
    maxEntryAbs n (Q n r u v p delta X) >
      lam * bernsteinScale n r mu0 p * maxEntryAbs n X)

def claim_1 : Prop :=
  ∀ (n r : ℕ), 0 < n → 0 < r → r ≤ n →
  ∀ (u v : Fin r → Fin n → ℝ),
    (∀ k l : Fin r,
      (∑ i : Fin n, u k i * u l i) = (if k = l then (1 : ℝ) else 0)) →
    (∀ k l : Fin r,
      (∑ i : Fin n, v k i * v l i) = (if k = l then (1 : ℝ) else 0)) →
  ∀ (mu0 : ℝ), 0 < mu0 →
    (∀ i : Fin n,
      (∑ k : Fin r, (u k i) ^ 2) ≤ mu0 * (r : ℝ) / (n : ℝ)) →
    (∀ i : Fin n,
      (∑ k : Fin r, (v k i) ^ 2) ≤ mu0 * (r : ℝ) / (n : ℝ)) →
  ∀ (m : ℕ), 0 < m → m ≤ n ^ 2 →
  ∀ (X : Matrix (Fin n) (Fin n) ℝ),
    let p : ℝ := (m : ℝ) / (n : ℝ) ^ 2;
    (∀ lam : ℝ, 0 < lam →
      bernsteinTail n r u v mu0 p X lam ≤
        2 * (n : ℝ) ^ 2 *
          Real.exp (-(lam ^ 2 /
            (2 + (2 / 3 : ℝ) * bernsteinScale n r mu0 p * lam)))) ∧
    (∀ beta : ℝ, 0 < beta →
      (n : ℝ) * p ≥ (4 * beta / 3) * mu0 * (r : ℝ) * Real.log (n : ℝ) →
      bernsteinTail n r u v mu0 p X
          (Real.sqrt (3 * beta * Real.log (n : ℝ))) ≤
        2 * Real.rpow (n : ℝ) (2 - beta)) ∧
    (∀ beta : ℝ, 2 < beta →
      (n : ℝ) * p ≥ (8 * beta / 3) * mu0 * (r : ℝ) * Real.log (n : ℝ) →
      bernsteinTail n r u v mu0 p X
          (Real.sqrt (6 * beta * Real.log (n : ℝ))) <
        2 * Real.rpow (n : ℝ) (-beta))

end Audit.A10219s21
