import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s3

noncomputable def signValue (b : Bool) : ℝ :=
  if b then 1 else -1

noncomputable def familyOrthonormal (n r : ℕ) (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r,
    (∑ i : Fin n, u k i * u l i) =
      if k = l then (1 : ℝ) else 0

noncomputable def satisfiesA1 (n r : ℕ)
    (u v : Fin r → Fin n → ℝ) (μ1 : ℝ) : Prop :=
  1 ≤ μ1 ∧
    ∀ i j : Fin n,
      |∑ k : Fin r, u k i * v k j| ≤
        μ1 * Real.sqrt ((r : ℝ) / ((n : ℝ) * (n : ℝ)))

noncomputable def satisfiesA1WithBound (n r : ℕ)
    (u v : Fin r → Fin n → ℝ) (C β μ_B : ℝ)
    (ε : Fin r → Bool) : Prop :=
  ∃ μ1 : ℝ,
    satisfiesA1 n r
      (fun (k : Fin r) (i : Fin n) => signValue (ε k) * u k i)
      v μ1 ∧
    μ1 ≤ C * μ_B * Real.sqrt ((β + 2) * Real.log (n : ℝ))

noncomputable def claim_1 : Prop :=
  ∃ c C : ℝ,
    0 < c ∧ 0 < C ∧
    ∀ (β : ℝ), 0 < β →
    ∀ (n r : ℕ), 0 < n → 0 < r →
    ∀ (μ_B : ℝ), 0 < μ_B →
    ∀ (u v : Fin r → Fin n → ℝ),
      familyOrthonormal n r u →
      familyOrthonormal n r v →
      (∀ (k : Fin r) (i : Fin n),
        |u k i| ≤ Real.sqrt (μ_B / (n : ℝ))) →
      (∀ (k : Fin r) (j : Fin n),
        |v k j| ≤ Real.sqrt (μ_B / (n : ℝ))) →
      (Nat.card
          {ε : Fin r → Bool //
            satisfiesA1WithBound n r u v C β μ_B ε} : ℝ) /
          (2 : ℝ) ^ r ≥
        1 - c * Real.rpow (n : ℝ) (-β)

end Audit.A10219s3
