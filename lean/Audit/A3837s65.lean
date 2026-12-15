import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3837s65

noncomputable def eSeq (i : Nat) : Nat → ℚ :=
  fun j => if j = i then 1 else 0

noncomputable def supportFin (r : Nat → ℚ) (N : Nat) : Finset Nat :=
  (Finset.range N).filter (fun i => r i ≠ 0)

noncomputable def minNZ (r : Nat → ℚ) (N : Nat) : Int :=
  let s := supportFin r N
  if h : s.Nonempty then
    Int.ofNat (s.min' h)
  else
    (-1)

noncomputable def maxNZ (r : Nat → ℚ) (N : Nat) : Int :=
  let s := supportFin r N
  if h : s.Nonempty then
    Int.ofNat (s.max' h)
  else
    (-1)

noncomputable def pK (a b : ℕ) (lam : ℝ) : ℝ :=
  (1 + lam) ^ a + (1 + lam) ^ b - 1

noncomputable def claim_1 : Prop :=
  ∀ lam : ℝ, 0 < lam →
    ∃ f : (Nat → ℚ) → ℝ → ℝ,
      ∀ (N : Nat) (ρ : Nat → ℚ),
        (∀ i, N ≤ i → ρ i = 0) →
        (∀ i, 0 ≤ ρ i) →
        let δ := minNZ ρ N
        let Δ := maxNZ ρ N
        (δ = (-1 : ℤ) → f ρ lam = (2 : ℝ) ^ (ρ 0 : ℝ)) ∧
        (δ ≠ (-1 : ℤ) → Δ ≠ (-1 : ℤ) → (δ : ℚ) * ρ δ.toNat ≤ (Δ : ℚ) * ρ Δ.toNat →
          f ρ lam = (pK δ.toNat Δ.toNat lam) ^ ((ρ δ.toNat : ℝ) / (Δ : ℝ))
            * f (fun i => ρ i - ρ δ.toNat * eSeq δ.toNat i - (δ / Δ : ℚ) * ρ δ.toNat * eSeq Δ.toNat i) lam) ∧
        (δ ≠ (-1 : ℤ) → Δ ≠ (-1 : ℤ) → (Δ : ℚ) * ρ Δ.toNat ≤ (δ : ℚ) * ρ δ.toNat →
          f ρ lam = (pK δ.toNat Δ.toNat lam) ^ ((ρ Δ.toNat : ℝ) / (δ : ℝ))
            * f (fun i => ρ i - (Δ / δ : ℚ) * ρ Δ.toNat * eSeq δ.toNat i - ρ Δ.toNat * eSeq Δ.toNat i) lam)

end Audit.A3837s65
