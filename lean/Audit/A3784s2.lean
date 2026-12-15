import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3784s2

def tgrsCode {K : Type} [Field K] (k n t h : ℕ) (η : K) (α v : Fin n → K) :
    Set (Fin n → K) :=
  {c | ∃ a : ℕ → K, ∀ j : Fin n,
      c j = v j * ((∑ i ∈ Finset.range k, a i * (α j) ^ i)
        + η * a h * (α j) ^ (k - 1 + t))}

def dualCode {K : Type} [Field K] (n : ℕ) (C : Set (Fin n → K)) :
    Set (Fin n → K) :=
  {c' | ∀ c ∈ C, ∑ i, c' i * c i = 0}

def claim_1 : Prop :=
  ∀ (p m s t : ℕ) (K : Type) [Field K] [Fintype K],
    Nat.Prime p → p ≠ 2 →
    0 < m → 0 < s → 0 < t →
    s ∣ m / 2 →
    Fintype.card K = p ^ m →
    ∀ (F : Subfield K) [Fintype ↥F],
      Fintype.card ↥F = p ^ s →
      ∀ (β : K), β ≠ 0 → β ∉ F →
      ∀ (α v : Fin (p ^ s - 1) → K),
        Set.range α = {x : K | ∃ a : ↥F, (a : K) ≠ 0 ∧ x = β + ↑a} →
        (∀ i : Fin (p ^ s - 1), v i ^ 2 = (α i)⁻¹) →
        tgrsCode ((p ^ s - 1) / 2) (p ^ s - 1) 1 ((p ^ s - 1) / 2 - 1) (-(2 : K) * β⁻¹) α v
          = dualCode (p ^ s - 1)
              (tgrsCode ((p ^ s - 1) / 2) (p ^ s - 1) 1 ((p ^ s - 1) / 2 - 1)
                (-(2 : K) * β⁻¹) α v)

end Audit.A3784s2
