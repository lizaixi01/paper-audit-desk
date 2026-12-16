import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s18

def claim_1 : Prop :=
  ∀ (p s m N : ℕ), Nat.Prime p → 0 < s → 0 < m →
    let q : ℕ := p ^ s
    let r : ℕ := q ^ m
    0 < N → N ∣ r - 1 → Nat.gcd ((r - 1) / (q - 1)) N = 2 →
    ∀ (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L],
      Fintype.card K = q → Fintype.card L = r →
      ∀ (α : L), IsPrimitiveRoot α (r - 1) →
      let n : ℕ := (q ^ m - 1) / N
      let θ : L := α ^ N
      let C : Set (Fin n → K) :=
        Set.range (fun β : L => fun i : Fin n => Algebra.trace K L (β * θ ^ (i : ℕ)))
      let d : ℕ := (q - 1) * (r - Nat.sqrt r) / (N * q)
      let A : ℕ → ℕ :=
        fun i : ℕ => Set.ncard {c : Fin n → K | c ∈ C ∧ Set.ncard {j : Fin n | c j ≠ 0} = i}
      (∃ V : Submodule K (Fin n → K), (V : Set (Fin n → K)) = C ∧ Module.finrank K V = m) ∧
      ((∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ Set.ncard {j : Fin n | c₁ j ≠ c₂ j}) ∧
        (∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ Set.ncard {j : Fin n | c₁ j ≠ c₂ j} = d)) ∧
      Set.ncard {w : ℕ | 0 < w ∧ ∃ c ∈ C, Set.ncard {j : Fin n | c j ≠ 0} = w} = 2 ∧
      ((1 : Polynomial ℕ) + ∑ i ∈ Finset.Icc (1 : ℕ) n, Polynomial.C (A i) * (Polynomial.X : Polynomial ℕ) ^ i =
        (1 : Polynomial ℕ) +
          Polynomial.C ((r - 1) / 2) * (Polynomial.X : Polynomial ℕ) ^ ((q - 1) * (r - Nat.sqrt r) / (q * N)) +
          Polynomial.C ((r - 1) / 2) * (Polynomial.X : Polynomial ℕ) ^ ((q - 1) * (r + Nat.sqrt r) / (q * N)))

end Audit.A3443s18
