import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s22

def isKUniformHypergraph (n k : ℕ) (H : Multiset (Finset ℕ)) : Prop :=
  ∀ e ∈ H, e ⊆ Finset.Icc 1 n ∧ e.card = k

def vertexDeg (H : Multiset (Finset ℕ)) (v : ℕ) : ℕ :=
  H.toFinset.sum (fun e => if v ∈ e then Multiset.count e H else 0)

def maxDeg (n : ℕ) (H : Multiset (Finset ℕ)) : ℕ :=
  (Finset.Icc 1 n).sup (fun v => vertexDeg H v)

noncomputable def avgDeg (n : ℕ) (H : Multiset (Finset ℕ)) : ℝ :=
  (((Finset.Icc 1 n).sum (fun v => vertexDeg H v) : ℕ) : ℝ) / (n : ℝ)

def codeg (H : Multiset (Finset ℕ)) (v w : ℕ) : ℕ :=
  H.toFinset.sum (fun e => if v ∈ e ∧ w ∈ e then Multiset.count e H else 0)

def isMatching (H : Multiset (Finset ℕ)) (M : Finset (Finset ℕ)) : Prop :=
  (∀ e ∈ M, e ∈ H) ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂

def claim_1 : Prop :=
  ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ n₀ : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ n : ℕ, n₀ ≤ n →
        ∀ H : Multiset (Finset ℕ), isKUniformHypergraph n k H →
          ∀ c : ℝ, avgDeg n H / (maxDeg n H : ℝ) = c → 0 < c →
            (∀ v ∈ Finset.Icc 1 n, ∀ w ∈ Finset.Icc 1 n, v ≠ w →
              (codeg H v w : ℝ) ≤ ε * (maxDeg n H : ℝ)) →
            ∃ M : Finset (Finset ℕ), isMatching H M ∧
              c - δ ≤ ((M.sup (fun e => e)).card : ℝ) / (n : ℝ)

end Audit.A3526s22
