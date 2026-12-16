import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s11

open Finset Matrix

def IsDistanceRegular {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ ∃ b c : ℕ → ℕ, ∀ u v : V, ∀ i : ℕ, G.dist u v = i →
    (Finset.univ.filter (fun w => G.Adj v w ∧ G.dist u w = i - 1)).card = c i ∧
    (Finset.univ.filter (fun w => G.Adj v w ∧ G.dist u w = i + 1)).card = b i

noncomputable def QuantumWalk {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  ∑' k : ℕ, ((Complex.I * (t : ℂ)) ^ k / (Nat.factorial k : ℂ)) • A ^ k

def PerfectStateTransferAt {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (t : ℝ) (p q : n) : Prop :=
  ∃ lam : ℂ, QuantumWalk A t *ᵥ Pi.single p (1 : ℂ) = lam • Pi.single q (1 : ℂ)

def AdmitsPerfectStateTransfer {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (p q : n) : Prop :=
  ∃ τ : ℝ, 0 ≤ τ ∧ PerfectStateTransferAt A τ p q

def BipartiteDoubleAdjacency {V : Type*} [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj] : Matrix (V × Bool) (V × Bool) ℂ :=
  fun p q => if X.Adj p.1 q.1 ∧ p.2 ≠ q.2 then 1 else 0

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]
    (n d : ℕ) (θ : Fin (d + 1) → ℤ),
    Fintype.card V = n →
    IsDistanceRegular X →
    (∀ u v : V, X.dist u v ≤ d) →
    (∃ u v : V, X.dist u v = d) →
    (∀ i j : Fin (d + 1), i.val < j.val → θ j < θ i) →
    (∀ μ : ℝ, (∃ x : V → ℝ, x ≠ 0 ∧ X.adjMatrix ℝ *ᵥ x = μ • x) ↔ ∃ j : Fin (d + 1), μ = (θ j : ℝ)) →
    ∃ (f : Fin (d + 1) → ℕ) (m : Fin (d + 1) → ℤ),
      (∀ i, θ i = (2 : ℤ) ^ (f i) * m i) →
      (∀ i, Odd (m i)) →
      ∀ u : V,
        let A2 : Matrix (V × Bool) (V × Bool) ℂ := BipartiteDoubleAdjacency X
        (AdmitsPerfectStateTransfer A2 (u, true) (u, false) ↔
          ((∃ a : ℕ, ∀ i, f i = a) ∧ (∀ i j, m i ≡ m j [ZMOD 4]))) ∧
        (((∃ a : ℕ, ∀ i, f i = a) ∧ (∀ i j, m i ≡ m j [ZMOD 4])) →
          PerfectStateTransferAt A2
            (Real.pi / (2 * ((Finset.univ.gcd (fun i => (θ i).natAbs) : ℕ) : ℝ)))
            (u, true) (u, false))

end Audit.A3528s11
