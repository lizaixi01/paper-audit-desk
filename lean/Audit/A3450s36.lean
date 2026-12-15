import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s36

open Classical in
noncomputable def chiNat {m : ℕ} (H : SimpleGraph (Fin m)) : ℕ :=
  if h : ∃ k : ℕ, Nonempty (H.Coloring (Fin k)) then
    Nat.find h
  else
    0

noncomputable def copiesCount {m n : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card { φ : Fin m → Fin n // Function.Injective φ ∧ ∀ a b : Fin m, H.Adj a b → G.Adj (φ a) (φ b) }

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card { e : Sym2 (Fin n) // e ∈ G.edgeSet }

noncomputable def removedCount {n : ℕ} (G G' : SimpleGraph (Fin n)) : ℕ :=
  Nat.card { e : Sym2 (Fin n) // e ∈ G.edgeSet ∧ e ∉ G'.edgeSet }

def claim_1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ (m : ℕ) (H : SimpleGraph (Fin m)), 3 ≤ chiNat H →
    ∃ ε : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (copiesCount H G : ℝ) ≤ ε * (n : ℝ) ^ m →
      (1 - 1 / ((chiNat H : ℝ) - 1) - ε) * (Nat.choose n 2 : ℝ) ≤ (edgeCount G : ℝ) →
      ∃ G' : SimpleGraph (Fin n), G' ≤ G ∧
        (removedCount G G' : ℝ) ≤ δ * (n : ℝ) ^ 2 ∧
        Nonempty (G'.Coloring (Fin (chiNat H - 1)))

end Audit.A3450s36
