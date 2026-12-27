import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s1

def claimChoose2 (k : ℕ) : ℕ :=
  k * (k - 1) / 2

def claimTuranEdges (n r : ℕ) : ℕ :=
  claimChoose2 n -
    ((n % r) * claimChoose2 (n / r + 1) +
      (r - n % r) * claimChoose2 (n / r))

noncomputable def claimEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}

def claimHasClique {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

def claimColorClassCard {n r : ℕ} (c : Fin n → Fin r) (i : Fin r) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => c v = i)).card

def claimIsTuran {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Fin n → Fin r,
    (∀ i : Fin r,
      claimColorClassCard c i = n / r ∨
        claimColorClassCard c i = n / r + 1) ∧
      (∀ u v : Fin n, G.Adj u v ↔ c u ≠ c v)

noncomputable def claim_1 : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)),
    2 ≤ r →
    r ≤ n →
    ¬ claimHasClique G (r + 1) →
    claimEdgeCount G ≤ claimTuranEdges n r ∧
      (claimEdgeCount G = claimTuranEdges n r → claimIsTuran r G)

end Audit.A2765s1
