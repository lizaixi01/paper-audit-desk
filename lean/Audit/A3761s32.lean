import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3761s32

open scoped BigOperators

def auxWalk {V : Type} (G : SimpleGraph V) (w v : V) (k : ℕ) : Prop :=
  ∃ f : Fin (k + 1) → V,
    f ⟨0, Nat.succ_pos k⟩ = w ∧
    f ⟨k, Nat.lt_succ_self k⟩ = v ∧
    ∀ i : Fin k,
      G.Adj (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def auxDistExact {V : Type} (G : SimpleGraph V) (w v : V) (k : ℕ) : Prop :=
  auxWalk G w v k ∧ ∀ j : ℕ, j < k → ¬ auxWalk G w v j

def auxConnected {V : Type} (G : SimpleGraph V) (w : V) : Prop :=
  ∀ v : V, ∃ k : ℕ, auxWalk G w v k

noncomputable def auxDegree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  by
    classical
    exact (Finset.univ.filter (fun u : V => G.Adj v u)).card

noncomputable def auxLayer {V : Type} [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  by
    classical
    exact (Finset.univ : Finset V).filter (fun v : V => auxDistExact G w v k)

noncomputable def auxIso {V : Type} [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  by
    classical
    exact (auxLayer G w k).filter (fun v : V =>
      ∀ u : V, G.Adj v u → u ∈ auxLayer G w (k - 1))

noncomputable def auxEdges {V : Type} [Fintype V]
    (G : SimpleGraph V) (S T : Finset V) : Finset (V × V) :=
  by
    classical
    exact (Finset.univ : Finset (V × V)).filter (fun p : V × V =>
      p.1 ∈ T ∧ p.2 ∈ S ∧ G.Adj p.1 p.2)

noncomputable def auxEdgesAB {V : Type} [Fintype V]
    (G : SimpleGraph V) (A B : Finset V) : Finset (V × V) :=
  by
    classical
    exact (Finset.univ : Finset (V × V)).filter (fun p : V × V =>
      p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2)

noncomputable def auxNbrCount {V : Type} [Fintype V]
    (G : SimpleGraph V) (v : V) (S : Finset V) : ℕ :=
  by
    classical
    exact (S.filter (fun u : V => G.Adj v u)).card

def auxIndep {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

noncomputable def auxIndepPoly {V : Type} [Fintype V]
    (G : SimpleGraph V) (A B : Finset V) (lam mu : ℝ) : ℝ :=
  by
    classical
    exact
      ∑ S ∈ (Finset.univ : Finset V).powerset,
        if auxIndep G S then
          lam ^ (S ∩ A).card * mu ^ (S ∩ B).card
        else 0

noncomputable def auxUpperProduct {V : Type} [Fintype V]
    (G : SimpleGraph V) (A B : Finset V) (lam mu : ℝ) : ℝ :=
  ∏ e ∈ auxEdgesAB G A B,
    Real.rpow
      (Real.rpow (1 + lam) (auxDegree G e.2 : ℝ) +
        Real.rpow (1 + mu) (auxDegree G e.1 : ℝ) - 1)
      (1 / ((auxDegree G e.1 : ℝ) * (auxDegree G e.2 : ℝ)))

noncomputable def auxHolderOriginal {V : Type} [Fintype V]
    (G : SimpleGraph V) (w : V) (Delta : ℕ) (lam mu : ℝ) : ℝ :=
  Real.rpow (1 + mu) ((auxIso G w 1).card : ℝ) *
    (∏ e ∈ auxEdges G (auxLayer G w 1) (auxLayer G w 2),
      Real.rpow
        (Real.rpow (1 + mu) (auxDegree G e.1 : ℝ) +
          Real.rpow (1 + lam) ((auxDegree G e.2 : ℝ) - 1) - 1)
        (1 / ((auxDegree G e.1 : ℝ) * ((auxDegree G e.2 : ℝ) - 1)))) +
  lam *
    (∏ e ∈ auxEdges G (auxLayer G w 1) (auxLayer G w 2),
      Real.rpow (1 + lam) (1 / (auxDegree G e.1 : ℝ)))

noncomputable def auxHolderFirst {V : Type} [Fintype V]
    (G : SimpleGraph V) (w : V) (Delta : ℕ) (lam mu : ℝ) : ℝ :=
  Real.rpow (Real.rpow (1 + mu) (Delta : ℝ))
      (((auxIso G w 1).card : ℝ) / (Delta : ℝ)) *
    (∏ e ∈ auxEdges G (auxLayer G w 1) (auxLayer G w 2),
      Real.rpow
        (Real.rpow
          (Real.rpow (1 + mu) (auxDegree G e.1 : ℝ) +
            Real.rpow (1 + lam) ((auxDegree G e.2 : ℝ) - 1) - 1)
          ((Delta : ℝ) / (auxDegree G e.1 : ℝ)))
        (1 / ((Delta : ℝ) * ((auxDegree G e.2 : ℝ) - 1))))

noncomputable def auxHolderSecond {V : Type} [Fintype V]
    (G : SimpleGraph V) (w : V) (Delta : ℕ) (lam mu : ℝ) : ℝ :=
  Real.rpow lam (((auxIso G w 1).card : ℝ) / (Delta : ℝ)) *
    (∏ e ∈ auxEdges G (auxLayer G w 1) (auxLayer G w 2),
      Real.rpow
        (lam * Real.rpow (1 + lam)
          (((Delta : ℝ) * ((auxDegree G e.2 : ℝ) - 1)) /
            (auxDegree G e.1 : ℝ)))
        (1 / ((Delta : ℝ) * ((auxDegree G e.2 : ℝ) - 1))))

noncomputable def auxHolderRight {V : Type} [Fintype V]
    (G : SimpleGraph V) (w : V) (Delta : ℕ) (lam mu : ℝ) : ℝ :=
  Real.rpow (Real.rpow (1 + mu) (Delta : ℝ) + lam)
      (((auxIso G w 1).card : ℝ) / (Delta : ℝ)) *
    (∏ e ∈ auxEdges G (auxLayer G w 1) (auxLayer G w 2),
      Real.rpow
        (Real.rpow
          (Real.rpow (1 + mu) (auxDegree G e.1 : ℝ) +
            Real.rpow (1 + lam) ((auxDegree G e.2 : ℝ) - 1) - 1)
          ((Delta : ℝ) / (auxDegree G e.1 : ℝ)) +
          lam * Real.rpow (1 + lam)
            (((Delta : ℝ) * ((auxDegree G e.2 : ℝ) - 1)) /
              (auxDegree G e.1 : ℝ)))
        (1 / ((Delta : ℝ) * ((auxDegree G e.2 : ℝ) - 1))))

def auxBigraphPartition {V : Type} (G : SimpleGraph V) (A B : Finset V) : Prop :=
  (∀ v : V, ¬ (v ∈ A ∧ v ∈ B)) ∧
  (∀ v : V, v ∈ A ∨ v ∈ B) ∧
  (∀ u v : V, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))

def auxCompleteBipartite {V : Type} (G : SimpleGraph V) (S T : Finset V) : Prop :=
  (∀ x : V, x ∈ S ∨ x ∈ T) ∧
  (∀ x : V, ¬ (x ∈ S ∧ x ∈ T)) ∧
  (∀ u v : V, G.Adj u v ↔ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (lam mu : ℝ) (w : V) (Delta : ℕ),
      auxBigraphPartition G A B →
      (∀ v : V, ∃ u : V, G.Adj v u) →
      0 < lam →
      0 < mu →
      auxConnected G w →
      w ∈ A →
      auxDegree G w = Delta →
      2 ≤ Delta →
      (∀ v : V, auxDegree G v ≤ Delta) →
      (
        (((auxIso G w 1).card : ℝ) / (Delta : ℝ) +
          (∑ e ∈ auxEdges G (auxLayer G w 1) (auxLayer G w 2),
            1 / ((Delta : ℝ) * ((auxDegree G e.2 : ℝ) - 1))) = 1) ∧
        (auxHolderOriginal G w Delta lam mu =
          auxHolderFirst G w Delta lam mu + auxHolderSecond G w Delta lam mu) ∧
        (auxHolderFirst G w Delta lam mu + auxHolderSecond G w Delta lam mu ≤
          auxHolderRight G w Delta lam mu) ∧
        (
          auxIndepPoly G A B lam mu = auxUpperProduct G A B lam mu →
          (
            (∀ e ∈ auxEdges G (auxLayer G w 1) (auxLayer G w 2),
              auxDegree G e.1 = Delta ∨ auxDegree G e.2 = 1) ∧
            (∀ u ∈ auxLayer G w 2, auxDegree G u = Delta) ∧
            (∀ u ∈ auxLayer G w 2, u ∉ auxIso G w 2 →
              auxNbrCount G u (auxLayer G w 3) = 0 ∨
              auxNbrCount G u (auxLayer G w 3) = auxDegree G u) ∧
            (∀ u ∈ auxLayer G w 2,
              1 ≤ auxNbrCount G u (auxLayer G w 1) ∧
              auxNbrCount G u (auxLayer G w 1) +
                auxNbrCount G u (auxLayer G w 3) = auxDegree G u) ∧
            (∀ u ∈ auxLayer G w 2, u ∉ auxIso G w 2 →
              auxNbrCount G u (auxLayer G w 3) = 0) ∧
            (∀ u ∈ auxLayer G w 2, u ∈ auxIso G w 2) ∧
            (∃ v ∈ auxLayer G w 1,
              auxCompleteBipartite G (auxLayer G w 1)
                (auxLayer G w 0 ∪ auxLayer G w 2) ∧
              (auxLayer G w 1).card = Delta ∧
              auxDegree G v =
                (auxLayer G w 0 ∪ auxLayer G w 2).card)
          )
        )
      )

end Audit.A3761s32
