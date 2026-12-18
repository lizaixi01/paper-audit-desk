import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s25

open Finset
open scoped Pointwise

def graphEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  (((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter (fun p => G.Adj p.1 p.2)).image
    (fun p => ({p.1, p.2} : Finset V))

noncomputable def edgeIdeal {V : Type} [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Ideal (MvPolynomial V K) :=
  Ideal.span ((fun e : Finset V => ∏ v ∈ e, (MvPolynomial.X v : MvPolynomial V K)) ''
    (graphEdges G : Set (Finset V)))

noncomputable def variableIdeal {V : Type} (K : Type) [Field K] (P : Finset V) :
    Ideal (MvPolynomial V K) :=
  Ideal.span ((fun v : V => (MvPolynomial.X v : MvPolynomial V K)) '' (P : Set V))

noncomputable def associated {V : Type} {K : Type} [Field K] (I : Ideal (MvPolynomial V K)) (t : ℕ) :
    Set (Ideal (MvPolynomial V K)) :=
  associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I ^ t)

def stabilityIndex {V : Type} [Fintype V] [DecidableEq V] {K : Type} [Field K]
    (I : Ideal (MvPolynomial V K)) (N : ℕ) : Prop :=
  1 ≤ N ∧ (∀ t : ℕ, N ≤ t → associated I t = associated I N) ∧
    (∀ M : ℕ, 1 ≤ M → (∀ t : ℕ, M ≤ t → associated I t = associated I M) → N ≤ M)

def oddCycle {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (C : Finset V) (E : Finset (Sym2 V)) : Prop :=
  1 ≤ k ∧ ∃ v : Fin (2*k+1) ↪ V,
    (∀ i : Fin (2*k+1), G.Adj (v i) (v ⟨(i.val+1) % (2*k+1), Nat.mod_lt _ (Nat.zero_lt_succ (2*k))⟩)) ∧
    C = Finset.univ.image v ∧
    E = Finset.univ.image (fun i : Fin (2*k+1) =>
      s(v i, v ⟨(i.val+1) % (2*k+1), Nat.mod_lt _ (Nat.zero_lt_succ (2*k))⟩))

def neighborhood {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Finset V :=
  C ∪ Finset.univ.filter (fun w => ∃ u ∈ C, G.Adj u w)

def oddCycleWithLoops {V : Type} [DecidableEq V] (G : SimpleGraph V) (L : Finset V)
    (k : ℕ) (C : Finset V) (E : Finset (Sym2 V)) : Prop :=
  (k = 0 ∧ ∃ v ∈ L, C = {v} ∧ E = ∅) ∨ oddCycle G k C E

def uniqueCycleWithLoops {V : Type} [DecidableEq V] (G : SimpleGraph V) (L : Finset V) : Prop :=
  ∃ k C E, oddCycleWithLoops G L k C E ∧
    ∀ j D F, oddCycleWithLoops G L j D F → D = C ∧ F = E

inductive Expansion {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) : ℕ → Finset V → Prop where
  | start (cycles : List (ℕ × Finset V)) (nonempty : cycles ≠ [])
      (odd : ∀ a ∈ cycles, ∃ E, oddCycleWithLoops G L a.1 a.2 E)
      (separated : cycles.Pairwise (fun a b => Disjoint a.2 b.2)) :
      Expansion G L (1 + (cycles.map Prod.fst).sum)
        ((cycles.map (fun a => neighborhood G a.2)).foldr (· ∪ ·) ∅)
  | extend {t : ℕ} {P : Finset V} (reached : Expansion G L t P) {x : V} (hx : x ∈ P) :
      Expansion G L (t+1) (P ∪ Finset.univ.filter (fun w => G.Adj x w))

def coverWithLoops {V : Type} [DecidableEq V] (G : SimpleGraph V) (L U P : Finset V) : Prop :=
  P ⊆ U ∧ (∀ v ∈ L, v ∈ U → v ∈ P) ∧
  (∀ v ∈ U, ∀ w ∈ U, G.Adj v w → v ∈ P ∨ w ∈ P)

def minimalCover {V : Type} [DecidableEq V] (G : SimpleGraph V) (L U P : Finset V) : Prop :=
  coverWithLoops G L U P ∧ ∀ Q : Finset V, coverWithLoops G L U Q → Q ⊆ P → Q = P

noncomputable def generatedPrimes {V : Type} [Fintype V] [DecidableEq V]
    (K : Type) [Field K] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D L : Finset V) (I : Ideal (MvPolynomial V K)) (t : ℕ) :
    Set (Ideal (MvPolynomial V K)) :=
  {p | p ∉ I.minimalPrimes ∧
    ∃ P Q : Finset V, Expansion G L t P ∧
      minimalCover G L (Finset.univ \ (D ∪ P)) Q ∧
      p = variableIdeal K (D ∪ P ∪ Q)}


noncomputable def powerIdeal {V : Type} [Fintype V] [DecidableEq V]
    (K : Type) [Field K] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) (s : V → ℕ) : Ideal (MvPolynomial V K) :=
  Ideal.span ((fun v : V => (MvPolynomial.X v : MvPolynomial V K) ^ s v) '' (L : Set V)) ⊔
    edgeIdeal K G

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Powers : Finset V) (s : V → ℕ) (N : ℕ),
    (∀ v ∈ Powers, 1 ≤ s v) →
    let D := Powers.filter (fun v => s v = 1)
    let L := Powers.filter (fun v => 2 ≤ s v)
    (∀ u ∈ D, ∀ v : V, ¬ G.Adj u v) →
    (∃ v : V, v ∉ D) →
    (∀ u v : V, u ∉ D → v ∉ D → G.Reachable u v) →
    (∃ k C E, oddCycleWithLoops G L k C E) →
    let I := powerIdeal K G Powers s
    stabilityIndex I N →
    let leaves := (Finset.univ.filter (fun v : V =>
      v ∉ D ∧ v ∉ L ∧ (Finset.univ.filter (fun w : V => G.Adj v w)).card = 1)).card
    associated (I) N = (I).minimalPrimes ∪ generatedPrimes K G D L I N ∧
    (∀ k : ℕ, (∃ C E, oddCycleWithLoops G L k C E) →
      (∀ j C E, oddCycleWithLoops G L j C E → k ≤ j) →
      N ≤ (Finset.univ \ D).card - k - leaves) ∧
    (uniqueCycleWithLoops G L →
      (∀ t : ℕ, 1 ≤ t → associated (I) t = (I).minimalPrimes ∪ generatedPrimes K G D L I t) ∧
      (∀ t : ℕ, 1 ≤ t → associated (I) t ⊆ associated (I) (t+1))) ∧
    (∀ (p : Ideal (MvPolynomial V K)) (N₀ : ℕ), p ∈ associated (I) N →
      1 ≤ N₀ → p ∈ generatedPrimes K G D L I N₀ →
      (∀ j : ℕ, 1 ≤ j → p ∈ generatedPrimes K G D L I j → N₀ ≤ j) →
      ∀ t : ℕ, N₀ ≤ t → p ∈ associated (I) t)

end Audit.A3561s25
