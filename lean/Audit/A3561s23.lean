import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s23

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

def twoColorable {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v

def uniqueOddCycle {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ k C E, oddCycle G k C E ∧
    ∀ j D F, oddCycle G j D F → D = C ∧ F = E

def cover {V : Type} [DecidableEq V] (edges : Finset (Finset V)) (P : Finset V) : Prop :=
  ∀ e ∈ edges, (P ∩ e).Nonempty

def minimalCover {V : Type} [Fintype V] [DecidableEq V] (edges : Finset (Finset V))
    (P : Finset V) : Prop :=
  cover edges P ∧ ∀ Q, cover edges Q → Q ⊆ P → Q = P

def graphRestriction {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Finset (Finset V) :=
  (graphEdges G).filter (· ⊆ C)

inductive Expansion {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Finset V → Prop where
  | start (cycles : List (ℕ × Finset V)) (nonempty : cycles ≠ [])
      (odd : ∀ a ∈ cycles, ∃ E, oddCycle G a.1 a.2 E)
      (separated : cycles.Pairwise (fun a b => Disjoint a.2 b.2)) :
      Expansion G (1 + (cycles.map Prod.fst).sum)
        ((cycles.map (fun a => neighborhood G a.2)).foldr (· ∪ ·) ∅)
  | extend {t : ℕ} {P : Finset V} (reached : Expansion G t P) {x : V} (hx : x ∈ P) :
      Expansion G (t+1) (P ∪ Finset.univ.filter (fun w => G.Adj x w))

noncomputable def generatedPrimes {V : Type} [Fintype V] [DecidableEq V]
    (K : Type) [Field K] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    Set (Ideal (MvPolynomial V K)) :=
  {p | p ∉ (edgeIdeal K G).minimalPrimes ∧
    ∃ P Q : Finset V, Expansion G t P ∧ Q ⊆ Finset.univ \ P ∧
      minimalCover (graphRestriction G (Finset.univ \ P)) Q ∧
      p = variableIdeal K (P ∪ Q)}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ),
    G.Connected → ¬ twoColorable G → stabilityIndex (edgeIdeal K G) N →
    let leaves := (Finset.univ.filter (fun v : V =>
      (Finset.univ.filter (fun w : V => G.Adj v w)).card = 1)).card
    associated (edgeIdeal K G) N = (edgeIdeal K G).minimalPrimes ∪ generatedPrimes K G N ∧
    (∀ k : ℕ, (∃ C E, oddCycle G k C E) →
      (∀ j C E, oddCycle G j C E → k ≤ j) →
      N ≤ Fintype.card V - k - leaves) ∧
    (uniqueOddCycle G →
      (∀ t : ℕ, 1 ≤ t → associated (edgeIdeal K G) t = (edgeIdeal K G).minimalPrimes ∪ generatedPrimes K G t) ∧
      (∀ t : ℕ, 1 ≤ t → associated (edgeIdeal K G) t ⊆ associated (edgeIdeal K G) (t+1))) ∧
    (∀ (p : Ideal (MvPolynomial V K)) (N₀ : ℕ), p ∈ associated (edgeIdeal K G) N →
      1 ≤ N₀ → p ∈ generatedPrimes K G N₀ →
      (∀ j : ℕ, 1 ≤ j → p ∈ generatedPrimes K G j → N₀ ≤ j) →
      ∀ t : ℕ, N₀ ≤ t → p ∈ associated (edgeIdeal K G) t)

end Audit.A3561s23
