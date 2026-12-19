import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7614

open scoped Classical
open SimpleGraph

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
variable {V : Type} [Fintype V]

noncomputable def ecc (G : SimpleGraph V) (x : V) := Finset.univ.sup (G.dist x)
noncomputable def xi (G : SimpleGraph V) := ∑ x : V, G.degree x * ecc G x
def geo (G : SimpleGraph V) {d : ℕ} (p : Fin (d+1) → V) : Prop :=
  ∀ i j, G.dist (p i) (p j) = Nat.dist i.val j.val

def links (u : V) (M : Finset V) (a b : V) : Prop :=
  (a = u ∧ b ∈ M) ∨ (b = u ∧ a ∈ M)

def branchAt (G : SimpleGraph V) (y : V) (M : Finset V) : Prop :=
  ∀ w ∈ M, ∀ v, G.Adj w v → v ∈ M ∨ v = y

def claim_12 : Prop :=
  ∀ (n d : ℕ) (G H : Graph n) (p : Fin (d+1) → Fin n) (L M N : Finset (Fin n)),
    let x := p 0
    let y := p (Fin.last d)
    1 ≤ d → G.IsTree → H.IsTree → geo G p →
    (∀ i, 0 < i.val → i.val < d → G.degree (p i) = 2) →
    Disjoint L M → Disjoint L N → Disjoint M N →
    (∀ u, u ∈ L ∪ M ∪ N ↔ u ∉ Set.range p) →
    2 ≤ G.degree x → L.Nonempty → (∀ u ∈ L, G.degree u = 1 ∧ G.Adj u x) →
    branchAt G y M → branchAt G y N → (∃ u ∈ M, G.Adj y u) →
    (∃! u, u ∈ N ∧ G.Adj y u) → 2 ≤ N.card →
    (let S := M.filter (G.Adj y)
     ∀ a b, H.Adj a b ↔ (G.Adj a b ∧ ¬links y S a b) ∨ links x S a b) →
    M.sup (G.dist y) ≤ N.sup (G.dist y) → xi G < xi H

end Audit.A7614
