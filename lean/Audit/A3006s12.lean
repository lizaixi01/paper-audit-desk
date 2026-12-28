import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s12

def pgHasCycleLength {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop :=
  3 ≤ m ∧
    ∃ hm : 0 < m, ∃ f : Fin m → V,
      Function.Injective f ∧
        ∀ i : Fin m,
          G.Adj (f i)
            (f ⟨(i.val + 1) % m, Nat.mod_lt (i.val + 1) hm⟩)

noncomputable def pgEdgeCount {V : Type} (G : SimpleGraph V) : ℕ :=
  G.edgeSet.ncard

def pgIsBipartite {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v

def pgConnected {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen G.Adj u v

def pgConnectedAfterDeleting {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ u w : V, u ≠ v → w ≠ v →
    Relation.ReflTransGen
      (fun x y : V => G.Adj x y ∧ x ≠ v ∧ y ≠ v) u w

def pgIsTwoConnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧
    pgConnected G ∧
    ∀ v : V, pgConnectedAfterDeleting G v

def pgIsLongestCycleLength {V : Type} (G : SimpleGraph V) (ell : ℕ) : Prop :=
  pgHasCycleLength G ell ∧
    ∀ m : ℕ, pgHasCycleLength G m → m ≤ ell

noncomputable def pgEx (n r : ℕ) : ℕ :=
  letI : DecidablePred
      (fun m : ℕ =>
        ∃ G : SimpleGraph (Fin n),
          ¬ pgHasCycleLength G r ∧ pgEdgeCount G = m) :=
    fun m =>
      Classical.propDecidable
        (∃ G : SimpleGraph (Fin n),
          ¬ pgHasCycleLength G r ∧ pgEdgeCount G = m)
  Nat.findGreatest
    (fun m : ℕ =>
      ∃ G : SimpleGraph (Fin n),
        ¬ pgHasCycleLength G r ∧ pgEdgeCount G = m)
    (n * n)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (n k ell : ℕ),
    Fintype.card V = n →
    2 * k + 1 ≤ n →
    5 ≤ 2 * k + 1 →
    pgIsTwoConnected G →
    ¬ pgHasCycleLength G (2 * k + 1) →
    ¬ pgIsBipartite G →
    n ^ 2 / 4 ≤ pgEdgeCount G →
    pgEdgeCount G = pgEx n (2 * k + 1) →
    pgIsLongestCycleLength G ell →
    ell ≤ 2 * k

end Audit.A3006s12
