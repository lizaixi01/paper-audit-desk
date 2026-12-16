import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s16

def isLeft0909 {α β : Type} : α ⊕ β → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

def completeBipartite0909 (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) where
  Adj x y := isLeft0909 x ≠ isLeft0909 y
  symm := ⟨by intro x y h; exact Ne.symm h⟩
  loopless := ⟨by intro x h; exact h rfl⟩

instance instDecidableRelCompleteBipartite0909 (d : ℕ) :
    DecidableRel (completeBipartite0909 d).Adj :=
  fun x y => inferInstanceAs (Decidable (isLeft0909 x ≠ isLeft0909 y))

def disjointUnion0909 (t : ℕ) {V : Type} (G : SimpleGraph V) : SimpleGraph (Fin t × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    apply G.symm.1
    exact h.2⟩
  loopless := ⟨by
    intro x h
    have hn : ¬ G.Adj x.2 x.2 := by apply G.loopless.1
    exact hn h.2⟩

instance instDecidableRelDisjointUnion0909 (t : ℕ) {V : Type} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (disjointUnion0909 t G).Adj :=
  fun x y => inferInstanceAs (Decidable (x.1 = y.1 ∧ G.Adj x.2 y.2))

def indepPoly0909 (lam : ℝ) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ((Finset.univ : Finset V).powerset.filter
    (fun I : Finset V => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)).sum
    (fun I : Finset V => lam ^ I.card)

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), 0 < d →
    (∀ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card = d) →
    (∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v) →
    ∀ (lam : ℝ), 0 ≤ lam →
    indepPoly0909 lam (disjointUnion0909 d G) ≤
      indepPoly0909 lam (disjointUnion0909 (Fintype.card V / 2) (completeBipartite0909 d)) →
    indepPoly0909 lam G ≤
      (2 * (1 + lam) ^ d - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s16
