import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9205

noncomputable def graphDegree {V : Type} [Fintype V] (G : SimpleGraph V)
    (a : V) : ℕ :=
  (@Finset.filter V (G.Adj a) (Classical.decPred _) Finset.univ).card

noncomputable def somborIndex {V : Type} [Fintype V] (G : SimpleGraph V) :
    ℝ :=
  (1 / 2) * ∑ p ∈ @Finset.filter (V × V) (fun p => G.Adj p.1 p.2)
      (Classical.decPred _) Finset.univ,
    Real.sqrt ((graphDegree G p.1 : ℝ) ^ 2 + (graphDegree G p.2 : ℝ) ^ 2)

def pushGraph {V W : Type} (G : SimpleGraph V) (f : V → W) :
    SimpleGraph W where
  Adj x y := x ≠ y ∧ ∃ a b, f a = x ∧ f b = y ∧ G.Adj a b
  symm := by
    refine ⟨?_⟩
    intro x y h
    obtain ⟨hxy, a, b, ha, hb, hab⟩ := h
    exact ⟨fun hh => hxy hh.symm, b, a, hb, ha, G.adj_symm hab⟩
  loopless := by
    refine ⟨?_⟩
    intro x h
    exact h.1 rfl

def disjointUnionGraph (k : ℕ) (V : ℕ → Type)
    (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Sigma fun i : Fin k => V i.val) where
  Adj a b := ∃ i u v, a = ⟨i, u⟩ ∧ b = ⟨i, v⟩ ∧ (G i.val).Adj u v
  symm := by
    refine ⟨?_⟩
    intro a b h
    obtain ⟨i, u, v, ha, hb, huv⟩ := h
    exact ⟨i, v, u, hb, ha, (G i.val).adj_symm huv⟩
  loopless := by
    refine ⟨?_⟩
    intro a h
    obtain ⟨i, u, v, ha, hb, huv⟩ := h
    rw [ha] at hb
    have huv_eq : u = v := by
      cases hb
      rfl
    rw [huv_eq] at huv
    exact (G i.val).irrefl huv

def claim_1 : Prop :=
  ∀ (k : ℕ) (V : ℕ → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)),
    (∀ i, i < k → (G i).Connected) →
    ∀ (W : Type) [Fintype W] [DecidableEq W]
      (f : (Sigma fun i : Fin k => V i.val) → W),
      (∀ a b, f a = f b → a.1 = b.1 → a = b) →
      (pushGraph (disjointUnionGraph k V G) f).Connected →
      somborIndex (pushGraph (disjointUnionGraph k V G) f) >
        ∑ i ∈ Finset.range k, somborIndex (G i)

end Audit.A9205
