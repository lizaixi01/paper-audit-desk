import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s7

def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val)
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro i h
    exact h.1 rfl⟩

def cartesianProd {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂) :
    SimpleGraph (V₁ × V₂) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1)
  symm := ⟨by
    intro p q h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1.symm, ?_⟩
      obtain ⟨hs⟩ := H.symm
      apply hs
      exact h2
    · refine Or.inr ⟨h1.symm, ?_⟩
      obtain ⟨hs⟩ := G.symm
      apply hs
      exact h2⟩
  loopless := ⟨by
    intro p h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · obtain ⟨hi⟩ := H.loopless
      apply hi
      exact h2
    · obtain ⟨hi⟩ := G.loopless
      apply hi
      exact h2⟩

inductive HasWalkLen {V : Type*} (G : SimpleGraph V) : V → V → ℕ → Prop
  | zero (u : V) : HasWalkLen G u u 0
  | succ {u v w : V} {n : ℕ} : G.Adj u v → HasWalkLen G v w n → HasWalkLen G u w (n + 1)

noncomputable def graphDist {V : Type*} (G : SimpleGraph V) (u v : V) : ℕ :=
  sInf {n : ℕ | HasWalkLen G u v n}

def isEdge {V : Type*} (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  ∃ u w : V, G.Adj u w ∧ e = s(u, w)

noncomputable def edgeDist {V : Type*} (G : SimpleGraph V) (e : Sym2 V) (v : V) : ℕ :=
  sInf {d : ℕ | ∃ u ∈ e, d = graphDist G u v}

def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e₁ e₂ : Sym2 V, isEdge G e₁ → isEdge G e₂ → e₁ ≠ e₂ →
    ∃ w ∈ S, edgeDist G e₁ w ≠ edgeDist G e₂ w

noncomputable def edim {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsEdgeMetricGenerator G S ∧ S.card = k}

def claim_1 : Prop :=
  ∀ r t : ℤ,
    edim (cartesianProd (cycleGraph (4 * r).toNat) (cycleGraph (4 * t).toNat)) = 3

end Audit.A3322s7
