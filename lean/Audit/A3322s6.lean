import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s6

def fanAdj (n : ℕ) : Option (Fin n) → Option (Fin n) → Prop
  | none, some _ => True
  | some _, none => True
  | some i, some j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | _, _ => False

def fanGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj := fanAdj n
  symm := by
    constructor
    intro v w h
    cases v with
    | none =>
      cases w with
      | none => cases h
      | some j => trivial
    | some i =>
      cases w with
      | none => trivial
      | some j =>
        cases h with
        | inl h1 => exact Or.inr h1
        | inr h2 => exact Or.inl h2
  loopless := by
    constructor
    intro v h
    cases v with
    | none => cases h
    | some i =>
      cases h with
      | inl h1 => omega
      | inr h2 => omega

noncomputable def distVertexEdge {V : Type} (G : SimpleGraph V) (v : V) (e : Sym2 V) : ℕ :=
  min (G.dist e.out.1 v) (G.dist e.out.2 v)

def IsEdgeMetricGenerator {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ e₁ e₂ : Sym2 V, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    ∃ w ∈ S, distVertexEdge G w e₁ ≠ distVertexEdge G w e₂

noncomputable def edim {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G (S : Set V)}

def claim_1 : Prop :=
  ∀ n : ℕ,
    (((n = 1 ∨ n = 2 ∨ n = 3) → edim (fanGraph n) = n) ∧
      (4 ≤ n → edim (fanGraph n) = n - 1))

end Audit.A3322s6
