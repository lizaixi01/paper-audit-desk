import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s14

noncomputable def edgesOf (V : Type) (G : SimpleGraph V) : Set (Sym2 V) :=
  {e | ∃ u v : V, u ≠ v ∧ G.Adj u v ∧ e = s(u, v)}

noncomputable def vertexSetOf (V : Type) (M : Set (Sym2 V)) : Set V :=
  {v | ∃ e ∈ M, v ∈ e}

def IsMatchingOn (V : Type) (M : Set (Sym2 V)) : Prop :=
  ∀ v : V, ∀ e ∈ M, ∀ f ∈ M, v ∈ e → v ∈ f → e = f

noncomputable def colourSet (V : Type) (n : ℕ) (G : ℕ → SimpleGraph V) (e : Sym2 V) : Set ℕ :=
  {i | 1 ≤ i ∧ i ≤ n / 2 ∧ e ∈ edgesOf V (G i)}

def IsPartialTransversal (V : Type) (n : ℕ) (G : ℕ → SimpleGraph V)
    (M : Set (Sym2 V)) (φ : Sym2 V → ℕ) : Prop :=
  IsMatchingOn V M ∧
  (∀ e ∈ M, 1 ≤ φ e ∧ φ e ≤ n / 2) ∧
  (∀ e ∈ M, ∀ f ∈ M, φ e = φ f → e = f) ∧
  (∀ e ∈ M, e ∈ edgesOf V (G (φ e)))

def IsFullTransversal (V : Type) (n : ℕ) (G : ℕ → SimpleGraph V)
    (M : Set (Sym2 V)) (φ : Sym2 V → ℕ) : Prop :=
  IsPartialTransversal V n G M φ ∧ ∀ i, 1 ≤ i → i ≤ n / 2 → ∃ e ∈ M, φ e = i

noncomputable def arcSet (V : Type) (n : ℕ) (G : ℕ → SimpleGraph V)
    (M : Set (Sym2 V)) (φ : Sym2 V → ℕ) : Set (V × V) :=
  {p | p.1 ≠ p.2 ∧ ∃ w : V, s(p.1, w) ∈ M ∧ p.2 ≠ w ∧
    φ s(p.1, w) ∈ colourSet V n G s(p.1, p.2)}

noncomputable def inDegreeD (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (G : ℕ → SimpleGraph V)
    (M : Set (Sym2 V)) (φ : Sym2 V → ℕ) (x : V) : ℕ :=
  Set.ncard {u : V | (u, x) ∈ arcSet V n G M φ}

noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (G : ℕ → SimpleGraph V),
    2 ≤ n → Even n →
    Fintype.card V = n →
    (∀ i, 1 ≤ i → i ≤ n / 2 → ∀ v : V,
      n / 2 ≤ Set.ncard {u : V | (G i).Adj v u}) →
    (∀ (M : Set (Sym2 V)) (φ : Sym2 V → ℕ),
      IsFullTransversal V n G M φ → vertexSetOf V M = Set.univ → False) →
    ∀ (M : Set (Sym2 V)) (φ : Sym2 V → ℕ),
      IsPartialTransversal V n G M φ →
      Set.ncard M = n / 2 - 1 →
      (∀ (N : Set (Sym2 V)) (ψ : Sym2 V → ℕ),
        IsPartialTransversal V n G N ψ → Set.ncard N ≤ Set.ncard M) →
      (∀ i, 1 ≤ i → i ≤ n / 2 → (∀ e ∈ M, φ e ≠ i) →
        ∀ x ∈ vertexSetOf V Mᶜ,
          inDegreeD V n G M φ x ≤ (n / 2 - 1) - 1) →
      ∀ x y z z' : V,
        s(x, y) ∈ M →
        φ s(x, y) = 2 →
        1 ∈ colourSet V n G s(y, z) →
        inDegreeD V n G M φ x ≥ (n / 2 - 1) - 1 →
        z ≠ z' →
        vertexSetOf V Mᶜ = {z, z'} →
        2 ∉ colourSet V n G s(x, z') →
        2 ∉ colourSet V n G s(y, z') →
        n / 2 ≤ Set.ncard {v : V | (G 2).Adj z' v ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z'}

end Audit.A2897s14
