import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s9

def e2 {V : Type} (a b : V) : Sym2 V := Sym2.mk a b

def IsMatchGraph (V : Type) (H : SimpleGraph V) : Prop :=
  ∀ a b c : V, H.Adj a b → H.Adj a c → b = c

def ColourValid (V ι : Type) (G : ι → SimpleGraph V) (H : SimpleGraph V)
    (φ : Sym2 V → ι) : Prop :=
  ∀ e : Sym2 V, e ∈ H.edgeSet → ∀ a b : V, e = e2 a b → (G (φ e)).Adj a b

def ColourInjective (V ι : Type) (H : SimpleGraph V) (φ : Sym2 V → ι) : Prop :=
  ∀ e : Sym2 V, e ∈ H.edgeSet → ∀ f : Sym2 V, f ∈ H.edgeSet → φ e = φ f → e = f

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type) [DecidableEq V] [Fintype V],
    Fintype.card V = n →
    2 ≤ n →
    Even n →
    ∀ G : Fin (n / 2) → SimpleGraph V,
      (∀ (i : Fin (n / 2)) (v : V), n / 2 ≤ ((G i).neighborSet v).ncard) →
      ∀ (M : SimpleGraph V) (φ : Sym2 V → Fin (n / 2)),
        IsMatchGraph V M →
        ColourValid V (Fin (n / 2)) G M φ →
        ColourInjective V (Fin (n / 2)) M φ →
        M.edgeSet.ncard = n / 2 - 1 →
        ∀ (x x' y y' : V) (i0 : Fin (n / 2)),
          M.Adj y y' →
          (∀ u : V, ¬ M.Adj x u ∧ ¬ M.Adj x' u) →
          x ≠ x' →
          x ≠ y →
          x ≠ y' →
          x' ≠ y →
          x' ≠ y' →
          y ≠ y' →
          (∀ e : Sym2 V, e ∈ M.edgeSet → φ e ≠ i0) →
          (G (φ (e2 y y'))).Adj x y →
          (G i0).Adj x' y' →
          ∃ (H' : SimpleGraph V) (φ' : Sym2 V → Fin (n / 2)),
            H'.edgeSet =
              insert (e2 x y) (insert (e2 x' y') (M.edgeSet \ {e2 y y'})) ∧
            IsMatchGraph V H' ∧
            (∀ v : V, ∃ u : V, H'.Adj v u) ∧
            ColourValid V (Fin (n / 2)) G H' φ' ∧
            ColourInjective V (Fin (n / 2)) H' φ' ∧
            (∀ i : Fin (n / 2), ∃ e : Sym2 V, e ∈ H'.edgeSet ∧ φ' e = i) ∧
            φ' (e2 x y) = φ (e2 y y') ∧
            φ' (e2 x' y') = i0 ∧
            ∀ e : Sym2 V, e ∈ M.edgeSet → e ≠ e2 y y' → φ' e = φ e

end Audit.A2897s9
