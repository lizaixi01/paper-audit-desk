import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s25

def colourSet {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (G : Fin n → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (u v : V) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (G i).Adj u v)

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (n ℓ : ℕ) (hn : 5 ≤ n) (hcard : Fintype.card V = n)
    (hℓ_lo : 3 ≤ ℓ) (hℓ_hi : ℓ ≤ n - 2)
    (G : Fin n → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hδ : ∀ i : Fin n, n ≤ 2 * (G i).minDegree)
    (x : Fin ℓ → V) (hx : Function.Injective x)
    (v : V) (hv : v ∉ Set.range x)
    (hN₁ : ∀ w : V, (G ⟨0, by omega⟩).Adj v w → w ∈ Set.range x)
    (hN₂ : ∀ w : V, (G ⟨1, by omega⟩).Adj v w → w ∈ Set.range x),
    let i₁ : Fin n := ⟨0, by omega⟩
    let i₂ : Fin n := ⟨1, by omega⟩
    let I₁ : Finset (Fin ℓ) :=
      Finset.univ.filter (fun i => i₁ ∈ colourSet G v (x (i + ⟨1, by omega⟩)))
    let I₂ : Finset (Fin ℓ) :=
      Finset.univ.filter (fun i => i₂ ∈ colourSet G v (x i))
    I₁.card + I₂.card ≥ (G i₁).minDegree + (G i₂).minDegree ∧
      (G i₁).minDegree + (G i₂).minDegree ≥ n ∧
      n > ℓ ∧
      ∃ j : Fin ℓ, j ∈ I₁ ∩ I₂

end Audit.A2897s25
