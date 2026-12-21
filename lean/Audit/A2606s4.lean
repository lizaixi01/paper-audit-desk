import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2606s4

def IsWeighingMatrix (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) ∧
  W * W.transpose = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def AreUnbiased (n k : ℕ) (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsWeighingMatrix n k W₁ ∧
  IsWeighingMatrix n k W₂ ∧
  IsWeighingMatrix n k ((1 / Real.sqrt (k : ℝ)) • (W₁ * W₂.transpose))

def ExistsMUWM (f n k : ℕ) : Prop :=
  ∃ S : Finset (Matrix (Fin n) (Fin n) ℝ),
    S.card = f ∧
    (∀ W ∈ S, IsWeighingMatrix n k W) ∧
    (∀ W₁ ∈ S, ∀ W₂ ∈ S, W₁ ≠ W₂ → AreUnbiased n k W₁ W₂)

def IsLatinSquare (t : ℕ) (L : Fin t → Fin t → Fin t) : Prop :=
  (∀ i : Fin t, Function.Bijective (fun j => L i j)) ∧
  (∀ j : Fin t, Function.Bijective (fun i => L i j))

def AreSuitable (t : ℕ) (L₁ L₂ : Fin t → Fin t → Fin t) : Prop :=
  IsLatinSquare t L₁ ∧
  IsLatinSquare t L₂ ∧
  ∀ i₁ i₂ : Fin t, ∃! j : Fin t, L₁ i₁ j = L₂ i₂ j

def ExistsMSLS (f t : ℕ) : Prop :=
  ∃ S : Finset (Fin t → Fin t → Fin t),
    S.card = f ∧
    (∀ L ∈ S, IsLatinSquare t L) ∧
    (∀ L₁ ∈ S, ∀ L₂ ∈ S, L₁ ≠ L₂ → AreSuitable t L₁ L₂)

def claim_1 : Prop :=
  ∀ (n k t f : ℕ), 0 < n → 0 < k → n ≤ t →
    (∃ W : Matrix (Fin n) (Fin n) ℝ, IsWeighingMatrix n k W) →
    ExistsMSLS f t →
    ExistsMUWM f (t * n) (k ^ 2)

end Audit.A2606s4
