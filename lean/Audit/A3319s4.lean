import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3319s4

def fst (p : ℝ × ℝ) : ℝ := p.1

def snd (p : ℝ × ℝ) : ℝ := p.2

def GeneralPosition (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, p ≠ q → p ≠ r → q ≠ r →
    ¬ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      a * fst p + b * snd p = c ∧ a * fst q + b * snd q = c ∧ a * fst r + b * snd r = c

def InConvexPosition (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ X, p ∉ convexHull ℝ ((X.erase p : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))

def IsCup (X : Finset (ℝ × ℝ)) : Prop :=
  InConvexPosition X ∧
  ∀ p ∈ X, ∃ m b : ℝ,
    snd p = m * fst p + b ∧
    ∀ q ∈ X, q ≠ p → m * fst q + b ≤ snd q

def IsCap (X : Finset (ℝ × ℝ)) : Prop :=
  InConvexPosition X ∧
  ∀ p ∈ X, ∃ m b : ℝ,
    snd p = m * fst p + b ∧
    ∀ q ∈ X, q ≠ p → snd q ≤ m * fst q + b

def HasCup (X : Finset (ℝ × ℝ)) (k : ℕ) : Prop :=
  ∃ Y : Finset (ℝ × ℝ), Y ⊆ X ∧ Y.card = k ∧ IsCup Y

def HasCap (X : Finset (ℝ × ℝ)) (l : ℕ) : Prop :=
  ∃ Y : Finset (ℝ × ℝ), Y ⊆ X ∧ Y.card = l ∧ IsCap Y

noncomputable def f (k l : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ X : Finset (ℝ × ℝ), X.card = N → GeneralPosition X →
    HasCup X k ∨ HasCap X l}

def TransitiveColoring (N : ℕ) (c : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ i₁ i₂ i₃ i₄ : ℕ, 1 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ < i₄ → i₄ ≤ N →
    (c i₁ i₂ i₃ = true → c i₂ i₃ i₄ = true → c i₁ i₂ i₄ = true ∧ c i₁ i₃ i₄ = true) ∧
    (c i₁ i₂ i₃ = false → c i₂ i₃ i₄ = false → c i₁ i₂ i₄ = false ∧ c i₁ i₃ i₄ = false)

def RedClique (N : ℕ) (c : ℕ → ℕ → ℕ → Bool) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, 1 ≤ i ∧ i ≤ N) ∧
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → c i j k = true

def BlueClique (N : ℕ) (c : ℕ → ℕ → ℕ → Bool) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, 1 ≤ i ∧ i ≤ N) ∧
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → c i j k = false

noncomputable def g (k l : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ c : ℕ → ℕ → ℕ → Bool, TransitiveColoring N c →
    (∃ S : Finset ℕ, S.card = k ∧ RedClique N c S) ∨
    (∃ S : Finset ℕ, S.card = l ∧ BlueClique N c S)}

def claim_1 : Prop :=
  ∀ k l : ℕ, 2 ≤ k → 2 ≤ l →
    g k l = f k l ∧ f k l = Nat.choose (k + l - 4) (k - 2) + 1

end Audit.A3319s4
