import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3319s4

def PlanePoint := ℝ × ℝ

def OnLine (a b p : PlanePoint) : Prop :=
  (b.1 - a.1) * (p.2 - a.2) = (b.2 - a.2) * (p.1 - a.1)

def GeneralPosition (P : Finset PlanePoint) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P,
    p ≠ q → q ≠ r → p ≠ r → ¬ OnLine p q r

def SupportingAbove (P : Finset PlanePoint) (p : PlanePoint) : Prop :=
  ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ q ∈ P, a * q.1 + b * q.2 ≥ a * p.1 + b * p.2

def SupportingBelow (P : Finset PlanePoint) (p : PlanePoint) : Prop :=
  ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ q ∈ P, a * q.1 + b * q.2 ≤ a * p.1 + b * p.2

def IsKCup (P : Finset PlanePoint) (k : ℕ) : Prop :=
  P.card = k ∧ ∀ p ∈ P, SupportingAbove P p

def IsKCap (P : Finset PlanePoint) (k : ℕ) : Prop :=
  P.card = k ∧ ∀ p ∈ P, SupportingBelow P p

def CupCapProperty (N k l : ℕ) : Prop :=
  ∀ P : Finset PlanePoint,
    P.card = N → GeneralPosition P →
    ∃ Q ⊆ P, IsKCup Q k ∨ IsKCap Q l

noncomputable def f (k l : ℕ) : ℕ :=
  sInf {N : ℕ | CupCapProperty N k l}

def TripleColor (N : ℕ) := Fin N → Fin N → Fin N → Bool

def TransitiveColoring {N : ℕ} (c : TripleColor N) : Prop :=
  ∀ i₁ i₂ i₃ i₄ : Fin N,
    i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
    c i₁ i₂ i₃ = c i₂ i₃ i₄ →
    c i₁ i₂ i₄ = c i₁ i₂ i₃ ∧
      c i₁ i₃ i₄ = c i₁ i₂ i₃

def RedClique {N : ℕ} (c : TripleColor N) (S : Finset (Fin N)) (k : ℕ) : Prop :=
  S.card = k ∧ ∀ i₁ ∈ S, ∀ i₂ ∈ S, ∀ i₃ ∈ S, c i₁ i₂ i₃ = true

def BlueClique {N : ℕ} (c : TripleColor N) (S : Finset (Fin N)) (l : ℕ) : Prop :=
  S.card = l ∧ ∀ i₁ ∈ S, ∀ i₂ ∈ S, ∀ i₃ ∈ S, c i₁ i₂ i₃ = false

def CliqueColoringProperty (N k l : ℕ) : Prop :=
  ∀ c : TripleColor N,
    TransitiveColoring c →
    ∃ S : Finset (Fin N), RedClique c S k ∨ BlueClique c S l

noncomputable def g (k l : ℕ) : ℕ :=
  sInf {N : ℕ | CliqueColoringProperty N k l}

def claim_1 : Prop :=
  ∀ k l : ℕ, g k l = f k l ∧ f k l = (k + l - 4).choose (k - 2) + 1

end Audit.A3319s4
