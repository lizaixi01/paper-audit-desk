import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s14

noncomputable def HarmonicNumber (k : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 1 k) (fun i => 1 / (i : ℝ))

def IncreasingIntegers (T : ℕ) (A : List ℕ) : Prop :=
  A.length = T ∧ A.Pairwise (fun a b => a < b)

def NonIncreasingReals (T : ℕ) (B : List ℝ) : Prop :=
  B.length = T ∧ B.Pairwise (fun a b => a ≥ b)

noncomputable def spread (ell : List ℕ → List ℝ → ℝ) (m : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ T : ℕ, x = (T : ℝ) ∧ ∀ A : List ℕ, IncreasingIntegers T A →
    ∀ B : List ℝ, NonIncreasingReals T B → m ≤ ell A B}

def SpreadBounded (ell : List ℕ → List ℝ → ℝ) (S : ℝ → ℝ) : Prop :=
  ∀ m : ℝ, 0 ≤ m → spread ell m ≤ S m

def ConcaveFunction (S : ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ t → t ≤ 1 →
    t * S x + (1 - t) * S y ≤ S (t * x + (1 - t) * y)

noncomputable def competitiveRatioPM (Sigma : Type) (Pred : Type)
    (inputCR : Sigma → Pred → ℝ) (opt : Sigma → ℝ)
    (error : Pred → Sigma → ℝ) (epsilon : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ σ : Sigma, ∃ h : Pred,
    error h σ ≤ epsilon * opt σ ∧ x = inputCR σ h}

def claim_1 : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k →
    ∀ Sigma : Type, ∀ Pred : Type,
    ∀ lengthOf : Sigma → ℕ, (∀ σ : Sigma, lengthOf σ = n) →
    ∀ opt : Sigma → ℝ,
    ∀ error : Pred → Sigma → ℝ,
    ∀ inputCR : ℝ → Sigma → Pred → ℝ,
    ∀ gamma epsilon : ℝ, 0 < gamma → 0 ≤ epsilon →
    ∀ ell : List ℕ → List ℝ → ℝ,
    ∀ S : ℝ → ℝ,
      SpreadBounded ell S →
      ConcaveFunction S →
      competitiveRatioPM Sigma Pred (inputCR gamma) opt error epsilon ≤
        2 * min (1 + (1 + gamma) / gamma * S epsilon)
          (min (gamma * HarmonicNumber k) (k : ℝ))

end Audit.A3492s14
