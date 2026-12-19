import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7499

def increasingPrefix (k : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i < j → j < k → a i < a j

noncomputable def values (k : ℕ) (a : ℕ → ℝ) : Finset ℝ :=
  (Finset.range k).image a

noncomputable def gap (a : ℕ → ℝ) (i : ℕ) : ℝ := a (i + 1) - a i

noncomputable def sums (A B : Finset ℝ) : Finset ℝ :=
  Finset.image₂ (fun x y => x + y) A B

noncomputable def diffs (A B : Finset ℝ) : Finset ℝ :=
  Finset.image₂ (fun x y => x - y) A B

def unequalGaps (k : ℕ) (a : ℕ → ℝ) : Prop :=
  Set.InjOn (gap a) (↑(Finset.range (k - 1)) : Set ℕ)

def convexGaps (k : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, i + 2 < k → gap a i < gap a (i + 1)

def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (a : ℕ → ℝ) (B : Finset ℝ),
    increasingPrefix k a → unequalGaps k a →
    let r := ((sums (values k a) B).card : ℝ)
    c * k * Real.sqrt (B.card : ℝ) ≤ r ∧
    (B.card = k → c * k * Real.sqrt (k : ℝ) ≤ r)

def claim_2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
    ∀ (k : ℕ) (a : ℕ → ℝ) (B : Finset ℝ), increasingPrefix k a →
      δ * k ≤ (((Finset.range (k - 1)).image (gap a)).card : ℝ) →
      c * k * Real.sqrt (B.card : ℝ) ≤ ((sums (values k a) B).card : ℝ)

def claim_3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (a a' : ℕ → ℝ) (B B' : Finset ℝ),
    0 < k → increasingPrefix k a → increasingPrefix k a' →
    Set.InjOn (fun i => (gap a i, gap a' i)) (↑(Finset.range (k - 1)) : Set ℕ) →
    let p := ((sums (values k a) B).card : ℝ) * ((sums (values k a') B').card : ℝ)
    c * Real.sqrt ((k : ℝ)^3 * B.card * B'.card) ≤ p ∧
    (B.card = k → B'.card = k → c * (k : ℝ)^2 * Real.sqrt (k : ℝ) ≤ p)

def claim_4 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (F : ℝ → ℝ), StrictConvexOn ℝ Set.univ F →
    ∀ A : Finset ℝ,
      (∀ B C : Finset ℝ, B.card = A.card → C.card = A.card →
        c * (A.card : ℝ)^((5 : ℝ) / 4) ≤
          max ((sums A B).card : ℝ) ((sums (A.image F) C).card : ℝ)) ∧
      c * (A.card : ℝ)^((5 : ℝ) / 4) ≤ ((sums A (A.image F)).card : ℝ)

def claim_5 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (a : ℕ → ℝ),
    increasingPrefix k a → convexGaps k a →
    let A := values k a
    (∀ A' : Finset ℝ, A' ⊆ A →
      c * A'.card * k ≤ ((diffs (sums A' A) A).card : ℝ)) ∧
    c * (k : ℝ)^3 ≤ ((diffs A A).card : ℝ) * ((sums A A).card : ℝ)

def claim_6 : Prop :=
  ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧
    ∀ (k : ℕ) (a : ℕ → ℝ), k₀ ≤ k → increasingPrefix k a → convexGaps k a →
      (k : ℝ)^((8 : ℝ) / 5) ≤
        C * ((diffs (values k a) (values k a)).card : ℝ) * (Real.log (k : ℝ))^d

end Audit.A7499
