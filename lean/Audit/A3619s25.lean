import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s25

noncomputable def claimDot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ r : Fin n, u r * v r

noncomputable def claimNorm {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  Real.sqrt (claimDot u u)

def claimConvexFn {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y

def claimConvexSet {n : ℕ} (X : Set (Fin n → ℝ)) : Prop :=
  ∀ x : Fin n → ℝ, x ∈ X → ∀ y : Fin n → ℝ, y ∈ X → ∀ t : ℝ,
    0 ≤ t → t ≤ 1 → t • x + (1 - t) • y ∈ X

def claimInter {n m : ℕ} (X : Fin m → Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin m, x ∈ X i}

def claimInterior {n m : ℕ} (X : Fin m → Set (Fin n → ℝ)) : Prop :=
  ∃ xbar : Fin n → ℝ, ∃ delta : ℝ,
    0 < delta ∧ xbar ∈ claimInter X ∧
      ∀ z : Fin n → ℝ, claimNorm (z - xbar) ≤ delta → z ∈ claimInter X

def claimBounded {n m : ℕ} (X : Fin m → Set (Fin n → ℝ)) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ i : Fin m, ∀ x : Fin n → ℝ, x ∈ X i → claimNorm x ≤ B

def claimSubgradient {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x g : Fin n → ℝ) : Prop :=
  ∀ y : Fin n → ℝ, f x + claimDot g (y - x) ≤ f y

def claimProjection {n : ℕ} (X : Set (Fin n → ℝ)) (z p : Fin n → ℝ) : Prop :=
  p ∈ X ∧ ∀ y : Fin n → ℝ, y ∈ X → claimNorm (z - p) ≤ claimNorm (z - y)

noncomputable def claimAverage {n m : ℕ} (x : Fin m → Fin n → ℝ) : Fin n → ℝ :=
  fun r : Fin n => (1 / (m : ℝ)) * ∑ j : Fin m, x j r

noncomputable def claimOptimal {n m : ℕ} (X : Fin m → Set (Fin n → ℝ))
    (f : Fin m → (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ claimInter X ∧
    ∀ y : Fin n → ℝ, y ∈ claimInter X →
      ∑ i : Fin m, f i x ≤ ∑ i : Fin m, f i y}

def claim_1 : Prop :=
  ∀ (n m : ℕ), 0 < m →
  ∀ (X : Fin m → Set (Fin n → ℝ)),
    (∀ i : Fin m, claimConvexSet (X i)) →
    (∀ i : Fin m, IsClosed (X i)) →
    claimInterior X →
    claimBounded X →
  ∀ (f : Fin m → (Fin n → ℝ) → ℝ),
    (∀ i : Fin m, claimConvexFn (f i)) →
  ∀ (x : Fin m → ℕ → Fin n → ℝ),
    (∀ i : Fin m, x i 0 ∈ X i) →
  ∀ (d : Fin m → ℕ → Fin n → ℝ),
  ∀ (alpha : ℕ → ℝ),
    (∀ k : ℕ, 0 < alpha k) →
    Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, alpha k) Filter.atTop Filter.atTop →
    Summable (fun k : ℕ => (alpha k) ^ 2) →
    (∀ i : Fin m, ∀ k : ℕ,
      claimSubgradient (f i) (claimAverage (fun j : Fin m => x j k)) (d i k)) →
    (∀ i : Fin m, ∀ k : ℕ,
      claimProjection (X i)
        (claimAverage (fun j : Fin m => x j k) - alpha k • d i k)
        (x i (k + 1))) →
  ∃ xstar : Fin n → ℝ,
    xstar ∈ claimOptimal X f ∧
    ∀ i : Fin m,
      Filter.Tendsto (fun k : ℕ => claimNorm (x i k - xstar))
        Filter.atTop (nhds 0)

end Audit.A3619s25
