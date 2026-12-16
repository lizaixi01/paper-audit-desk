import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s17

noncomputable def larsCorr (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  fun j => ∑ i, X j i * (y i - μ i)

noncomputable def larsMax (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    h.choose
  else 0

noncomputable def larsAct (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun j => |larsCorr n m X y μ j| = larsMax n m X y μ)

noncomputable def larsSign (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  fun j => if 0 < larsCorr n m X y μ j then 1 else -1

noncomputable def larsXA (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (↑(larsAct n m X y μ)) ℝ :=
  fun i j => larsSign n m X y μ j * X j i

noncomputable def larsG (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) :
    Matrix (↑(larsAct n m X y μ)) (↑(larsAct n m X y μ)) ℝ :=
  (larsXA n m X y μ).transpose * (larsXA n m X y μ)

noncomputable def larsA (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Real.sqrt (∑ j, ∑ k, (larsG n m X y μ)⁻¹ j k))⁻¹

noncomputable def larsW (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) : ↑(larsAct n m X y μ) → ℝ :=
  fun j => larsA n m X y μ * ∑ k, (larsG n m X y μ)⁻¹ j k

noncomputable def larsU (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => ∑ j, larsXA n m X y μ i j * larsW n m X y μ j)

noncomputable def larsAvec (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  fun j => ∑ i, X j i * larsU n m X y μ i

noncomputable def larsCands (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) : Finset ℝ :=
  ((Finset.univ : Finset (Fin m)).filter
      (fun j => j ∉ larsAct n m X y μ)).biUnion
    (fun j =>
      ({(larsMax n m X y μ - larsCorr n m X y μ j) /
          (larsA n m X y μ - larsAvec n m X y μ j),
        (larsMax n m X y μ + larsCorr n m X y μ j) /
          (larsA n m X y μ + larsAvec n m X y μ j)} : Finset ℝ).filter (fun t => 0 < t))

noncomputable def larsGamma (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if (larsAct n m X y μ)ᶜ = ∅ then
    larsMax n m X y μ / larsA n m X y μ
  else if h : (larsCands n m X y μ).Nonempty then
    (larsCands n m X y μ).min' h
  else 0

noncomputable def larsMu (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => 0
  | k + 1 =>
    larsMu n m X y k +
      larsGamma n m X y (larsMu n m X y k) • larsU n m X y (larsMu n m X y k)

noncomputable def larsActive (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : ℕ → Finset (Fin m)
  | 0 => ∅
  | k + 1 => larsAct n m X y (larsMu n m X y k)

def locallyFixed (n m : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (y₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ U : Set (EuclideanSpace ℝ (Fin n)),
    IsOpen U ∧ y₀ ∈ U ∧
      ∀ y ∈ U, larsActive n m X y k = larsActive n m X y₀ k

def locallyLinear (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ U : Set (EuclideanSpace ℝ (Fin n)), ∃ M : Matrix (Fin n) (Fin n) ℝ,
    IsOpen U ∧ y₀ ∈ U ∧ ∀ y ∈ U, f y = WithLp.toLp 2 (M.mulVec (WithLp.ofLp y))

def claim_1 : Prop :=
  ∀ (n m : ℕ), 0 < m →
  ∀ X : Fin m → EuclideanSpace ℝ (Fin n),
    (∀ j, ∑ i, X j i = 0) →
    (∀ j, ∑ i, (X j i) ^ 2 = 1) →
    LinearIndependent ℝ X →
    ∃ G : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ k, k ≤ m → IsOpen (G k)) ∧
      (∀ k, k ≤ m → MeasureTheory.volume ((G k)ᶜ) = 0) ∧
      (∀ k, k ≤ m → ∀ y ∈ G k,
        locallyFixed n m X k y ∧ locallyFixed n m X (k + 1) y ∧
          ((larsActive n m X y (k + 1)) \ (larsActive n m X y k)).card = 1 ∧
          locallyLinear n (fun z => larsMu n m X z k) y) ∧
      (∀ k l, k ≤ l → l ≤ m → G l ⊆ G k)

end Audit.A3358s17
