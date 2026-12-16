import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s27

noncomputable def larsSgn (r : ℝ) : ℝ := if r < 0 then -1 else if 0 < r then 1 else 0

noncomputable def larsCorr (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    Fin m → ℝ := fun j => ∑ i, X i j * (y i - μ i)

noncomputable def larsChat (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    ℝ := sSup (Set.range (fun j => |larsCorr n m X y μ j|))

noncomputable def larsActive (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j => |larsCorr n m X y μ j| = larsChat n m X y μ)
    (Classical.decPred _) Finset.univ

noncomputable def larsGram (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    Matrix (↥(larsActive n m X y μ)) (↥(larsActive n m X y μ)) ℝ :=
  fun a b => ∑ i,
    (larsSgn (larsCorr n m X y μ a.1) * X i a.1) *
      (larsSgn (larsCorr n m X y μ b.1) * X i b.1)

noncomputable def larsA (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) : ℝ :=
  (∑ a : ↥(larsActive n m X y μ), ∑ b : ↥(larsActive n m X y μ),
    Ring.inverse (larsGram n m X y μ) a b) ^ (-(1 / 2 : ℝ))

noncomputable def larsW (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ)
    (a : ↥(larsActive n m X y μ)) : ℝ :=
  larsA n m X y μ * ∑ b : ↥(larsActive n m X y μ), Ring.inverse (larsGram n m X y μ) a b

noncomputable def larsU (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => ∑ a : ↥(larsActive n m X y μ),
    larsSgn (larsCorr n m X y μ a.1) * X i a.1 * larsW n m X y μ a

noncomputable def larsAvec (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    Fin m → ℝ := fun j => ∑ i, X i j * larsU n m X y μ i

noncomputable def larsGamma (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    ℝ :=
  if (larsActive n m X y μ)ᶜ = ∅ then
    larsChat n m X y μ / larsA n m X y μ
  else
    sInf {r : ℝ | 0 < r ∧ ∃ j ∈ (larsActive n m X y μ)ᶜ,
      r = (larsChat n m X y μ - larsCorr n m X y μ j) /
          (larsA n m X y μ - larsAvec n m X y μ j) ∨
      r = (larsChat n m X y μ + larsCorr n m X y μ j) /
          (larsA n m X y μ + larsAvec n m X y μ j)}

noncomputable def larsD (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y μ : Fin n → ℝ) :
    Fin m → ℝ :=
  fun j => if h : j ∈ larsActive n m X y μ then
    larsSgn (larsCorr n m X y μ j) * larsW n m X y μ ⟨j, h⟩ else 0

noncomputable def larsBeta (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) :
    ℕ → Fin m → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun j =>
    larsBeta n m X y k j +
      larsGamma n m X y (X.mulVec (larsBeta n m X y k)) *
        larsD n m X y (X.mulVec (larsBeta n m X y k)) j

noncomputable def larsMu (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (k : ℕ) : Fin n → ℝ := X.mulVec (larsBeta n m X y k)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ),
    (∑ i, y i = 0) →
    (∀ j : Fin m, ∑ i, X i j = 0) →
    (∀ j : Fin m, ∑ i, (X i j) ^ 2 = 1) →
    LinearIndependent ℝ (fun j : Fin m => fun i : Fin n => X i j) →
    ∀ k : ℕ, k ≤ m →
      larsMu n m X y k = X.mulVec (larsBeta n m X y k) ∧
      (Finset.univ.filter (fun j : Fin m => larsBeta n m X y k j ≠ 0)).card = k

end Audit.A3358s27
