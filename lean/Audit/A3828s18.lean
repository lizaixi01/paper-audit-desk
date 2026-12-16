import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s18

noncomputable def vnEntropy {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : ℝ :=
  if h : M.IsHermitian then
    -∑ i, h.eigenvalues i * Real.logb 2 (h.eigenvalues i)
  else 0

noncomputable def entropyDiag {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ :=
  -∑ i, p i * Real.logb 2 (p i)

def countOf {ι : Type} [DecidableEq ι] {N : ℕ} (j : ι) (s : Fin N → ι) : ℕ :=
  (Finset.univ.filter fun t => s t = j).card

def IsTypical {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (δ : ℝ) (p : ι → ℝ) (s : Fin N → ι) : Prop :=
  ∀ j : ι, |(countOf j s : ℝ) - p j * (N : ℝ)| < δ * (N : ℝ)

noncomputable def dimTypical {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (δ : ℝ) (p : ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun s : Fin N → ι => IsTypical δ p s).card

noncomputable def projTypical {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (δ : ℝ) (p : ι → ℝ) : Matrix (Fin N → ι) (Fin N → ι) ℂ := by
  classical
  exact Matrix.diagonal fun s => if IsTypical δ p s then (1 : ℂ) else 0

noncomputable def piTypical {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (δ : ℝ) (p : ι → ℝ) : Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  ((dimTypical N δ p : ℂ)⁻¹) • projTypical N δ p

def krausTensor {d dout K N : ℕ}
    (A : Fin K → Matrix (Fin dout) (Fin d) ℂ) (κ : Fin N → Fin K) :
    Matrix (Fin N → Fin dout) (Fin N → Fin d) ℂ :=
  fun t s => ∏ j : Fin N, A (κ j) (t j) (s j)

noncomputable def tensorChannel {d dout K N : ℕ}
    (A : Fin K → Matrix (Fin dout) (Fin d) ℂ)
    (P : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) :
    Matrix (Fin N → Fin dout) (Fin N → Fin dout) ℂ :=
  ∑ κ : Fin N → Fin K,
    krausTensor A κ * P * (krausTensor A κ).conjTranspose

noncomputable def maxProb {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ι → ℝ) : ℝ :=
  Finset.max' (Finset.univ.image p) (by simp)

noncomputable def minProb {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ι → ℝ) : ℝ :=
  Finset.min' (Finset.univ.image p) (by simp)

def claim_1 : Prop :=
  ∀ (d dout K : ℕ) [NeZero d] [NeZero dout] [NeZero K]
    (lam : Fin d → ℝ) (om : Fin dout → ℝ)
    (A : Fin K → Matrix (Fin dout) (Fin d) ℂ),
    (∀ j, 0 < lam j) → (∑ j, lam j) = 1 →
    (∀ j, 0 < om j) → (∑ j, om j) = 1 →
    (∑ k, (A k).conjTranspose * A k) = 1 →
    (∑ k, A k * Matrix.diagonal (fun j => (lam j : ℂ)) * (A k).conjTranspose)
      = Matrix.diagonal (fun j => (om j : ℂ)) →
    ∀ (delta1 ε : ℝ), 0 < delta1 → 0 < ε →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 < n →
      (∀ m : ℕ, ∀ sbar : Fin (m * n) → Fin d,
        IsTypical delta1 lam sbar →
        1 - ε ≤ ∑ κ : Fin (m * n) → Fin K,
          (((krausTensor A κ).conjTranspose *
            projTypical (m * n) (((d : ℝ) + 1) * delta1) om *
            krausTensor A κ) sbar sbar).re) →
      ∃ L : ℝ,
        Filter.Tendsto
          (fun m : ℕ => (dimTypical (m * n) (((d : ℝ) + 1) * delta1) om : ℝ) / (m : ℝ))
          Filter.atTop (nhds L) ∧
        vnEntropy (tensorChannel A (piTypical n delta1 lam)) ≤ L ∧
        L ≤ (n : ℝ) * (vnEntropy (Matrix.diagonal (fun j => (om j : ℂ))) +
          ((d : ℝ) + 1) * delta1 * (dout : ℝ) *
            Real.logb 2 (maxProb om / minProb om))

end Audit.A3828s18
