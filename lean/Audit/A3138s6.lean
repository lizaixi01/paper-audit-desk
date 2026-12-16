import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s6

def evalAtN {t : ℕ} (Q : MvPolynomial (Fin (t + 1)) ℤ) (h : ℕ → ℤ) (W : ℤ) : ℤ :=
  MvPolynomial.eval (fun j : Fin (t + 1) => if j.val < t then h j.val else W) Q

def hFullOf {t Hn : ℕ} (h : Fin t → Fin Hn) : ℕ → ℤ :=
  fun s => if hs : s < t then ((h ⟨s, hs⟩).val : ℤ) + 1 else 0

def shiftFin {N : ℕ} (x : Fin N) (s : ℤ) : Fin N :=
  ⟨Int.toNat (((x.val : ℤ) - s) % (N : ℤ)), by
    have hN : 0 < (N : ℤ) := by
      exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt
    have h2 := Int.emod_lt_of_pos ((x.val : ℤ) - s) hN
    omega⟩

def mCoefficient {d S : ℕ} (m0 m1 : Fin d → Fin S) (ω : Fin d → Bool) (i : Fin d) : ℤ :=
  if ω i then ((m1 i).val : ℤ) + 1 else ((m0 i).val : ℤ) + 1

def shiftAmount {t d Hn S : ℕ} (Q : ℕ → MvPolynomial (Fin (t + 1)) ℤ) (W : ℤ)
    (h : Fin t → Fin Hn) (m0 m1 : Fin d → Fin S) (ω : Fin d → Bool) : ℤ :=
  ∑ i : Fin d, mCoefficient m0 m1 ω i * evalAtN (Q i.val) (hFullOf h) W

noncomputable def avgPowU (N S Hn t d : ℕ) (Q : ℕ → MvPolynomial (Fin (t + 1)) ℤ) (W : ℤ)
    (f : Fin N → ℝ) : ℝ :=
  (∑ h : Fin t → Fin Hn, ∑ m0 : Fin d → Fin S, ∑ m1 : Fin d → Fin S,
    ((∑ x : Fin N, ∏ ω : Fin d → Bool,
      f (shiftFin x (shiftAmount Q W h m0 m1 ω))) / (N : ℝ))) / ((S : ℝ) ^ (2 * d)) / ((Hn : ℝ) ^ t)

noncomputable def normU (N S Hn t d : ℕ) (Q : ℕ → MvPolynomial (Fin (t + 1)) ℤ) (W : ℤ)
    (f : Fin N → ℝ) : ℝ :=
  (avgPowU N S Hn t d Q W f) ^ (((2 : ℝ) ^ d)⁻¹)

noncomputable def claim_1 : Prop :=
  ∀ (N M S Hn Wnat k : ℕ) (W : ℤ) (t dvec : ℕ → ℕ)
    (Qfam : ∀ i : ℕ, ℕ → MvPolynomial (Fin (t i + 1)) ℤ),
    0 < N → 0 < M → S = Nat.sqrt M → 0 < S → 0 < Hn → 0 < Wnat → W = (Wnat : ℤ) →
    1 ≤ k →
    ∃ Qc : ℕ → MvPolynomial (Fin ((∑ i ∈ Finset.range k, t i) + 1)) ℤ,
      (∀ i : ℕ, i < k → ∀ p : ℕ, p < dvec i → ∀ h : ℕ → ℤ, ∀ w : ℤ,
        evalAtN (Qc ((∑ j ∈ Finset.range i, dvec j) + p)) h w =
          evalAtN (Qfam i p) (fun s => h ((∑ j ∈ Finset.range i, t j) + s)) w) ∧
      ∀ i : ℕ, i < k → ∀ g : Fin N → ℝ,
        normU N S Hn (t i) (dvec i) (Qfam i) W g ≤
          normU N S Hn (∑ i ∈ Finset.range k, t i) (∑ i ∈ Finset.range k, dvec i) Qc W g

end Audit.A3138s6
