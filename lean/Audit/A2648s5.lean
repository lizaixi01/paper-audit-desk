import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2648s5

open Classical

noncomputable def polyFromCoeffs {K : Type} [Semiring K] (m : ℕ) (c : Fin m → K) : Polynomial K :=
  ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

noncomputable def prefixQ {K : Type} [CommRing K] {J : ℕ}
    (p : Fin J → Polynomial K) (ν : Fin J → ℕ) (j : ℕ) : Polynomial K :=
  ∏ i : Fin J, if (i : ℕ) < j then p i ^ ν i else 1

noncomputable def badSet {K : Type} [Field K] [Fintype K] {n J : ℕ}
    (a d_arr : Fin n → Polynomial K) (p : Fin J → Polynomial K) (ν : Fin J → ℕ)
    (Q : Polynomial K) (j : ℕ) : Finset (Fin Q.natDegree → K) :=
  Finset.univ.filter fun c =>
    ∃ i : Fin n,
      d_arr i ∣ prefixQ p ν j ∧
      ¬ (d_arr i ∣ prefixQ p ν (j - 1)) ∧
      d_arr i ∣ polyFromCoeffs Q.natDegree c - a i

noncomputable def alphaVal {K : Type} [Field K] [Fintype K] {n J : ℕ}
    (a d_arr : Fin n → Polynomial K) (p : Fin J → Polynomial K) (ν : Fin J → ℕ)
    (Q : Polynomial K) (j : ℕ) (c : Fin Q.natDegree → K) : ℝ :=
  let fibre := Finset.univ.filter fun c' : Fin Q.natDegree → K =>
    prefixQ p ν (j - 1) ∣ polyFromCoeffs Q.natDegree c' - polyFromCoeffs Q.natDegree c
  ((fibre ∩ badSet a d_arr p ν Q j).card : ℝ) / (fibre.card : ℝ)

noncomputable def probMeasure {K : Type} [Field K] [Fintype K] {n J : ℕ}
    (a d_arr : Fin n → Polynomial K) (p : Fin J → Polynomial K) (ν : Fin J → ℕ)
    (Q : Polynomial K) (δ : Fin J → ℝ) : ℕ → (Fin Q.natDegree → K) → ℝ
  | 0, _ => ((Fintype.card K : ℝ) ^ Q.natDegree)⁻¹
  | j + 1, c =>
    let prev := probMeasure a d_arr p ν Q δ j c
    let α := alphaVal a d_arr p ν Q (j + 1) c
    let δj := if h : j < J then δ ⟨j, h⟩ else 0
    let inB := c ∈ badSet a d_arr p ν Q (j + 1)
    prev *
      if α < δj then
        (if inB then (0 : ℝ) else 1) / (1 - α)
      else
        (α - (if inB then (1 : ℝ) else 0) * δj) / (α * (1 - δj))

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K]
    (n : ℕ) (a d_arr : Fin n → Polynomial K)
    (J : ℕ) (p : Fin J → Polynomial K) (ν : Fin J → ℕ) (Q : Polynomial K)
    (δ : Fin J → ℝ),
    (∀ i, (d_arr i).Monic) →
    (∀ i, 0 < (d_arr i).natDegree) →
    Monotone (fun i => (d_arr i).natDegree) →
    (∀ i, (p i).Monic) →
    (∀ i, Irreducible (p i)) →
    Function.Injective p →
    Monotone (fun i => (p i).natDegree) →
    (∀ i, 1 ≤ ν i) →
    Q = ∏ i : Fin J, p i ^ ν i →
    (∀ i, d_arr i ∣ Q) →
    (∀ M, (∀ i, d_arr i ∣ M) → Q ∣ M) →
    (∀ i, 0 ≤ δ i ∧ δ i ≤ 1 / 2) →
    ∀ (j : ℕ), j ≤ J → ∀ (f d : Polynomial K),
      d.Monic → d ∣ Q →
      (∑ c ∈ Finset.univ.filter fun c : Fin Q.natDegree → K =>
        d ∣ polyFromCoeffs Q.natDegree c - f,
        probMeasure a d_arr p ν Q δ j c) ≤
      (Fintype.card K : ℝ) ^ (-(d.natDegree : ℤ)) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin J => p i ∣ d ∧ (i : ℕ) < j),
          1 / (1 - δ i)

end Audit.A2648s5
