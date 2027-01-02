import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s43

noncomputable def nuclearNorm {n1 n2 : ℕ} (X : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  let hH : (X.transpose * X).IsHermitian := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  ∑ k : Fin n2, Real.sqrt (hH.eigenvalues k)

open Classical in
noncomputable def uniformRecoveryProb {n1 n2 : ℕ} (m : ℕ)
    (M : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  let allOm := Finset.powersetCard m (Finset.univ : Finset (Fin n1 × Fin n2))
  let good := allOm.filter (fun Om =>
    ∀ X : Matrix (Fin n1) (Fin n2) ℝ,
      (∀ p ∈ Om, X p.1 p.2 = M p.1 p.2) →
      nuclearNorm X ≤ nuclearNorm M →
      X = M)
  (good.card : ℝ) / (allOm.card : ℝ)

def claim_1 : Prop :=
  ∀ muB : ℝ, 0 < muB →
    ∃ C1 c1 C c : ℝ, 0 < C1 ∧ 0 < c1 ∧ 0 < C ∧ 0 < c ∧
      ∀ (n1 n2 r m : ℕ)
        (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) (sigma : Fin r → ℝ),
        1 ≤ n1 → 1 ≤ n2 → m ≤ n1 * n2 →
        (∀ k, 0 < sigma k) →
        (∀ k l, dotProduct (u k) (u l) = if k = l then 1 else 0) →
        (∀ k l, dotProduct (v k) (v l) = if k = l then 1 else 0) →
        let n : ℝ := max (n1 : ℝ) (n2 : ℝ)
        2 ≤ n →
        (∀ i k, (u k i) ^ 2 ≤ muB / n) →
        (∀ j k, (v k j) ^ 2 ≤ muB / n) →
        let signs : Finset (Fin r → Bool) := Finset.univ
        let sgn : (Fin r → Bool) → Fin r → ℝ := fun eps k => if eps k then 1 else -1
        let goodA1 := signs.filter (fun eps =>
          ∀ i : Fin n1, ∀ j : Fin n2,
            |∑ k : Fin r, sgn eps k * u k i * v k j| ≤
              C1 * Real.sqrt (Real.log n) * Real.sqrt ((r : ℝ) / ((n1 : ℝ) * (n2 : ℝ))))
        (goodA1.card : ℝ) / (signs.card : ℝ) ≥ 1 - c1 * n ^ (-3 : ℝ) ∧
        ((r : ℝ) ≤ muB⁻¹ * n ^ (1 / 5 : ℝ) →
         (m : ℝ) ≥ C * n ^ (6 / 5 : ℝ) * (r : ℝ) * Real.log n →
         (∑ eps ∈ signs,
           uniformRecoveryProb m
             (∑ k : Fin r, (sgn eps k * sigma k) • Matrix.of (fun i j => u k i * v k j))) /
           (signs.card : ℝ) ≥ 1 - c * n ^ (-3 : ℝ))

end Audit.A10219s43
