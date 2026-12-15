import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s24

def adjMat {n : ℕ} (f : {p : Fin n × Fin n // p.1 < p.2} → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if h : i < j then (if f ⟨(i, j), h⟩ then 1 else 0)
    else if h' : j < i then (if f ⟨(j, i), h'⟩ then 1 else 0)
    else 0

def adjHerm {n : ℕ} (f : {p : Fin n × Fin n // p.1 < p.2} → Bool) : (adjMat f).IsHermitian := by
  unfold Matrix.IsHermitian Matrix.conjTranspose
  ext i j
  simp only [Matrix.map_apply, Matrix.transpose_apply, star_trivial]
  rcases lt_trichotomy i j with h | h | h
  · have hji : ¬ j < i := not_lt_of_gt h
    have hne : ¬ j = i := fun hh => (lt_irrefl i) (hh ▸ h)
    simp [adjMat, h, hji]
  · subst h
    simp [adjMat]
  · have hij : ¬ i < j := not_lt_of_gt h
    simp [adjMat, h, hij]

noncomputable def energyAdj {n : ℕ} (f : {p : Fin n × Fin n // p.1 < p.2} → Bool) : ℝ :=
  ∑ i, |(adjHerm f).eigenvalues i|

noncomputable def wignerIntegral : ℝ :=
  ∫ x in (-1 : ℝ)..(1 : ℝ), |x| * Real.sqrt (1 - x ^ 2)

noncomputable def goodProb (n : ℕ) (ε : ℝ) : ℝ :=
  ((Finset.univ.filter (fun f : {p : Fin n × Fin n // p.1 < p.2} → Bool =>
    |energyAdj f * (n : ℝ) ^ (-(1 / 2) : ℝ) - (n : ℝ) * ((2 / Real.pi) * wignerIntegral)| < ε * (n : ℝ) ∧
    |energyAdj f * (n : ℝ) ^ (-(1 / 2) : ℝ) - (n : ℝ) * (4 / (3 * Real.pi))| < ε * (n : ℝ))).card : ℝ) /
    (Fintype.card ({p : Fin n × Fin n // p.1 < p.2} → Bool) : ℝ)

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto (fun n : ℕ => goodProb n ε) Filter.atTop (nhds 1)

end Audit.A3672s24
