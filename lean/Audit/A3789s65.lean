import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s65

noncomputable def bipartitePolynomial (a b : ℕ) (w : ℝ) : ℝ :=
  (1 + w) ^ a + (1 + w) ^ b - 1

noncomputable def maximumRecursion : ℕ → (ℕ → ℚ) → ℝ → ℝ
  | 0, ρ, _ => (2 : ℝ) ^ (ρ 0 : ℝ)
  | n + 1, ρ, w =>
      let s := (Finset.range (n + 2)).filter (fun i => ρ i ≠ 0)
      if h : s.Nonempty then
        let d := s.min' h
        let D := s.max' h
        if d * ρ d ≤ D * ρ D then
          bipartitePolynomial d D w ^ ((ρ d / (D : ℚ) : ℚ) : ℝ) *
            maximumRecursion n
              (fun i => ρ i - (if i = d then ρ d else 0) -
                (if i = D then (d : ℚ) / (D : ℚ) * ρ d else 0)) w
        else
          bipartitePolynomial d D w ^ ((ρ D / (d : ℚ) : ℚ) : ℝ) *
            maximumRecursion n
              (fun i => ρ i - (if i = d then (D : ℚ) / (d : ℚ) * ρ D else 0) -
                (if i = D then ρ D else 0)) w
      else
        (2 : ℝ) ^ (ρ 0 : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (w : ℝ), 0 < w →
    ∀ (n : ℕ) (ρ : ℕ → ℚ),
      (∀ i > n + 1, ρ i = 0) →
      (∀ i, 0 ≤ ρ i) →
      maximumRecursion (n + 1) ρ w =
        let s := (Finset.range (n + 2)).filter (fun i => ρ i ≠ 0)
        if h : s.Nonempty then
          let d := s.min' h
          let D := s.max' h
          if d * ρ d ≤ D * ρ D then
            bipartitePolynomial d D w ^ ((ρ d / (D : ℚ) : ℚ) : ℝ) *
              maximumRecursion n
                (fun i => ρ i - (if i = d then ρ d else 0) -
                  (if i = D then (d : ℚ) / (D : ℚ) * ρ d else 0)) w
          else
            bipartitePolynomial d D w ^ ((ρ D / (d : ℚ) : ℚ) : ℝ) *
              maximumRecursion n
                (fun i => ρ i - (if i = d then (D : ℚ) / (d : ℚ) * ρ D else 0) -
                  (if i = D then ρ D else 0)) w
        else
          (2 : ℝ) ^ (ρ 0 : ℝ)

end Audit.A3789s65
