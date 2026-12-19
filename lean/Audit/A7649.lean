import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7649

/-- Number of walks of length n from a to b staying in the quarter plane, by recursion on n. -/
def walkCountB (S : Finset (ℤ × ℤ)) : ℕ → ℤ × ℤ → ℤ × ℤ → ℕ
  | 0, a, b => if a = b then 1 else 0
  | n + 1, a, b =>
      ∑ s ∈ S, if 0 ≤ (a.1 + s.1) ∧ 0 ≤ (a.2 + s.2) then
        walkCountB S n (a.1 + s.1, a.2 + s.2) b else 0

/-- Number of excursions of length n, starting and ending at the origin. -/
def excursionCountB (S : Finset (ℤ × ℤ)) (n : ℕ) : ℕ :=
  walkCountB S n (0, 0) (0, 0)

/-- Characteristic polynomial of a step set, as a sum of monomials over the reals. -/
noncomputable def chiB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, x ^ s.1 * y ^ s.2

/-- Derivative of the characteristic polynomial with respect to x, written monomial by monomial. -/
noncomputable def chiXB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, (s.1 : ℝ) * x ^ (s.1 - 1) * y ^ s.2

/-- Derivative of the characteristic polynomial with respect to y, written monomial by monomial. -/
noncomputable def chiYB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, (s.2 : ℝ) * x ^ s.1 * y ^ (s.2 - 1)

/-- Second derivative with respect to x twice, written monomial by monomial. -/
noncomputable def chiXXB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, ((s.1 : ℝ) * ((s.1 : ℝ) - 1)) * x ^ (s.1 - 2) * y ^ s.2

/-- Mixed second derivative, written monomial by monomial. -/
noncomputable def chiXYB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, ((s.1 : ℝ) * (s.2 : ℝ)) * x ^ (s.1 - 1) * y ^ (s.2 - 1)

/-- Second derivative with respect to y twice, written monomial by monomial. -/
noncomputable def chiYYB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, ((s.2 : ℝ) * ((s.2 : ℝ) - 1)) * x ^ s.1 * y ^ (s.2 - 2)

/-- Small step sets: both coordinates of every step lie in {-1, 0, 1}. -/
def smallStepSetB (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ s ∈ S, (s.1 = -1 ∨ s.1 = 0 ∨ s.1 = 1) ∧ (s.2 = -1 ∨ s.2 = 0 ∨ s.2 = 1)

/-- The step set is contained in a closed half plane through the origin. -/
def inHalfPlaneB (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ u : ℝ × ℝ, u ≠ (0, 0) ∧
    ∀ s ∈ S, 0 ≤ u.1 * (s.1 : ℝ) + u.2 * (s.2 : ℝ)

/-- Aperiodic in the paper sense: no integer d greater than 1 divides every length of a walk to a given endpoint. -/
def aperiodicB (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ (i j d : ℕ), 1 < d →
    (∀ n : ℕ, walkCountB S n (0, 0) ((i : ℤ), (j : ℤ)) ≠ 0 → d ∣ n) → False

/-- Nondegenerate in the paper sense: every point of the quarter plane is the endpoint of some walk. This is the notion discussed before the theorem, but the printed theorem does not list it as a hypothesis. -/
def nondegenerateB (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ i j : ℕ, ∃ n : ℕ, walkCountB S n (0, 0) ((i : ℤ), (j : ℤ)) ≠ 0

/-- Periodic in the paper sense: not aperiodic. -/
def periodicB (S : Finset (ℤ × ℤ)) : Prop :=
  ¬ aperiodicB S

/-- Asymptotic equivalence of two real sequences, ratio tending to 1. -/
def asympEquivB (a b : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun n => a n / b n) Filter.atTop (nhds 1)

/-- Correlation coefficient c from Theorem 4, at a point x y. -/
noncomputable def cOfB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  chiXYB S x y / Real.sqrt (chiXXB S x y * chiYYB S x y)

/-- Singular exponent alpha from Theorem 4, at a point x y. -/
noncomputable def alphaOfB (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  -1 - Real.pi / Real.arccos (-cOfB S x y)

/-- Theorem 4 as printed: unique positive critical point and the two asymptotic branches. -/
def claim_3 : Prop :=
  ∀ S : Finset (ℤ × ℤ), smallStepSetB S → ¬ inHalfPlaneB S →
    (∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ chiXB S p.1 p.2 = 0 ∧ chiYB S p.1 p.2 = 0) ∧
    ∀ x0 y0 : ℝ, 0 < x0 → 0 < y0 → chiXB S x0 y0 = 0 → chiYB S x0 y0 = 0 →
      ∃ K : ℝ, 0 < K ∧
        (aperiodicB S →
          asympEquivB (fun n => (excursionCountB S n : ℝ))
            (fun n => K * (chiB S x0 y0) ^ n * (n : ℝ) ^ (alphaOfB S x0 y0))) ∧
        (periodicB S →
          (∀ n : ℕ, excursionCountB S (2 * n + 1) = 0) ∧
          asympEquivB (fun n => (excursionCountB S (2 * n) : ℝ))
            (fun n => K * (chiB S x0 y0) ^ (2 * n) * (2 * (n : ℝ)) ^ (alphaOfB S x0 y0)))

end Audit.A7649
