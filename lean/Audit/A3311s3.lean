import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3311s3

def walkCount (S : Finset (ℤ × ℤ)) : ℕ → ℤ × ℤ → ℕ
  | 0, p => if p = (0, 0) then 1 else 0
  | n + 1, p => if 0 ≤ p.1 ∧ 0 ≤ p.2 then ∑ s ∈ S, walkCount S n (p - s) else 0

def excursionCount (S : Finset (ℤ × ℤ)) (n : ℕ) : ℕ :=
  walkCount S n (0, 0)

def AperiodicWalk (S : Finset (ℤ × ℤ)) : Prop :=
  (∀ i j : ℕ, ∃ n : ℕ, walkCount S n ((i : ℤ), (j : ℤ)) ≠ 0) ∧
    (∀ i j d : ℕ,
      (∀ n : ℕ, walkCount S n ((i : ℤ), (j : ℤ)) ≠ 0 → d ∣ n) → d = 1)

def PeriodicWalk (S : Finset (ℤ × ℤ)) : Prop :=
  ¬ AperiodicWalk S

def NotInHalfPlane (S : Finset (ℤ × ℤ)) : Prop :=
  ¬ ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ s ∈ S, 0 ≤ a * (s.1 : ℝ) + b * (s.2 : ℝ)

noncomputable def chiVal (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, x ^ s.1 * y ^ s.2

noncomputable def dOneX (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => chiVal S t y) x

noncomputable def dOneY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => chiVal S x t) y

noncomputable def dTwoXY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => deriv (fun u : ℝ => chiVal S t u) y) x

noncomputable def dTwoXX (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => deriv (fun u : ℝ => chiVal S u y) t) x

noncomputable def dTwoYY (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => deriv (fun u : ℝ => chiVal S x u) t) y

noncomputable def rhoVal (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  chiVal S x y

noncomputable def cVal (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  dTwoXY S x y / Real.sqrt (dTwoXX S x y * dTwoYY S x y)

noncomputable def alphaVal (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  -1 - Real.pi / Real.arccos (- cVal S x y)

def claim_1 : Prop :=
  ∀ S : Finset (ℤ × ℤ),
    (∀ s ∈ S,
      (s.1 = 0 ∨ s.1 = 1 ∨ s.1 = -1) ∧
        (s.2 = 0 ∨ s.2 = 1 ∨ s.2 = -1)) →
    NotInHalfPlane S →
    ∃! p : ℝ × ℝ,
      0 < p.1 ∧ 0 < p.2 ∧
        dOneX S p.1 p.2 = 0 ∧ dOneY S p.1 p.2 = 0 ∧
        ∃ K : ℝ, 0 < K ∧
          (AperiodicWalk S →
            Asymptotics.IsEquivalent Filter.atTop
              (fun n : ℕ => (excursionCount S n : ℝ))
              (fun n : ℕ =>
                K * (rhoVal S p.1 p.2) ^ n *
                  (n : ℝ) ^ (alphaVal S p.1 p.2))) ∧
          (PeriodicWalk S →
            (∀ n : ℕ, excursionCount S (2 * n + 1) = 0) ∧
            Asymptotics.IsEquivalent Filter.atTop
              (fun n : ℕ => (excursionCount S (2 * n) : ℝ))
              (fun n : ℕ =>
                K * (rhoVal S p.1 p.2) ^ (2 * n) *
                  ((2 * n : ℕ) : ℝ) ^ (alphaVal S p.1 p.2)))

end Audit.A3311s3
