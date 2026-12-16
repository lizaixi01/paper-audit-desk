import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3311s3

noncomputable def stepCount (S : Finset (ℤ × ℤ)) (i j n : ℕ) : ℕ :=
  Nat.card {w : Fin n → ℤ × ℤ | (∀ k, w k ∈ S) ∧
    (∀ m : ℕ, m ≤ n → 0 ≤ ∑ k : Fin n, (if k.val < m then (w k).1 else 0) ∧
      0 ≤ ∑ k : Fin n, (if k.val < m then (w k).2 else 0)) ∧
    (∑ k : Fin n, (w k).1 = (i : ℤ)) ∧ (∑ k : Fin n, (w k).2 = (j : ℤ))}

noncomputable def excursionCount (S : Finset (ℤ × ℤ)) (n : ℕ) : ℕ := stepCount S 0 0 n

def nondegenerateWalk (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ i j : ℕ, ∃ n : ℕ, stepCount S i j n ≠ 0

noncomputable def walkGcd (S : Finset (ℤ × ℤ)) (i j : ℕ) : ℕ :=
  sSup {d : ℕ | ∀ n : ℕ, stepCount S i j n ≠ 0 → d ∣ n}

def aperiodicWalk (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ i j : ℕ, walkGcd S i j = 1

def periodicWalk (S : Finset (ℤ × ℤ)) : Prop :=
  nondegenerateWalk S ∧ ¬ aperiodicWalk S

def notInHalfPlane (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    ∃ s ∈ S, a * (s.1 : ℝ) + b * (s.2 : ℝ) < 0

noncomputable def charPoly (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, x ^ s.1 * y ^ s.2

noncomputable def charPolyDx (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, (s.1 : ℝ) * x ^ (s.1 - 1) * y ^ s.2

noncomputable def charPolyDy (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, (s.2 : ℝ) * x ^ s.1 * y ^ (s.2 - 1)

noncomputable def charPolyDxx (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, (s.1 : ℝ) * ((s.1 - 1 : ℤ) : ℝ) * x ^ (s.1 - 2) * y ^ s.2

noncomputable def charPolyDyy (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, (s.2 : ℝ) * ((s.2 - 1 : ℤ) : ℝ) * x ^ s.1 * y ^ (s.2 - 2)

noncomputable def charPolyDxy (S : Finset (ℤ × ℤ)) (x y : ℝ) : ℝ :=
  ∑ s ∈ S, (s.1 : ℝ) * (s.2 : ℝ) * x ^ (s.1 - 1) * y ^ (s.2 - 1)

def claim_1 : Prop :=
  ∀ S : Finset (ℤ × ℤ),
    S ⊆ (Finset.Icc (-1 : ℤ) 1) ×ˢ (Finset.Icc (-1 : ℤ) 1) →
    notInHalfPlane S →
    nondegenerateWalk S →
    (∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      charPolyDx S p.1 p.2 = 0 ∧ charPolyDy S p.1 p.2 = 0) ∧
    (∀ x0 y0 : ℝ, 0 < x0 → 0 < y0 →
      charPolyDx S x0 y0 = 0 → charPolyDy S x0 y0 = 0 →
      ∃ K : ℝ, 0 < K ∧
        (let rho : ℝ := charPoly S x0 y0
         let c : ℝ := charPolyDxy S x0 y0 /
           Real.sqrt (charPolyDxx S x0 y0 * charPolyDyy S x0 y0)
         let alpha : ℝ := -1 - Real.pi / Real.arccos (-c)
         (aperiodicWalk S →
           Filter.Tendsto
             (fun n : ℕ => (excursionCount S n : ℝ) / (K * rho ^ n * (n : ℝ) ^ alpha))
             Filter.atTop (nhds 1)) ∧
         (periodicWalk S →
           Filter.Tendsto
             (fun n : ℕ => (excursionCount S (2 * n) : ℝ) /
               (K * rho ^ (2 * n) * ((2 * n : ℕ) : ℝ) ^ alpha))
             Filter.atTop (nhds 1) ∧
           ∀ n : ℕ, excursionCount S (2 * n + 1) = 0)))

end Audit.A3311s3
