import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7504

open scoped BigOperators

def pat132 : Fin 3 → ℕ := ![1, 3, 2]

def pat1234 : Fin 4 → ℕ := ![1, 2, 3, 4]

def pat1342 : Fin 4 → ℕ := ![1, 3, 4, 2]

def ContainsPattern {n k : ℕ} (p : Equiv.Perm (Fin n)) (q : Fin k → ℕ) : Prop :=
  ∃ e : Fin k → Fin n, StrictMono e ∧
    ∀ i j : Fin k, (p (e i) : ℕ) < (p (e j) : ℕ) ↔ q i < q j

def Avoids {n k : ℕ} (p : Equiv.Perm (Fin n)) (q : Fin k → ℕ) : Prop :=
  ¬ ContainsPattern p q

noncomputable def Sn {k : ℕ} (n : ℕ) (q : Fin k → ℕ) : ℕ := by
  classical
  exact Fintype.card {p : Equiv.Perm (Fin n) // Avoids p q}

def Indecomposable {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ k : ℕ, 0 < k ∧ k < n ∧ ∀ i j : Fin n, i.val < k → k ≤ j.val → p i > p j

noncomputable def I (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {p : Equiv.Perm (Fin n) // Indecomposable p ∧ Avoids p pat1342}

noncomputable def tn (n : ℕ) : ℚ :=
  (3 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1) * (Nat.factorial (2 * n) : ℚ) /
    ((Nat.factorial (n + 2) : ℚ) * (Nat.factorial n : ℚ))

def IsLRMin {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j : Fin n, j < i → p i < p j

def SameClass {n : ℕ} (x y : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (IsLRMin x i ↔ IsLRMin y i) ∧ (IsLRMin x i → x i = y i)

def Normalization {n : ℕ} (p q : Equiv.Perm (Fin n)) : Prop :=
  Avoids q pat132 ∧ SameClass p q

noncomputable def N {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := by
  classical
  exact if h : ∃ q, Normalization p q then Classical.choose h else p

def claim_1 : Prop :=
  ∀ n (p : Equiv.Perm (Fin n)), ∃! q : Equiv.Perm (Fin n), Avoids q pat132 ∧ SameClass p q

def claim_2 : Prop :=
  ∀ n (p : Equiv.Perm (Fin n)), Indecomposable p ↔ Indecomposable (N p)

def claim_3 : Prop :=
  ∀ n (hn : 0 < n) (p : Equiv.Perm (Fin n)),
    Indecomposable p → (N p) ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩

def claim_4 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (I n : ℚ) = tn n

noncomputable def Fser : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else tn n

noncomputable def Hser : PowerSeries ℚ :=
  PowerSeries.mk fun n => (Sn n pat1342 : ℚ)

noncomputable def binom32 : PowerSeries ℚ :=
  PowerSeries.rescale (-8 : ℚ) (PowerSeries.binomialSeries ℚ ((3 : ℚ) / 2))

def claim_5 : Prop :=
  Hser = (1 - Fser)⁻¹ ∧
    Hser * (-8 * PowerSeries.X ^ 2 + 12 * PowerSeries.X + 1 - binom32) =
      32 * PowerSeries.X

def claim_6 : Prop :=
  ∀ n : ℕ, (Sn n pat1342 : ℚ) =
    ((7 * (n : ℚ) ^ 2 - 3 * (n : ℚ) - 2) / 2) * (-1 : ℚ) ^ ((n : ℤ) - 1) +
    3 * Finset.sum (Finset.Icc 2 n) (fun i : ℕ =>
      (2 : ℚ) ^ (i + 1) *
        ((Nat.factorial (2 * i - 4) : ℚ) /
          ((Nat.factorial i : ℚ) * (Nat.factorial (i - 2) : ℚ))) *
        (Nat.choose (n - i + 2) 2 : ℚ) *
        (-1 : ℚ) ^ ((n : ℤ) - i))

def claim_7 : Prop :=
  ∀ n : ℕ, Sn n pat1342 < 8 ^ n

def claim_8 : Prop :=
  Filter.Tendsto (fun n : ℕ => Real.rpow (Sn n pat1342 : ℝ) ((n : ℝ)⁻¹))
    Filter.atTop (nhds 8)

def claim_9 : Prop :=
  Filter.Tendsto (fun n : ℕ => (Sn n pat1342 : ℝ) / (Sn n pat1234 : ℝ))
    Filter.atTop (nhds 0)

def claim_10 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Sn n pat1342 < Sn n pat1234

end Audit.A7504
