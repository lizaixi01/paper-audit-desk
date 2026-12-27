import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s8

noncomputable def xVal (n t : ℕ) : ℕ :=
  Nat.floor (((1 : ℝ) / 3) * Real.sqrt ((n : ℝ) / (t : ℝ)))

def nZero (n : ℕ) : ℕ := n / 9

def IsFamilyPartition (n m : ℕ) (A : ℕ → Finset (Fin n)) (Astar : Finset (Fin n)) : Prop :=
  (∀ i ∈ Finset.Icc 1 m, ((A i) ∩ Astar) = ∅) ∧
  (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, i ≠ j → ((A i) ∩ (A j)) = ∅) ∧
  (Finset.univ : Finset (Fin n)) = Astar ∪ (Finset.Icc 1 m).biUnion A

noncomputable def IsPartitionWithSizes (n : ℕ) (A : ℕ → Finset (Fin n)) (Astar : Finset (Fin n)) : Prop :=
  IsFamilyPartition n (nZero n) A Astar ∧
  (∀ i ∈ Finset.Icc 1 (nZero n), (A i).card = xVal n i) ∧
  Astar.card = n - ∑ i ∈ Finset.Icc 1 (nZero n), xVal n i

def Fset (n i : ℕ) (R C : ℕ → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (R i).product (C i)

def Hset (n i : ℕ) (R C : ℕ → Finset (Fin n)) (Cstar : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (R i).product (Cstar ∪ (Finset.Icc (i + 1) (nZero n)).biUnion C)

def Jset (n i : ℕ) (R C : ℕ → Finset (Fin n)) (Rstar : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (Rstar ∪ (Finset.Icc (i + 1) (nZero n)).biUnion R).product (C i)

def IsFilledArray (n : ℕ) (S : Fin n × Fin n → ℕ) : Prop :=
  (∀ p : Fin n × Fin n, 1 ≤ S p ∧ S p ≤ n) ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ n →
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => S p = k)).card = n)

def IsTransversal (n : ℕ) (S : Fin n × Fin n → ℕ) (T : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p = q) ∧
  (∀ p ∈ T, ∀ q ∈ T, p.2 = q.2 → p = q) ∧
  (∀ p ∈ T, ∀ q ∈ T, S p = S q → p = q)

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ), (10 : ℕ) ^ 60 ≤ n →
  ∀ (R C : ℕ → Finset (Fin n)) (Rstar Cstar : Finset (Fin n)),
    IsPartitionWithSizes n R Rstar →
    IsPartitionWithSizes n C Cstar →
    ∀ (S : Fin n × Fin n → ℕ), IsFilledArray n S →
    ∀ (T : Finset (Fin n × Fin n)),
      IsTransversal n S T →
      (T.card : ℝ) > (n : ℝ) - ((1 : ℝ) / 42) * Real.log (n : ℝ) →
      ∀ (i : ℕ), i ∈ Finset.Icc 1 (nZero n) →
      ∀ (s : ℕ), (T ∩ Fset n i R C).card = s →
        (T ∩ (Hset n i R C Cstar ∪ Jset n i R C Rstar)).card ≤
          2 * xVal n i - 2 * s

end Audit.A2924s8
