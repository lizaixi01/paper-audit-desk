import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s48

noncomputable def μ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ A.mulVec v = r • v}

noncomputable def Δ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  Finset.sup Finset.univ (fun i => (Finset.univ.filter (fun j => A i j = 1)).card)

def hasB (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Prop :=
  ∃ (u v : Fin n), u ≠ v ∧ A u v = 1 ∧
    ∃ (S : Finset (Fin n)), S.card = k ∧
      (∀ w ∈ S, w ≠ u ∧ w ≠ v ∧ A u w = 1 ∧ A v w = 1)

def hasK2l (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (l : ℕ) : Prop :=
  ∃ (u v : Fin n), u ≠ v ∧
    ∃ (S : Finset (Fin n)), S.card = l ∧
      (∀ w ∈ S, w ≠ u ∧ w ≠ v ∧ A u w = 1 ∧ A v w = 1)

def claim_1 : Prop :=
  ∀ (n : ℕ) (k l : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    n ≥ 1 →
    k ≤ l →
    (∀ i j, A i j = A j i) →
    (∀ i j, A i j = 0 ∨ A i j = 1) →
    (∀ i, A i i = 0) →
    ¬ hasB n A (k + 1) →
    ¬ hasK2l n A (l + 1) →
    (∀ i j : Fin n, ∃ p : List (Fin n), p.head? = some i ∧ p.getLast? = some j ∧
      ∀ m : ℕ, ∀ hm : m + 1 < p.length, A (p.get ⟨m, by omega⟩) (p.get ⟨m + 1, hm⟩) = 1) →
    (∀ i, 0 < x i) →
    A.mulVec x = (μ n A) • x →
    (∑ i, x i) = 1 →
    (μ n A) = ((k : ℝ) - l + 1 + Real.sqrt (((k : ℝ) - l + 1) ^ 2 + 4 * l * ((n : ℝ) - 1))) / 2 →
    (μ n A) < (Δ n A : ℝ) →
    let C := A ^ 2 - ((k : ℝ) + 1 - l) • A - (((n : ℝ) - 1) * (l : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)
    (∀ u : Fin n, (∑ v, C u v) = 0) ∧
    (∀ u v : Fin n, u ≠ v →
      (A u v = 1 → ((Finset.univ.filter (fun w => A u w = 1 ∧ A v w = 1)).card = k)) ∧
      (A u v = 0 → ((Finset.univ.filter (fun w => A u w = 1 ∧ A v w = 1)).card = l)))

end Audit.A3835s48
