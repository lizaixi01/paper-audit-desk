import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s57

def IsCanonicalCode (n k d r : ℕ) (q : ℕ) : Prop :=
  ∃ (c : Fin n → (Fin k → ZMod q)),
    (∀ i : Fin k, ∃ hi : (i : ℕ) < n,
      c ⟨i, hi⟩ = fun j : Fin k => if j = i then 1 else 0) ∧
    (∃ (A B : Finset (Fin n)),
      A ∪ B = Finset.univ.filter (fun i : Fin n => k ≤ (i : ℕ)) ∧
      Disjoint A B ∧
      A.card = k / r ∧
      B.card = d - 2 ∧
      (∀ i ∈ A,
        (Finset.univ.filter (fun j : Fin k => c i j ≠ 0)).card = r) ∧
      (∀ i ∈ B,
        (Finset.univ.filter (fun j : Fin k => c i j ≠ 0)).card = k) ∧
      (∀ j : Fin k, ∃! i : Fin n, i ∈ A ∧ c i j ≠ 0))

def NotStrongStatement (n k d r : ℕ) (q : ℕ) : Prop :=
  r < k ∧ r ∣ k ∧ n = k + k / r + d - 2 ∧
  ∃ (c : Fin n → (Fin k → ZMod q)),
    (∀ i : Fin k, ∃ hi : (i : ℕ) < n,
      c ⟨i, hi⟩ = fun j : Fin k => if j = i then 1 else 0) ∧
    (∀ (x : Fin k → ZMod q), x ≠ 0 →
      d ≤ (Finset.univ.filter (fun i : Fin n =>
        (Finset.univ.sum (fun j : Fin k => c i j * x j)) ≠ 0)).card) ∧
    (∃ (I : Finset (Fin n)), I.card = k ∧
      (∀ i ∈ I, ∃ (R : Finset (Fin n)), R.card ≤ r ∧
        c i ∈ Submodule.span (ZMod q)
          (Set.range (fun j : Fin n => if j ∈ R then c j else 0)))) ∧
    ¬ IsCanonicalCode n k d r q

def claim_1 : Prop :=
  ∃ (n k d r : ℕ) (q : ℕ),
    2 ≤ d ∧ d < r + 3 ∧ ¬ (r < d + 3) ∧ Nat.Prime q ∧
    NotStrongStatement n k d r q

end Audit.A3755s57
