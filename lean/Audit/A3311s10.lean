import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3311s10

def exampleSteps : Finset (ℤ × ℤ) :=
  {(1, 0), (0, 1), (-1, -1)}

def prefixSum {n : ℕ} (v : Fin n → {x : ℤ × ℤ // x ∈ exampleSteps}) (k : ℕ) : ℤ × ℤ :=
  Finset.sum (Finset.univ.filter fun j : Fin n => j.val < k) (fun j => (v j).val)

def excursionCount (S : Finset (ℤ × ℤ)) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n → {x : ℤ × ℤ // x ∈ S} =>
    (∀ k : Fin (n + 1),
      0 ≤ (Finset.sum (Finset.univ.filter fun j : Fin n => j.val < k.val) (fun j => (v j).val)).1 ∧
      0 ≤ (Finset.sum (Finset.univ.filter fun j : Fin n => j.val < k.val) (fun j => (v j).val)).2) ∧
    Finset.sum Finset.univ (fun j => (v j).val) = 0).card

def e (S : Finset (ℤ × ℤ)) (n : ℕ) : ℕ :=
  excursionCount S n

def claim_1 : Prop :=
  e exampleSteps 3 = 2

end Audit.A3311s10
