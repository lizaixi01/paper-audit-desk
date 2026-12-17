import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1743s1

def partLe (a b : ℕ × Bool) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2 = true ∨ b.2 = false))

def isOverpartition (n : ℕ) (π : List (ℕ × Bool)) : Prop :=
  (∀ p ∈ π, 1 ≤ p.1) ∧
  π.Pairwise (fun a b => partLe b a) ∧
  (π.map Prod.fst).sum = n ∧
  (π.filter (fun p => p.2)).Nodup

def listMax : List (ℕ × Bool) → ℕ
  | [] => 0
  | p :: ps => max p.1 (listMax ps)

def overMex (A a : ℕ) (π : List (ℕ × Bool)) : ℕ :=
  ((List.range ((listMax π + 1) * A + a % A + 1)).find?
    (fun m => decide (1 ≤ m ∧ m % A = a % A) && !(π.any (fun p => decide (p = (m, false)))))).getD 0

noncomputable def op₂₁ (n k : ℕ) : ℕ :=
  Nat.card {π : List (ℕ × Bool) //
    isOverpartition n π ∧
    2 * k + 1 ≤ overMex 2 1 π ∧
    overMex 2 1 π % 4 = (2 * k + 1) % 4}

noncomputable def qPochhammerInf (a q : ℂ) : ℂ :=
  ∏' i : ℕ, (1 - a * q ^ i)

def claim_1 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (q : ℂ), ‖q‖ < 1 →
    (∑' n : ℕ, (op₂₁ (n + 1) (k + 1) : ℂ)) =
      qPochhammerInf (-q) q *
        ∑' j : ℕ, (q ^ (∑ i ∈ Finset.range (k + 2 * j + 1), (2 * i + 1)) *
          (1 - q ^ (2 * k + 4 * j + 3)) / qPochhammerInf q q) ∧
    qPochhammerInf (-q) q *
        ∑' j : ℕ, (q ^ (∑ i ∈ Finset.range (k + 2 * j + 1), (2 * i + 1)) *
          (1 - q ^ (2 * k + 4 * j + 3)) / qPochhammerInf q q) =
      (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' j : ℕ, (q ^ ((k + 2 * j + 1) ^ 2) * (1 - q ^ (2 * k + 4 * j + 3)))

end Audit.A1743s1
