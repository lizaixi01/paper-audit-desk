import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s18

universe u

def printedSupp {n : ℕ} {q : Type u} [Zero q] (v : Fin n → q) : Set (Fin n) :=
  {i | v i ≠ 0}

def printedKCore {n : ℕ} {q : Type u} [Field q]
    (L : Submodule q (Fin n → q)) (S : Set (Fin n)) (k : ℕ) : Prop :=
  S.ncard = k ∧ ∀ v ∈ L, ¬ printedSupp v ⊆ S

def printedEliminatedCondition
    {n : ℕ} (P : ℕ → Set (Fin n)) (t : ℕ) (K : Set (Fin n))
    (r d : ℕ) : Prop :=
  (∀ i : Fin t, ¬ P (i.val + 1) ⊆ K) ∧
    (¬ P 0 ⊆ K ∨
      ∃ i : Fin t,
        (P (i.val + 1) ∩ P 0 ∩ K).ncard < r - d + 2 ∨
        ((P (i.val + 1) ∩ P 0 ∩ K).ncard = r - d + 2 ∧
          ¬ P (i.val + 1) \ P 0 ⊆ K))

def claim_1 : Prop :=
  ∀ {n k r d t : ℕ} {q : Type u} [Field q],
    ∀ (P : ℕ → Set (Fin n)) (v : Fin (t + 1) → (Fin n → q)) (M : Set (Fin n)),
    M = P 0 \ ⋃ i : Fin t, P (i.val + 1) →
    (M.ncard : ℤ) =
      (k : ℤ) - ((t : ℤ) - 1) * ((d : ℤ) - 3) + 1 -
        (t : ℤ) * ((r : ℤ) - (d : ℤ) + 3) →
    (M.ncard : ℤ) = (d : ℤ) - 2 →
    ∀ K : Set (Fin n),
      printedKCore (Submodule.span q (Set.range v)) K k ↔
        printedEliminatedCondition P t K r d

end Audit.A3759s18
