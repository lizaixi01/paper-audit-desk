import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s18

def suppVec {F : Type} [Field F] [DecidableEq F] {n : ℕ} (v : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def mSet {n t : ℕ} (P : Fin (t + 1) → Finset (Fin n)) : Finset (Fin n) :=
  P 0 \ Finset.biUnion Finset.univ (fun i : Fin t => P (Fin.succ i))

def isKCore {F : Type} [Field F] [DecidableEq F] {n t : ℕ}
    (v : Fin (t + 1) → (Fin n → F)) (K : Finset (Fin n)) : Prop :=
  ∀ w ∈ Submodule.span F (Set.range v), ¬ suppVec w ⊆ K

def claim_1 : Prop :=
  ∀ (F : Type) (_ : Field F) (_ : DecidableEq F) (n k d r t : ℕ)
    (P : Fin (t + 1) → Finset (Fin n)) (v : Fin (t + 1) → (Fin n → F)),
    ((mSet P).card : ℤ) = (k : ℤ) - ((t : ℤ) - 1) * ((d : ℤ) - 3) + 1 - (t : ℤ) * ((r : ℤ) - (d : ℤ) + 3) ∧
      (mSet P).card = d - 2 →
    ∀ K : Finset (Fin n), K.card = k →
      (isKCore v K ↔
        ((∀ i : Fin t, ¬ P (Fin.succ i) ⊆ K) ∧
          (¬ mSet P ⊆ K ∨
            (mSet P ⊆ K ∧
              ∃ i : Fin t,
                (((P (Fin.succ i) ∩ P 0 ∩ K).card : ℤ) < (r : ℤ) - (d : ℤ) + 2) ∨
                  (((P (Fin.succ i) ∩ P 0 ∩ K).card : ℤ) = (r : ℤ) - (d : ℤ) + 2 ∧
                    ¬ (P (Fin.succ i) \ P 0) ⊆ K)))))

end Audit.A3748s18
