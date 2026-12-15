import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s18

open Finset

def supp {F : Type*} [Field F] {n : ℕ} (v : Fin n → F) : Set (Fin n) :=
  {i | v i ≠ 0}

def isKCore (F : Type*) [Field F] (n k : ℕ) (L : Submodule F (Fin n → F))
    (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ v ∈ L, ¬ (supp v ⊆ (S : Set (Fin n)))

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] (n k t r d : ℕ)
    (P : ℕ → Finset (Fin n)) (v : ℕ → (Fin n → F)),
    let L : Submodule F (Fin n → F) :=
      Submodule.span F (Set.range fun i : Fin (t + 1) => v i)
    let M : Finset (Fin n) := P 0 \ (Finset.Icc 1 t).biUnion P
    M.card = k - (t - 1) * (d - 3) + 1 - t * (r - d + 3) ∧
      M.card = d - 2 ∧
      ∀ K : Finset (Fin n), K.card = k →
        (isKCore F n k L K ↔
          ((∀ i ∈ Finset.Icc 1 t, ¬ P i ⊆ K) ∧
            (¬ M ⊆ K ∨
              (M ⊆ K ∧ ∃ i ∈ Finset.Icc 1 t,
                ((P i ∩ P 0 ∩ K).card < r - d + 2 ∨
                  ((P i ∩ P 0 ∩ K).card = r - d + 2 ∧ ¬ (P i \ P 0 ⊆ K)))))))

end Audit.A3759s18
