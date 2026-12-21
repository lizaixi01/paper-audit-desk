import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s38

open scoped Classical

def shiftsLe {m : ℕ} (A B : Finset (Fin m)) : Prop :=
  A.card = B.card ∧
  ∀ x : Fin m, (B.filter fun y => y ≤ x).card ≤ (A.filter fun y => y ≤ x).card

def isInitial {m : ℕ} (k : ℕ) (G : Finset (Finset (Fin m))) : Prop :=
  ∀ A B : Finset (Fin m), A.card = k → B ∈ G → shiftsLe A B → A ∈ G

noncomputable def shadow {m : ℕ} (k : ℕ) (G : Finset (Finset (Fin m))) :
    Finset (Finset (Fin m)) :=
  Finset.univ.filter fun H => H.card = k - 1 ∧ ∃ F ∈ G, H ⊆ F

def noMatchingOfSize {m : ℕ} (H : Finset (Finset (Fin m))) (s : ℕ) : Prop :=
  ∀ M : Finset (Finset (Fin m)),
    M ⊆ H → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → M.card ≤ s

def isMaxIdx {m : ℕ} (s : ℕ) (F : Finset (Fin m)) (i : ℕ) : Prop :=
  1 ≤ i ∧
  i + 1 ≤ (F.filter fun x => x.val + 1 < i * (s + 1)).card ∧
  ∀ j : ℕ, i < j → (F.filter fun x => x.val + 1 < j * (s + 1)).card < j + 1

noncomputable def tailOf {m : ℕ} (s i : ℕ) (F : Finset (Fin m)) : Finset (Fin m) :=
  F.filter fun x => i * (s + 1) ≤ x.val + 1

noncomputable def restrictedShadow {m : ℕ} (k s : ℕ) (G : Finset (Finset (Fin m))) :
    Finset (Finset (Fin m)) :=
  (shadow k G).filter fun F' =>
    ∃ F ∈ G, ∃ i : ℕ, isMaxIdx s F i ∧ tailOf s i F ⊆ F' ∧ F' ⊆ F

def claim_1 : Prop :=
  ∀ (m k s : ℕ), 2 ≤ k → 0 < s →
    ∀ (G : Finset (Finset (Fin m))),
      (∀ F ∈ G, F.card = k) →
      isInitial k G →
      noMatchingOfSize (shadow k G) s →
      (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 →
        (k : ℝ) / (((k : ℝ) - 1) * (s : ℝ)) ≤ ((i : ℝ) + 1) / ((i : ℝ) * (s : ℝ))) ∧
      (1 : ℝ) / (s : ℝ) < (k : ℝ) / (((k : ℝ) - 1) * (s : ℝ)) ∧
      ((k : ℝ) / (((k : ℝ) - 1) * (s : ℝ))) * (G.card : ℝ) ≤
        ((restrictedShadow k s G).card : ℝ)

end Audit.A3526s38
