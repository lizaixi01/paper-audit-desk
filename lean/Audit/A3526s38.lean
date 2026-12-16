import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s38

def seg (m t : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun x => x.val < t

def precedes {m : ℕ} (A B : Finset (Fin m)) : Prop :=
  A ≠ B ∧ ∀ t : ℕ, (B ∩ seg m t).card ≤ (A ∩ seg m t).card

def isInitial (k m : ℕ) (G : Set (Finset (Fin m))) : Prop :=
  ∀ A F : Finset (Fin m), F ∈ G → A.card = k → precedes A F → A ∈ G

def shadowSet (k m : ℕ) (G : Set (Finset (Fin m))) : Set (Finset (Fin m)) :=
  {H | H.card = k - 1 ∧ ∃ F ∈ G, H ⊆ F}

def matchingLe {m : ℕ} (s : ℕ) (Fam : Set (Finset (Fin m))) : Prop :=
  ∀ M : Finset (Finset (Fin m)),
    (∀ F ∈ M, F ∈ Fam) →
    (∀ F ∈ M, ∀ H ∈ M, F ≠ H → Disjoint F H) →
    M.card ≤ s

def idx (k s m : ℕ) (F : Finset (Fin m)) : ℕ :=
  Nat.findGreatest
    (fun i => 1 ≤ i ∧ i < k ∧ i + 1 ≤ (F ∩ seg m (i * (s + 1) - 1)).card)
    (k - 1)

def tailSet (k s m : ℕ) (F : Finset (Fin m)) : Finset (Fin m) :=
  F \ seg m (idx k s m F * (s + 1) - 1)

def resShadow (k s m : ℕ) (G : Set (Finset (Fin m))) : Set (Finset (Fin m)) :=
  {H ∈ shadowSet k m G | ∃ F ∈ G, tailSet k s m F ⊆ H ∧ H ⊆ F}

def subfam (k s m : ℕ) (G : Set (Finset (Fin m))) (i : ℕ) : Set (Finset (Fin m)) :=
  {F ∈ G | idx k s m F = i}

def claim_1 : Prop :=
  ∀ m k s : ℕ, ∀ G : Set (Finset (Fin m)),
    0 < s →
    1 < k →
    (∀ F ∈ G, F.card = k) →
    isInitial k m G →
    matchingLe s (shadowSet k m G) →
    (∀ i : ℕ, 1 ≤ i → i < k →
      (k : ℚ) / (((k : ℚ) - 1) * (s : ℚ)) ≤ ((i : ℚ) + 1) / ((i : ℚ) * (s : ℚ)) ∧
      (1 : ℚ) / (s : ℚ) < (k : ℚ) / (((k : ℚ) - 1) * (s : ℚ))) ∧
    G = ⋃ i ∈ Set.Icc 1 (k - 1), subfam k s m G i ∧
    (∀ i j : ℕ, 1 ≤ i → i < k → 1 ≤ j → j < k → i ≠ j →
      Disjoint (resShadow k s m (subfam k s m G i)) (resShadow k s m (subfam k s m G j))) ∧
    (k : ℚ) / (((k : ℚ) - 1) * (s : ℚ)) * (G.ncard : ℚ) ≤
      ((resShadow k s m G).ncard : ℚ)

end Audit.A3526s38
