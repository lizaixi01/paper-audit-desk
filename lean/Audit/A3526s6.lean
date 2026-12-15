import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s6

def Prec (A B : Finset ℕ) : Prop :=
  ∃ h : A.card = B.card, A ≠ B ∧ ∀ i : Fin B.card, A.orderEmbOfFin h i ≤ B.orderEmbOfFin rfl i

def IsMatching (M : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

noncomputable def matchingNumber (ff : Finset (Finset ℕ)) : ℕ :=
  sSup {r | ∃ M : Finset (Finset ℕ), M ⊆ ff ∧ IsMatching M ∧ M.card = r}

def IsInitial (m k : ℕ) (ff : Finset (Finset ℕ)) : Prop :=
  ∀ G F : Finset ℕ, F ∈ ff → G ⊆ Finset.Icc 1 m → G.card = k → Prec G F → G ∈ ff

def famS (s : ℕ) (ff : Finset (Finset ℕ)) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (ff.filter fun F => F ∩ Finset.Icc 1 (s + 1) = S).image fun F => F \ S

def shadow (G : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  G.biUnion fun F => F.powersetCard (F.card - 1)

def claim_1 : Prop :=
  ∀ (m k s : ℕ) (ff : Finset (Finset ℕ)),
    ff ⊆ (Finset.Icc 1 m).powersetCard k →
    IsInitial m k ff →
    matchingNumber ff ≤ s →
    matchingNumber (shadow (famS s ff (∅ : Finset ℕ))) ≤ s

end Audit.A3526s6
