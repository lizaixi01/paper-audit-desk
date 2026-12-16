import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s4

noncomputable def ksets (m k : ℕ) : Set (Finset ℕ) :=
  {A | A ⊆ Finset.Icc 1 m ∧ A.card = k}

noncomputable def nthElem (A : Finset ℕ) (i : ℕ) (h : i < A.card) : ℕ :=
  (A.sort (· ≤ ·))[i]'(by rw [Finset.length_sort]; exact h)

noncomputable def prec (G F : Finset ℕ) : Prop :=
  G ≠ F ∧ G.card = F.card ∧
    ∀ i : ℕ, ∀ (hG : i < G.card) (hF : i < F.card), nthElem G i hG ≤ nthElem F i hF

noncomputable def Initial (m k : ℕ) (ff : Set (Finset ℕ)) : Prop :=
  ∀ ⦃G F : Finset ℕ⦄, G ∈ ksets m k → F ∈ ff → prec G F → G ∈ ff

noncomputable def MatchingIn (ff : Set (Finset ℕ)) (t : ℕ) : Prop :=
  ∃ M : Finset (Finset ℕ),
    M.card = t ∧ (∀ A ∈ M, A ∈ ff) ∧
      ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

noncomputable def claim_1 : Prop :=
  ∀ (m k s : ℕ), 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ m →
    ∀ ff : Set (Finset ℕ),
      ff ⊆ ksets m k →
      Initial m k ff →
      ¬ MatchingIn ff (s + 1) →
      (Finset.image (fun i : ℕ => i * (s + 1)) (Finset.Icc 1 k) ∉ ff) ∧
        ∀ A ∈ ff, ∃ i : ℕ,
          1 ≤ i ∧ i ≤ k ∧ i ≤ (A ∩ Finset.Icc 1 (i * (s + 1) - 1)).card

end Audit.A3526s4
