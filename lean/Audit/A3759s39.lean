import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s39

def wtVal {F : Type} [Field F] [DecidableEq F] {k : ℕ} (x : Fin k → F) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

noncomputable def locVal {F : Type} [Field F] {k n : ℕ} (C : Fin n → Fin k → F) (i : Fin n) : ℕ :=
  sInf {r : ℕ | ∃ R : Finset (Fin n), ∃ lam : Fin n → F, R.card = r ∧ C i = ∑ j ∈ R, lam j • C j}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (k r d n : ℕ),
    0 < k → 0 < r → r < k → r ∣ k → d < r + 3 →
    n = k + k / r + d - 2 →
    ∀ (C : Fin n → Fin k → F) (I Cp Cpp : Finset (Fin n)),
      I.card = k → Cp.card = k / r → Cpp.card = d - 2 →
      Disjoint I Cp → Disjoint I Cpp → Disjoint Cp Cpp →
      I ∪ Cp ∪ Cpp = Finset.univ →
      (∀ j ∈ Cp, wtVal (C j) = r) →
      (∀ j ∈ Cpp, wtVal (C j) = k) →
      ∀ (Rr : Fin (k / r) → Finset (Fin n)),
        (∀ j, Rr j ⊆ I ∪ Cp) →
        (∀ j₁ j₂ : Fin (k / r), j₁ ≠ j₂ → Disjoint (Rr j₁) (Rr j₂)) →
        (Finset.univ.biUnion Rr) = I ∪ Cp →
        ∀ t ∈ Cpp, ∃ L : Finset (Fin n),
          L.card = locVal C t ∧ C t = ∑ i ∈ L, C i

end Audit.A3759s39
