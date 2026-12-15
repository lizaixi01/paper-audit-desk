import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3680s39

def HasLocRep {𝔽 : Type} [Field 𝔽] {n k : ℕ} (C : Fin n → (Fin k → 𝔽)) (i : Fin n) (ℓ : ℕ) : Prop :=
  ∃ R : Finset (Fin n), ∃ a : Fin n → 𝔽, R.card = ℓ ∧ C i = ∑ j ∈ R, a j • C j

def IsLoc {𝔽 : Type} [Field 𝔽] {n k : ℕ} (C : Fin n → (Fin k → 𝔽)) (i : Fin n) (ℓ : ℕ) : Prop :=
  HasLocRep C i ℓ ∧ ∀ m : ℕ, HasLocRep C i m → ℓ ≤ m

def claim_1 : Prop :=
  ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] (q n k d r : ℕ)
    (C : Fin n → (Fin k → 𝔽)) (I Cp Cpp : Finset (Fin n)),
    IsPrimePow q →
    Fintype.card 𝔽 = q →
    d < r + 3 →
    r < k →
    r ∣ k →
    (n : ℤ) = (k : ℤ) + ((k / r : ℕ) : ℤ) + (d : ℤ) - 2 →
    Disjoint I Cp →
    Disjoint I Cpp →
    Disjoint Cp Cpp →
    I ∪ Cp ∪ Cpp = Finset.univ →
    Submodule.span 𝔽 (Set.range C) = ⊤ →
    ∀ i : Fin n, i ∈ Cpp → ∀ ℓ : ℕ, IsLoc C i ℓ →
      (∃ Rfam : Fin (k / r) → Finset (Fin n),
        (∀ a b : Fin (k / r), a ≠ b → Disjoint (Rfam a) (Rfam b)) ∧
        (∀ j : Fin (k / r), Rfam j ⊆ I ∪ Cp) ∧
        (∀ j : Fin (k / r), (Rfam j).card = r + 1) ∧
        (Finset.univ.biUnion Rfam) = I ∪ Cp) ∧
      ∃ L : Finset (Fin n), L.card = ℓ ∧ C i = ∑ j ∈ L, C j

end Audit.A3680s39
