import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2947s1

abbrev AllPerms := Sigma (fun n : ℕ => Equiv.Perm (Fin n))

def meshPlot {n : ℕ} (τ : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  Finset.univ.image (fun i : Fin n => (i.val + 1, (τ i).val + 1))

def meshEmbeddingCond (k n : ℕ) (α β : ℕ → ℕ) : Prop :=
  α 0 = 0 ∧ β 0 = 0 ∧ α (k + 1) = n + 1 ∧ β (k + 1) = n + 1 ∧
  (∀ i, 1 ≤ i → i ≤ k → 1 ≤ α i ∧ α i ≤ n) ∧
  (∀ j, 1 ≤ j → j ≤ k → 1 ≤ β j ∧ β j ≤ n) ∧
  (∀ i j, 1 ≤ i → i < j → j ≤ k → α i < α j) ∧
  (∀ i j, 1 ≤ i → i < j → j ≤ k → β i < β j)

def meshOccurrence {k n : ℕ} (π : Equiv.Perm (Fin k))
    (R : Set (Fin (k + 1) × Fin (k + 1)))
    (τ : Equiv.Perm (Fin n)) (ω : Finset (ℕ × ℕ)) : Prop :=
  ω ⊆ meshPlot τ ∧
  ∃ α β : ℕ → ℕ,
    meshEmbeddingCond k n α β ∧
    ω = Finset.univ.image (fun i : Fin k =>
      (α (i.val + 1), β ((π i).val + 1))) ∧
    (∀ r : Fin (k + 1) × Fin (k + 1), r ∈ R →
      ∀ q : ℕ × ℕ, q ∈ meshPlot τ →
        ¬ (α r.1.val + 1 ≤ q.1 ∧ q.1 ≤ α (r.1.val + 1) - 1 ∧
           β r.2.val + 1 ≤ q.2 ∧ q.2 ≤ β (r.2.val + 1) - 1))

noncomputable def meshPatternCount {k n : ℕ} (π : Equiv.Perm (Fin k))
    (R : Set (Fin (k + 1) × Fin (k + 1)))
    (τ : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card {ω : Finset (ℕ × ℕ) // meshOccurrence π R τ ω}

noncomputable def reciprocityCoeff {k : ℕ} (π : Equiv.Perm (Fin k))
    (R : Set (Fin (k + 1) × Fin (k + 1)))
    (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  (-1 : ℂ) ^ ((n : ℤ) - (k : ℤ)) *
    (meshPatternCount π
      {r : Fin (k + 1) × Fin (k + 1) | r ∉ R} σ : ℂ)

noncomputable def claim_1 : Prop :=
  ∀ (k : ℕ) (π : Equiv.Perm (Fin k))
    (R : Set (Fin (k + 1) × Fin (k + 1)))
    (τ : AllPerms),
    (meshPatternCount π R τ.2 : ℂ) =
      Finset.sum (Finset.range (τ.1 + 1)) (fun n =>
        Finset.sum
          (Finset.univ : Finset (Equiv.Perm (Fin n)))
          (fun σ : Equiv.Perm (Fin n) =>
            reciprocityCoeff π R n σ *
              (meshPatternCount σ
                (∅ : Set (Fin (n + 1) × Fin (n + 1))) τ.2 : ℂ)))

end Audit.A2947s1
