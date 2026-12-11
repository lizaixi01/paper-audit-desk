import Mathlib

set_option autoImplicit false

namespace Audit.A1735s1

def IsPartition {V : Type} [DecidableEq V] (VG : Finset V) (Part : Finset (Finset V)) : Prop :=
  (∀ H ∈ Part, H ⊆ VG) ∧
  (∀ H ∈ Part, ∀ K ∈ Part, H ≠ K → Disjoint H K) ∧
  (Part.biUnion (fun H => H) = VG)

def IsVoronoiPartition {V : Type} [DecidableEq V] (A VG : Finset V) (distG : V → V → ℝ) (Part : Finset (Finset V)) : Prop :=
  IsPartition VG Part ∧
  (∀ H ∈ Part, (H ∩ A).card = 1) ∧
  (∀ H ∈ Part, ∀ a ∈ H ∩ A, ∀ u ∈ H, ∀ b ∈ A, distG u a ≤ distG u b) ∧
  (Part.card = A.card)

def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (cG : Sym2 V → ℝ) (A : Finset V) (distG : V → V → ℝ)
    (ρ γ : ℝ) (Ishort Ilong n t k : ℕ)
    (merge : SimpleGraph V → Finset (Finset V) → ℕ → Finset (Finset V))
    (seqP : ℕ → Finset (Finset V)) (seqLevel : ℕ → ℕ),
    A ⊆ Finset.univ →
    (∀ e ∈ G.edgeSet, 0 ≤ cG e) →
    n = Fintype.card V →
    t = A.card →
    0 ≤ ρ →
    ρ ≤ (A.card : ℝ) →
    1 ≤ γ →
    IsVoronoiPartition A Finset.univ distG (seqP 0) →
    seqLevel 0 = 1 →
    (∀ i : ℕ, i ≤ k → IsPartition Finset.univ (seqP i)) →
    (∀ i : ℕ, ρ < ((seqP i).card : ℝ) →
      seqP (i + 1) = merge G (seqP i) ⌈(n : ℝ) * γ ^ (seqLevel i) / (t : ℝ)⌉₊ ∧
      seqLevel (i + 1) = seqLevel i + 1) →
    (∀ i : ℕ, i < k → ρ < ((seqP i).card : ℝ)) →
    ¬ (ρ < ((seqP k).card : ℝ)) →
    ((seqP k).card : ℝ) ≤ ρ

end Audit.A1735s1
