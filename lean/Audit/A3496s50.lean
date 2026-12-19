import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3496s50

open Finset

def vertexDegree (H : Multiset (Finset ℕ)) (v : ℕ) : ℕ :=
  (H.filter fun A => v ∈ A).card

def maximum (H : Multiset (Finset ℕ)) (n : ℕ) : ℕ :=
  (Icc 1 n).sup fun v => vertexDegree H v

noncomputable def minimum (H : Multiset (Finset ℕ)) (n : ℕ) : ℕ :=
  if h : (Icc 1 n).Nonempty then (Icc 1 n).inf' h (vertexDegree H) else 0

def pairDegree (H : Multiset (Finset ℕ)) (v w : ℕ) : ℕ :=
  (H.filter fun A => v ∈ A ∧ w ∈ A).card

def admissible (n r : ℕ) (H : Multiset (Finset ℕ)) : Prop :=
  ∀ A ∈ H, A ⊆ Icc 1 n ∧ A.card = r

def matching (M : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ k : ℕ, ∀ δ : ℝ, 1 ≤ k → 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ (n r : ℕ) (H : Multiset (Finset ℕ)),
        N ≤ n ∧ 1 ≤ n ∧ 1 ≤ r → admissible n r H →
        (1-ε) * (maximum H n : ℝ) ≤ (minimum H n : ℝ) →
        (∀ v ∈ Icc 1 n, ∀ w ∈ Icc 1 n, v ≠ w → (pairDegree H v w : ℝ) ≤ ε * maximum H n) →
        ∃ t : ℕ, ∃ P : Fin t → Finset (Finset ℕ),
          (∀ i, matching (P i)) ∧
          (∑ i : Fin t, (P i).val) = H ∧ (t : ℝ) ≤ (1+δ) * maximum H n

end Audit.A3496s50
