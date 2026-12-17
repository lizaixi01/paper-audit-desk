import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s15

open Finset

/-- Finite set partitions into exactly p nonempty blocks. -/
noncomputable def partitionsOf {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (p : ℕ) : Finset (Finset (Finset α)) := by
  classical
  exact Finset.univ.filter (fun P =>
    P.card = p ∧ (∀ B ∈ P, B.Nonempty ∧ B ⊆ s) ∧
      ∀ x ∈ s, ∃! B, B ∈ P ∧ x ∈ B)

/-- The partition expansion for adjoining the last vertex set in the proof
of Theorem 2. Indices 0,...,m-1 represent V_1,...,V_m and index m is V_{m+1};
ρ_i is shifted by one in the encoded indices. -/
noncomputable def lastSetExpansion (m : ℕ) (v ρ : ℕ → ℕ) : ℕ :=
  v 0 * ρ m *
    ∑ p ∈ Finset.Icc 1 m, v m ^ (p - 1) *
      ∑ P ∈ partitionsOf (Finset.univ : Finset (Fin m)) p,
        ∏ B ∈ P,
          ((∑ i ∈ B, v (i.val + 1)) ^ (B.card - 1) *
            ∏ i ∈ B.filter (fun i => i.val ≠ 0), ρ (i.val + 1))

def claim_1 : Prop :=
  ∀ (m : ℕ) (_hm : 1 ≤ m) (v ρ : ℕ → ℕ),
    lastSetExpansion m v ρ =
      v 0 * (∑ i ∈ Finset.range (m + 1), v i) ^ (m - 1) *
        ∏ i ∈ Finset.range m, ρ (i + 1)

end Audit.A5117s15
