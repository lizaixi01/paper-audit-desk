import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2648s4

open Classical
noncomputable def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (q : ℕ),
    q = Fintype.card F →
    2 ≤ q →
    ∀ (n J : ℕ) (a d : Fin n → Polynomial F) (p : Fin J → Polynomial F)
      (ν : Fin J → ℕ) (Q : Polynomial F)
      (α : Fin J → (Polynomial F ⧸ Ideal.span {Q}) → ℝ),
      (∀ i : Fin n, (d i).Monic) →
      (∀ i : Fin J, (p i).Monic ∧ Irreducible (p i) ∧ 1 ≤ ν i) →
      (∀ i k : Fin J, i ≤ k → (p i).natDegree ≤ (p k).natDegree) →
      Q = ∏ i : Fin J, (p i) ^ (ν i) →
      ∀ (j : Fin J) (h : Polynomial F),
        α j (Ideal.Quotient.mk (Ideal.span {Q}) h) ≤
          ∑ r ∈ Finset.Icc 1 (ν j), ∑ i : Fin n,
            if (p j) ^ r ∣ d i ∧ d i / (p j) ^ r ∣
                ∏ k : Fin J, (if k.val < j.val then (p k) ^ (ν k) else 1) ∧
                d i / (p j) ^ r ∣ h - a i then
              (((q : ℝ) ^ (p j).natDegree) ^ r)⁻¹
            else 0

end Audit.A2648s4
