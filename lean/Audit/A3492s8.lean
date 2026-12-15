import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3492s8

noncomputable def lossSeq (ell : ℝ → ℝ → ℝ) (T : ℕ) (A : Fin T → ℤ) (B : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, ell ((A i : ℝ)) (B i)

noncomputable def spread (ell : ℝ → ℝ → ℝ) (m : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ T : ℕ, 0 < T ∧ x = (T : ℝ) ∧
    ∀ (A : Fin T → ℤ) (B : Fin T → ℝ),
      (∀ i j : Fin T, i < j → A i < A j) →
      (∀ i j : Fin T, i ≤ j → B j ≤ B i) →
      m ≤ lossSeq ell T A B}

def claim_1 : Prop :=
  ∀ (ell : ℝ → ℝ → ℝ)
    (Omega : Type) [Fintype Omega] [Nonempty Omega]
    (chainLen : Omega → ℕ → ℕ → ℕ)
    (eta : ℕ → ℕ → ℝ)
    (r c : ℕ),
    (∑ om : Omega, (chainLen om r c : ℝ)) / (Fintype.card Omega : ℝ)
      ≤ 1 + spread ell (eta r c)

end Audit.A3492s8
