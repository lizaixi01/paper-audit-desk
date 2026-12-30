import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s21

noncomputable def truncVec {p : ℕ} (v : Fin p → ℝ) (I : Finset (Fin p)) : Fin p → ℝ :=
  fun i => if i ∈ I then v i else 0

noncomputable def l2Norm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin p, v i ^ 2)

def claim_1 : Prop :=
  ∀ (p : ℕ), 0 < p → ∀ (β : Fin p → ℝ) (σ : ℝ), 0 ≤ σ →
    (∑ i : Fin p, min (β i ^ 2) (σ ^ 2)) =
      (Finset.univ : Finset (Finset (Fin p))).inf' ⟨∅, Finset.mem_univ ∅⟩
        (fun I => l2Norm (β - truncVec β I) ^ 2 + (I.card : ℝ) * σ ^ 2)

end Audit.A10232s21
