import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s3

def claim_1 : Prop :=
  ∀ (r n m : ℕ) (c : ℝ), 1 ≤ r → 0 < c →
    ∀ (H : Finset (Finset (Fin m))) (F : Finset (Fin m))
      (φ : ↥F → Fin n) (J : Finset (Finset (Fin n))),
      (∀ f ∈ H, f.card = r) →
      (Finset.biUnion H id = Finset.univ) →
      Function.Injective φ →
      (∀ e ∈ J, e.card = r) →
      (∀ e : Finset (Fin n), e.card = r - 1 →
        ((J.filter (fun f => e ⊆ f)).card : ℝ) < c * n) →
      (Set.ncard {ψ : Fin m → Fin n |
        Function.Injective ψ ∧ (∀ x : ↥F, ψ x = φ x) ∧
        ∃ f ∈ H, ¬ f ⊆ F ∧ Finset.image ψ f ∈ J} : ℝ) <
        c * ((H.filter (fun f => ¬ f ⊆ F)).card : ℝ) * (n : ℝ) ^ (m - F.card)

end Audit.A3551s3
