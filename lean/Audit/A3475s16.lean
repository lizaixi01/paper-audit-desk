import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s16

def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (m n : ℕ) (hm : 0 < m) (hn : 0 < n),
    ∀ (K E : Type) [Field K] [Field E] [Fintype K] [Fintype E] [Algebra K E],
      Fintype.card K = p ^ m → Fintype.card E = (p ^ m) ^ n →
      ∀ (φ : E →ₗ[K] E) (u c : K), u ≠ 0 → c ≠ 1 →
        ∀ (d : ℕ), 0 < d → d ∣ p ^ m - 1 →
          ∀ g : Polynomial E,
            let J : Set E := {y | ∃ x : E, y = x ^ (p ^ m) - x}
            let F : E → E := fun x =>
              algebraMap K E u * φ x + (g.eval (x ^ (p ^ m) - x)) ^ (((p ^ m) ^ n - 1) / d)
            ((∀ a : E, Function.Bijective
                (fun x : E => F (x + a) - algebraMap K E c * F x)) ↔
              (∀ k : K, φ (algebraMap K E k) = 0 → k = 0) ∧ Set.BijOn φ J J) ∧
            (p = 2 →
              (∀ y : K, (∃ k : K, φ (algebraMap K E k) = algebraMap K E y) →
                Set.ncard {k : K | φ (algebraMap K E k) = algebraMap K E y} = 2) →
              Set.BijOn φ J J →
              ∀ a b : E, Set.ncard {x : E | F (x + a) - algebraMap K E c * F x = b} ≤ 2)

end Audit.A3475s16
