import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s17

def claim_1 : Prop :=
  ∀ {p : ℕ} [hp : Fact p.Prime] {m n t : ℕ} (hm : 0 < m) (hn : 0 < n),
    ∀ (K : Type*) [Field K] [Fintype K] [CharP K p],
      ∀ (F : Type*) [Field F] [Fintype F] [Algebra K F] [CharP F p],
        (Fintype.card K = p ^ m) →
        (Fintype.card F = p ^ (m * n)) →
        let q := Fintype.card K
        let qn := Fintype.card F
        let J := Set.range (fun x : F => x ^ q - x)
        ∀ (u : K) (hu : u ≠ 0) (c : K) (hc : c ≠ 1),
          ∀ (phi : F →ₗ[K] F) (g : Polynomial F),
            ∀ (d : Fin t → ℕ),
              (∀ i, 1 ≤ d i ∧ d i ∣ (q - 1)) →
              let F_poly := fun x : F =>
                (algebraMap K F) u * phi x +
                Finset.sum Finset.univ (fun i =>
                  (g.eval (x ^ q - x)) ^ ((qn - 1) / (d i)))
              let isPcN := ∀ a b : F, Set.ncard {x : F | F_poly (x + a) - (algebraMap K F) c * F_poly x = b} = 1
              let isAPcN := ∀ a b : F, Set.ncard {x : F | F_poly (x + a) - (algebraMap K F) c * F_poly x = b} ≤ 2
              let phiPermutesJ := Set.BijOn phi J J
              let phiKernelTrivial := ({x : F | phi x = 0} ∩ Set.range (algebraMap K F)) = {0}
              let isTwoToOne := ∀ y : K, Set.ncard {x : K | phi (algebraMap K F x) = algebraMap K F y} = 2
              (isPcN ↔ (phiKernelTrivial ∧ phiPermutesJ)) ∧
              (p = 2 → (isTwoToOne ∧ phiPermutesJ) → isAPcN)

end Audit.A3475s17
