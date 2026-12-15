import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2648s5

open Classical
noncomputable def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (q : ℕ),
    q = Fintype.card F →
    2 ≤ q →
    ∀ (n J : ℕ) (a d : Fin n → Polynomial F) (p : Fin J → Polynomial F)
      (ν : Fin J → ℕ) (Q : Polynomial F) (δ : Fin J → ℝ)
      (P : ℕ → Polynomial F → Polynomial F → ℝ),
      (∀ i : Fin n, (d i).Monic) →
      (∀ i : Fin J, (p i).Monic ∧ Irreducible (p i) ∧ 1 ≤ ν i) →
      (∀ i k : Fin J, i ≤ k → (p i).natDegree ≤ (p k).natDegree) →
      Q = ∏ i : Fin J, (p i) ^ (ν i) →
      (∀ j : Fin J, δ j ∈ Set.Icc (0 : ℝ) (1 / 2)) →
      ∀ (j : ℕ), j ≤ J →
        ∀ (f : Polynomial F) (dmod : Polynomial F),
          dmod.Monic → dmod ∣ Q →
          P j f dmod ≤
            ((q : ℝ) ^ dmod.natDegree)⁻¹ *
              ∏ i ∈ Finset.univ.filter
                (fun i : Fin J => 1 ≤ i.val ∧ i.val ≤ j ∧ p i ∣ dmod),
                (1 - δ i)⁻¹

end Audit.A2648s5
