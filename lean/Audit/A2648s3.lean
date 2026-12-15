import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2648s3

open Classical
noncomputable def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (q : ℕ),
    q = Fintype.card F →
    2 ≤ q →
    ∀ (n J s : ℕ) (a d : Fin n → Polynomial F) (p : Fin J → Polynomial F)
      (ν : Fin J → ℕ) (Q : Polynomial F)
      (α : Fin J → (Polynomial F ⧸ Ideal.span {Q}) → ℝ)
      (P : Fin (J + 1) → (Polynomial F ⧸ Ideal.span {Q}) → ℝ)
      (M1 M2 δ : Fin J → ℝ),
      (∀ i : Fin n, (d i).Monic) →
      (∀ i k : Fin n, i ≤ k → (d i).natDegree ≤ (d k).natDegree) →
      (∀ dmod : Polynomial F,
        (Finset.univ.filter (fun i : Fin n => d i = dmod)).card ≤ s) →
      (∃ i : Fin n, (Finset.univ.filter (fun k : Fin n => d k = d i)).card = s) →
      (∀ i : Fin J, (p i).Monic ∧ Irreducible (p i) ∧ 1 ≤ ν i) →
      (∀ i k : Fin J, i ≤ k → (p i).natDegree ≤ (p k).natDegree) →
      Q = ∏ i : Fin J, (p i) ^ (ν i) →
      (∀ j : Fin J, δ j ∈ Set.Icc (0 : ℝ) (1 / 2)) →
      (∀ j : Fin J, ∀ f,
        M1 j = ∑' f : (Polynomial F ⧸ Ideal.span {Q}), α j f * P ⟨j.val, by omega⟩ f) →
      (∀ j : Fin J, ∀ f,
        M2 j = ∑' f : (Polynomial F ⧸ Ideal.span {Q}), (α j f) ^ 2 * P ⟨j.val, by omega⟩ f) →
      (∑ j : Fin J, min (M1 j) (M2 j / (4 * δ j * (1 - δ j))) < 1) →
      ¬ (∀ f : Polynomial F, ∃ i : Fin n, d i ∣ f - a i)

end Audit.A2648s3
