import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s15

noncomputable def cDeltaUniformity {α : Type} [Field α] [Fintype α] (F : α → α) (c : α) : ℕ :=
  Finset.univ.sup fun a : α =>
    Finset.univ.sup fun b : α =>
      Set.ncard {x : α | F (x + a) - c * F x = b}

def IsPCN {α : Type} [Field α] [Fintype α] (F : α → α) (c : α) : Prop :=
  cDeltaUniformity F c = 1

def claim_1 : Prop :=
  ∀ (p m n : ℕ) (_hp : p.Prime) (_hm : 0 < m) (_hn : 0 < n),
    ∀ (K L : Type) [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L]
      [CharP K p] [CharP L p],
      Fintype.card K = p ^ m →
      Fintype.card L = (p ^ m) ^ n →
      Module.finrank K L = n →
      ∀ u : K, u ≠ 0 →
        ∀ c : K, c ≠ 1 →
          p ∣ n →
          ∀ φ : L →ₗ[K] L, φ 1 ≠ 0 →
            ∀ g : Polynomial L,
              (∀ x : K, ∃ y : K, Polynomial.eval (algebraMap K L x) g = algebraMap K L y) →
              (IsPCN
                (fun x : L =>
                  algebraMap K L u * φ x +
                    Polynomial.eval (algebraMap K L (Algebra.trace K L x)) g)
                (algebraMap K L c) ↔
                ∀ x : L, φ x = 0 → Algebra.trace K L x = 0 → x = 0)

end Audit.A3475s15
