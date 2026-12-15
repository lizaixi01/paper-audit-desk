import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s13

def PcN {E : Type*} [Field E] (c : E) (F : E → E) : Prop :=
  ∀ a : E, Function.Bijective (fun x : E => F (x + a) - c * F x)

def claim_1 : Prop :=
  ∀ (K E : Type*) [Field K] [Field E] [Fintype K] [Fintype E]
    [Algebra K E] [FiniteDimensional K E]
    (p m n : ℕ) (hp : Nat.Prime p) (hm : 0 < m) (hn : 0 < n)
    (hchar : ringChar K = p) (hcard : Fintype.card K = p ^ m)
    (hext : Fintype.card E = (p ^ m) ^ n)
    (φ : E →ₗ[K] E) (g : Polynomial E) (u : K) (c : K),
    φ 1 ≠ 0 →
    u ≠ 0 →
    c ≠ 1 →
    let q : ℕ := Fintype.card K
    let τ : E →ₗ[K] K := Algebra.trace K E
    let F : E → E := fun x =>
      algebraMap K E u * φ x +
        g.eval (algebraMap K E (τ x)) ^ q -
        g.eval (algebraMap K E (τ x))
    PcN (algebraMap K E c) F ↔
      LinearMap.ker φ ⊓ LinearMap.ker τ = ⊥

end Audit.A3475s13
