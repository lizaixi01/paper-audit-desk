import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3447s5

def perturbedPower {K : Type} [Field K] (k : ℕ) (u v w : K) (x : K) : K :=
  (x ^ (3^k) - x) ^ ((3^(3*k)-1)/2+1) +
    u*x + v*x ^ (3^k) + w*x ^ (3^(2*k))

def claim_1 : Prop := by
  classical
  exact ∀ (k : ℕ), 0 < k →
    ∀ (K : Type) [Field K] [CharP K 3] [Fintype K], Fintype.card K = 3^(3*k) →
    ∀ u v w : ZMod 3, u+v+w ≠ 0 →
    ∀ (a b : K),
      let f := perturbedPower k (ZMod.castHom (dvd_refl 3) K u) (ZMod.castHom (dvd_refl 3) K v)
        (ZMod.castHom (dvd_refl 3) K w)
      (Finset.univ.filter (fun x => f (x+a) - (-1 : K) * f x = b)).card ≤ 2

end Audit.A3447s5
