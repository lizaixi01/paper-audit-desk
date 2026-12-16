import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s9

def cDerivative {K : Type} [Field K] (f : K → K) (c a x : K) : K :=
  f (x + a) - c * f x

def APcN (K : Type) [Field K] [Fintype K] (f : K → K) (c : K) : Prop := by
  classical
  exact
    (∀ a b : K, Finset.card (Finset.univ.filter (fun x : K => cDerivative f c a x = b)) ≤ 2) ∧
      ∃ a b : K, Finset.card (Finset.univ.filter (fun x : K => cDerivative f c a x = b)) = 2

def claim_1 : Prop :=
  ∀ (p : Nat) (m : Nat), Nat.Prime p →
    ∀ (q : Nat), q = p ^ m →
      ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
        ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = q ^ 2 →
          ∀ (ι : F →+* K), Function.Injective ι →
            ∀ (a₀ a₁ : K), a₁ ≠ a₀ ^ q →
              ∀ (c : F), c ≠ 1 →
                APcN K
                  (fun x : K => x ^ (q + 1) + a₀ * x ^ q + a₁ * x)
                  (ι c)

end Audit.A3475s9
