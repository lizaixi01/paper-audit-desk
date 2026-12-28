import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s5

noncomputable def bKernel {n : Nat} (C : Fin n → Fin n → ℝ) (eta : ℝ)
    (u v : Fin n → ℝ) (i j : Fin n) : ℝ :=
  Real.exp (u i / eta) * Real.exp ((-(C i j)) / eta) * Real.exp (v j / eta)

noncomputable def rowMass {n : Nat} (C : Fin n → Fin n → ℝ) (eta : ℝ)
    (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, bKernel C eta u v i j

noncomputable def colMass {n : Nat} (C : Fin n → Fin n → ℝ) (eta : ℝ)
    (u v : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, bKernel C eta u v i j

noncomputable def dualObjective {n : Nat} (C : Fin n → Fin n → ℝ) (a b : Fin n → ℝ)
    (tau eta : ℝ) (u v : Fin n → ℝ) : ℝ :=
  eta * (∑ i : Fin n, ∑ j : Fin n, Real.exp ((u i + v j - C i j) / eta)) +
    tau * (∑ i : Fin n, Real.exp ((-(u i)) / tau) * a i) +
    tau * (∑ j : Fin n, Real.exp ((-(v j)) / tau) * b j)

noncomputable def IsDualMinimizer {n : Nat} (C : Fin n → Fin n → ℝ) (a b : Fin n → ℝ)
    (tau eta : ℝ) (ustar vstar : Fin n → ℝ) : Prop :=
  ∀ u v : Fin n → ℝ,
    dualObjective C a b tau eta ustar vstar ≤ dualObjective C a b tau eta u v

noncomputable def sinkhornState {n : Nat} (C : Fin n → Fin n → ℝ) (a b : Fin n → ℝ)
    (tau eta : ℝ) (k : Nat) : (Fin n → ℝ) × (Fin n → ℝ) :=
  Nat.rec (motive := fun _ => (Fin n → ℝ) × (Fin n → ℝ))
    ((fun _ : Fin n => (0 : ℝ)), (fun _ : Fin n => (0 : ℝ)))
    (fun step prev =>
      if step % 2 = 0 then
        ((fun i : Fin n =>
            (prev.1 i / eta + Real.log (a i) - Real.log (rowMass C eta prev.1 prev.2 i)) *
              (eta * tau / (eta + tau))),
          prev.2)
      else
        (prev.1,
          (fun j : Fin n =>
            (prev.2 j / eta + Real.log (b j) - Real.log (colMass C eta prev.1 prev.2 j)) *
              (eta * tau / (eta + tau)))))
    k

noncomputable def sinkhornU {n : Nat} (C : Fin n → Fin n → ℝ) (a b : Fin n → ℝ)
    (tau eta : ℝ) (k : Nat) : Fin n → ℝ :=
  (sinkhornState C a b tau eta k).1

noncomputable def sinkhornV {n : Nat} (C : Fin n → Fin n → ℝ) (a b : Fin n → ℝ)
    (tau eta : ℝ) (k : Nat) : Fin n → ℝ :=
  (sinkhornState C a b tau eta k).2

noncomputable def maxOver {n : Nat} (f : Fin n → ℝ) : ℝ :=
  sSup (Set.range f)

noncomputable def claim_1 : Prop :=
  ∀ (n : Nat), 2 ≤ n →
    ∀ (C : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) (tau eta : ℝ) (k : Nat)
      (ustar vstar : Fin n → ℝ),
      (∀ i : Fin n, 0 < a i) →
      (∀ i : Fin n, 0 < b i) →
      0 < (∑ i : Fin n, a i) →
      0 < (∑ i : Fin n, b i) →
      0 < tau →
      0 < eta →
      (∀ i j : Fin n, 0 ≤ C i j) →
      IsDualMinimizer C a b tau eta ustar vstar →
      (∀ i : Fin n,
        |Real.log
            (rowMass C eta ustar vstar i /
              rowMass C eta (sinkhornU C a b tau eta k) (sinkhornV C a b tau eta k) i) -
            (ustar i - sinkhornU C a b tau eta k i) / eta| ≤
          maxOver (fun j : Fin n =>
            |vstar j - sinkhornV C a b tau eta k j| / eta)) ∧
      (∀ j : Fin n,
        |Real.log
            (colMass C eta ustar vstar j /
              colMass C eta (sinkhornU C a b tau eta k) (sinkhornV C a b tau eta k) j) -
            (vstar j - sinkhornV C a b tau eta k j) / eta| ≤
          maxOver (fun i : Fin n =>
            |ustar i - sinkhornU C a b tau eta k i| / eta))

end Audit.A2710s5
