import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s16

noncomputable def traceFp (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] (x : K) : ZMod p :=
  Algebra.trace (ZMod p) K x

noncomputable def Qpoly (p m : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K] (c : ℕ → K) (x : K) : ZMod p :=
  ∑ i ∈ Finset.range (m / 2 + 1), traceFp p K (c i * x ^ (p ^ i + 1))

noncomputable def DQFinset (p m : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] (c : ℕ → K) : Finset K :=
  Finset.univ.filter fun x => x ≠ 0 ∧ Qpoly p m K c x = 0

noncomputable def codeMap (p m : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] (c : ℕ → K) : K →ₗ[ZMod p] ({x // x ∈ DQFinset p m K c} → ZMod p) :=
  LinearMap.pi fun d => (Algebra.trace (ZMod p) K).comp ((LinearMap.mul (ZMod p) K).flip d.1)

noncomputable def codeWt (p m : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] (c : ℕ → K) (b : K) : ℕ :=
  (Finset.univ.filter fun d : {x // x ∈ DQFinset p m K c} => codeMap p m K c b d ≠ 0).card

noncomputable def weightCount (p m : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] (c : ℕ → K) (w : ℤ) : ℕ :=
  (Finset.univ.filter fun b : K => (codeWt p m K c b : ℤ) = w).card

noncomputable def isBent (p m : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] [NeZero p] (f : K → ZMod p) : Prop :=
  ∀ lam : K, ‖∑ x : K, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) ^ ((f x - traceFp p K (lam * x)).val)‖ = (p : ℝ) ^ ((m : ℝ) / 2)

def claim_1 : Prop :=
  ∀ (p m : ℕ) [NeZero p] [Fact p.Prime] (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K],
    Odd p → 0 < m → Module.finrank (ZMod p) K = m → Fintype.card K = p ^ m →
    ∀ c : ℕ → K, isBent p m K (Qpoly p m K c) →
      (Odd m →
        ((DQFinset p m K c).card : ℤ) = (p : ℤ) ^ (m - 1) - 1 ∧
        Module.finrank (ZMod p) (LinearMap.range (codeMap p m K c)) = m ∧
        (weightCount p m K c 0 : ℤ) = 1 ∧
        (weightCount p m K c (((p : ℤ) - 1) * ((p : ℤ) ^ (m - 2) - (p : ℤ) ^ ((m - 3) / 2))) : ℤ) = ((p : ℤ) - 1) / 2 * ((p : ℤ) ^ (m - 1) + (p : ℤ) ^ ((m - 1) / 2)) ∧
        (weightCount p m K c (((p : ℤ) - 1) * (p : ℤ) ^ (m - 2)) : ℤ) = (p : ℤ) ^ (m - 1) - 1 ∧
        (weightCount p m K c (((p : ℤ) - 1) * ((p : ℤ) ^ (m - 2) + (p : ℤ) ^ ((m - 3) / 2))) : ℤ) = ((p : ℤ) - 1) / 2 * ((p : ℤ) ^ (m - 1) - (p : ℤ) ^ ((m - 1) / 2))) ∧
      (Even m →
        ∃ eps : ℤ, (eps = 1 ∨ eps = -1) ∧
          ((DQFinset p m K c).card : ℤ) = (p : ℤ) ^ (m - 1) + eps * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
          Module.finrank (ZMod p) (LinearMap.range (codeMap p m K c)) = m ∧
          (weightCount p m K c 0 : ℤ) = 1 ∧
          (weightCount p m K c (((p : ℤ) - 1) * (p : ℤ) ^ (m - 2)) : ℤ) = (p : ℤ) ^ (m - 1) + eps * ((p : ℤ) - 1) * (p : ℤ) ^ ((m - 2) / 2) - 1 ∧
          (weightCount p m K c (((p : ℤ) - 1) * ((p : ℤ) ^ (m - 2) + eps * (p : ℤ) ^ ((m - 2) / 2))) : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) ^ (m - 1) - eps * (p : ℤ) ^ ((m - 2) / 2)))

end Audit.A3140s16
