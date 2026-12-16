import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s12

noncomputable def privLoss (R : Type) (p q : R → ℝ) (y : R) : ℝ :=
  Real.log (p y / q y)

noncomputable def privLossMean (R : Type) (p q : R → ℝ) : ℝ :=
  ∑' y, p y * privLoss R p q y

def isPMF (R : Type) (p : R → ℝ) : Prop :=
  (∀ y, 0 ≤ p y) ∧ HasSum p 1

def subgaussianDivergence (R : Type) (p q : R → ℝ) (μ τ : ℝ) : Prop :=
  isPMF R p ∧ isPMF R q ∧
  {y : R | p y ≠ 0} = {y : R | q y ≠ 0} ∧
  Summable (fun y => p y * privLoss R p q y) ∧
  privLossMean R p q ≤ μ ∧
  ∀ lam : ℝ,
    Summable (fun y => p y * Real.exp (lam * (privLoss R p q y - privLossMean R p q))) ∧
    (∑' y, p y * Real.exp (lam * (privLoss R p q y - privLossMean R p q)))
      ≤ Real.exp (lam ^ 2 * τ ^ 2 / 2)

def adjacentDB (U : Type) (n : ℕ) (x y : Fin n → U) : Prop :=
  ∃ i : Fin n, ∀ j : Fin n, j ≠ i → x j = y j

def cdpMechanism (U : Type) (n : ℕ) (R : Type)
    (M : (Fin n → U) → R → ℝ) (μ τ : ℝ) : Prop :=
  ∀ x y : Fin n → U, adjacentDB U n x y →
    subgaussianDivergence R (M x) (M y) μ τ

def histPrefix (k : ℕ) (R : Type) (y : Fin k → R) (i : Fin k) : Fin i.val → R :=
  fun j => y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

def compGame (U : Type) (n k : ℕ) (R : Type)
    (μs τs : Fin k → ℝ)
    (M : (i : Fin k) → (Fin i.val → R) → (Fin n → U) → R → ℝ)
    (xU xV : (i : Fin k) → (Fin i.val → R) → Fin n → U) : Prop :=
  (∀ i : Fin k, 0 ≤ μs i) ∧
  (∀ i : Fin k, 0 ≤ τs i) ∧
  (∀ (i : Fin k) (h : Fin i.val → R), adjacentDB U n (xU i h) (xV i h)) ∧
  (∀ (i : Fin k) (h : Fin i.val → R), cdpMechanism U n R (M i h) (μs i) (τs i))

noncomputable def compPMF (U : Type) (n k : ℕ) (R : Type)
    (M : (i : Fin k) → (Fin i.val → R) → (Fin n → U) → R → ℝ)
    (xdb : (i : Fin k) → (Fin i.val → R) → Fin n → U)
    (y : Fin k → R) : ℝ :=
  ∏ i : Fin k, M i (histPrefix k R y i) (xdb i (histPrefix k R y i)) (y i)

def claim_1 : Prop :=
  ∀ (U : Type) (n k : ℕ) (R : Type) (μs τs : Fin k → ℝ)
    (M : (i : Fin k) → (Fin i.val → R) → (Fin n → U) → R → ℝ)
    (xU xV : (i : Fin k) → (Fin i.val → R) → Fin n → U),
    compGame U n k R μs τs M xU xV →
    subgaussianDivergence (Fin k → R)
      (compPMF U n k R M xU)
      (compPMF U n k R M xV)
      (∑ i : Fin k, μs i)
      (Real.sqrt (∑ i : Fin k, (τs i) ^ 2))

end Audit.A3633s12
