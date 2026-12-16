import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3257s4

structure SymFun where
  q : ℝ
  q_ne_zero : q ≠ 0
  e : ℕ → ℝ
  h : ℤ → ℝ
  mul : ℝ → ℝ → ℝ
  hall : ℝ → ℝ → ℝ
  ePerp : ℕ → ℝ → ℝ
  ePerp_spec : ∀ i P H, hall (ePerp i P) H = hall P (mul (e i) H)
  hPerp : ℕ → ℝ → ℝ
  hPerp_spec : ∀ i P H, hall (hPerp i P) H = hall P (mul (h i) H)
  C : ℤ → ℝ → ℝ
  C_sum : ∀ (m : ℤ) (P : ℝ),
    HasSum (fun r : ℕ => ((-1 / q) ^ (m - 1)) * (q ^ (-(r : ℤ))) * h (m + (r : ℤ)) * hPerp r P) (C m P)
  S : ℤ → ℝ → ℝ
  S_sum : ∀ (m : ℤ) (P : ℝ),
    HasSum (fun r : ℕ => ((-1 : ℝ) ^ r) * h (m + (r : ℤ)) * ePerp r P) (S m P)
  claim_sum : ∀ (m : ℤ) (P : ℝ), ∃ a : ℝ,
    HasSum (fun i : ℕ => C (m + (i : ℤ)) (ePerp i P)) a

noncomputable def claim_1 : Prop :=
  ∀ (M : SymFun) (m : ℤ) (P : ℝ),
    M.S m P = ((-M.q) ^ (m - 1)) * Classical.choose (M.claim_sum m P)

end Audit.A3257s4
