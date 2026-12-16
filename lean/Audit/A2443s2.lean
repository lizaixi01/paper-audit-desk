import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2443s2

open Finset

/-- The function f_1 over 𝔽_{p^n} with p^n = 7 (i.e. p = 7, n = 1), namely
    f_1(x) = x^((p^n+3)/2) + x^2 = x^5 + x^2. -/
def f1 (x : ZMod 7) : ZMod 7 := x ^ 5 + x ^ 2

/-- The DDT entry δ_{f_1}(a,b) = #{x ∈ 𝔽_7 : f_1(x+a) - f_1(x) = b}. -/
def delta (a b : ZMod 7) : ℕ :=
  (univ.filter fun x => f1 (x + a) - f1 x = b).card

/-- ω_i = #{(a,b) ∈ 𝔽_7 × 𝔽_7 : δ_{f_1}(a,b) = i}. -/
def omega (i : ℕ) : ℕ :=
  (univ.filter fun p : ZMod 7 × ZMod 7 => delta p.1 p.2 = i).card

/-- The differential uniformity Δ_{f_1} = max{δ_{f_1}(a,b) : a ∈ 𝔽_7^*, b ∈ 𝔽_7}. -/
def Delta : ℕ :=
  (univ.erase 0).sup fun a => univ.sup fun b => delta a b

def claim_1 : Prop :=
  Delta = 2 ∧
  omega 0 = 18 ∧
  omega 1 = 12 ∧
  omega 2 = 18 ∧
  omega 7 = 1 ∧
  ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 7 → omega i = 0

end Audit.A2443s2
