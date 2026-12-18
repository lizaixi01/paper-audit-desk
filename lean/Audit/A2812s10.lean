import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2812s10

open Finset

def representations (a b n : ℕ) : ℕ :=
  (((range (n+1)) ×ˢ (range (n+1))).filter (fun z => z.1*a+z.2*b=n)).card

noncomputable def weighted (a b p : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, if representations a b n ≤ p then z^n * (n : ℂ) else 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  (∀ z : ℂ, IsPrimitiveRoot z 5 →
    weighted 7 5 0 z = 34*z + 2*z^2 + 65*z^3 + 13*z^4 ∧
    weighted 7 5 1 z = 286*z + 156*z^2 + 366*z^3 + 216*z^4 + 105 ∧
    weighted 7 5 2 z = 784*z + 555*z^2 + 912*z^3 + 664*z^4 + 455 ∧
    weighted 7 5 3 z = 1525*z + 1199*z^2 + 1703*z^3 + 1357*z^4 + 1050 ∧
    weighted 7 5 4 z = 2512*z + 2088*z^2 + 2739*z^3 + 2295*z^4 + 1890 ∧
    weighted 7 5 5 z = 3744*z + 3222*z^2 + 4020*z^3 + 3478*z^4 + 2975) ∧
  ∀ a b p : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b →
    ∀ z : ℂ, z^b=1 → z≠1 →
      weighted a b p z =
        ((a : ℂ)*b*((2*(p:ℂ)+1)*a-1))/(2*(z^a-1)) -
        ((a : ℂ)^2*z^a)/(z^a-1)^2 + z/(z-1)^2

end Audit.A2812s10
