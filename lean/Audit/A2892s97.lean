import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s97

-- Twice real part and the integral coefficient of the relevant quadratic
-- imaginary root in the 26 M24 classes of printed Table 1. Rows computed
-- independently from CTblLib 1.3.11 character tables and class fusions.

set_option maxHeartbeats 100000 in
def r4 : List ℤ := [504, 0, 56, 0, 24, 0, 18, 0, 0, 0, 8, 0, 8, 0, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, -2, 0, -2, 0]

set_option maxHeartbeats 100000 in
def s2 : List ℤ := [598, 0, 86, 0, 22, 0, 40, 0, -2, 0, 6, 0, 22, 0, -2, 0, 18, 0, 8, 0, -2, 0, 10, 0, 10, 0, 6, 0, 2, 0, 4, 0, 0, 0, -2, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s0 : List ℤ := [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0]

set_option maxHeartbeats 100000 in
def t1 : List ℤ := [48, 0, 16, 0, 0, 0, 12, 0, 0, 0, 0, 0, 8, 0, 0, 0, 8, 0, 4, 0, 0, 0, 6, 0, 6, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0]

set_option maxHeartbeats 100000 in
def linearCombo (terms : List (ℤ × List ℤ)) : List ℤ :=
  terms.foldr (fun t acc => List.zipWith (fun x y => t.1 * x + y) t.2 acc)
    (List.replicate 52 0)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  linearCombo [(1, r4)] =
    linearCombo [(1, s2), (1, s0), (-2, t1)]

end Audit.A2892s97
