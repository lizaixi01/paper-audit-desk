import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s119

-- Twice real part and the integral coefficient of the relevant quadratic
-- imaginary root in the 26 M24 classes of printed Table 1. Rows computed
-- independently from CTblLib 1.3.11 character tables and class fusions.

set_option maxHeartbeats 100000 in
def t8 : List ℤ := [598000, 0, 1360, 0, 0, 0, 40, 0, 16, 0, 0, 0, 40, 0, 0, 0, 0, 0, -8, 0, 0, 0, -10, 0, -10, 0, 4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def t7 : List ℤ := [340032, 0, -1344, 0, 0, 0, 228, 0, 0, 0, 0, 0, -32, 0, 0, 0, -8, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s2 : List ℤ := [598, 0, 86, 0, 22, 0, 40, 0, -2, 0, 6, 0, 22, 0, -2, 0, 18, 0, 8, 0, -2, 0, 10, 0, 10, 0, 6, 0, 2, 0, 4, 0, 0, 0, -2, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s12 : List ℤ := [690690, 0, -1022, 0, 66, 0, 138, 0, -42, 0, -46, 0, 2, 0, 10, 0, -20, 0, 10, 0, 6, 0, 0, 0, 0, 0, 2, 0, -4, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s10 : List ℤ := [189750, 0, 310, 0, -330, 0, 30, 0, 42, 0, 22, 0, -10, 0, -10, 0, 0, 0, -2, 0, -6, 0, -6, 0, -6, 0, 6, 0, 0, 0, 0, 0, -2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s6 : List ℤ := [54600, 0, 840, 0, 264, 0, 96, 0, 0, 0, 24, 0, 40, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, -4, 0, 0, 0, 0, 0, -2, 0, -2, 0]

set_option maxHeartbeats 100000 in
def s3 : List ℤ := [3542, 0, -42, 0, 22, 0, 32, 0, 14, 0, 6, 0, -10, 0, -2, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def t1 : List ℤ := [48, 0, 16, 0, 0, 0, 12, 0, 0, 0, 0, 0, 8, 0, 0, 0, 8, 0, 4, 0, 0, 0, 6, 0, 6, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0]

set_option maxHeartbeats 100000 in
def linearCombo (terms : List (ℤ × List ℤ)) : List ℤ :=
  terms.foldr (fun t acc => List.zipWith (fun x y => t.1 * x + y) t.2 acc)
    (List.replicate 52 0)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  linearCombo [(1, t8), (1, t7), (1, s2)] =
    linearCombo [(1, s12), (1, s10), (1, s6), (1, s3), (1, t1)]

end Audit.A2892s119
