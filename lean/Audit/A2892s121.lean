import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s121

-- Twice real part and the integral coefficient of the relevant quadratic
-- imaginary root in the 26 M24 classes of printed Table 1. Rows computed
-- independently from CTblLib 1.3.11 character tables and class fusions.

set_option maxHeartbeats 100000 in
def t6 : List ℤ := [191360, 0, 3712, 0, 0, 0, 632, 0, -16, 0, 0, 0, 192, 0, 0, 0, 80, 0, 40, 0, 0, 0, 22, 0, 22, 0, 16, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def t4 : List ℤ := [9152, 0, 320, 0, 0, 0, 116, 0, -16, 0, 0, 0, 32, 0, 0, 0, 32, 0, -4, 0, 0, 0, 10, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, -4, 0, -4, 0, -2, 0, -2, 0, -2, 0, -2, 0]

set_option maxHeartbeats 100000 in
def t3 : List ℤ := [5152, 0, 352, 0, 0, 0, 112, 0, 16, 0, 0, 0, 48, 0, 0, 0, 32, 0, 16, 0, 0, 0, 14, 0, 14, 0, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def t2 : List ℤ := [4048, 0, -16, 0, 0, 0, 52, 0, 16, 0, 0, 0, -8, 0, 0, 0, 8, 0, -4, 0, 0, 0, 2, 0, 2, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def t1 : List ℤ := [48, 0, 16, 0, 0, 0, 12, 0, 0, 0, 0, 0, 8, 0, 0, 0, 8, 0, 4, 0, 0, 0, 6, 0, 6, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0]

set_option maxHeartbeats 100000 in
def s8 : List ℤ := [88550, 0, 1510, 0, -154, 0, 350, 0, 2, 0, -26, 0, 70, 0, -10, 0, 60, 0, -2, 0, 2, 0, 14, 0, 14, 0, -2, 0, -4, 0, 0, 0, -2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s5 : List ℤ := [34500, 0, 1220, 0, 132, 0, 282, 0, 0, 0, 20, 0, 100, 0, 12, 0, 50, 0, 26, 0, 0, 0, 18, 0, 18, 0, 12, 0, 2, 0, 4, 0, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s3 : List ℤ := [3542, 0, -42, 0, 22, 0, 32, 0, 14, 0, 6, 0, -10, 0, -2, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s2 : List ℤ := [598, 0, 86, 0, 22, 0, 40, 0, -2, 0, 6, 0, 22, 0, -2, 0, 18, 0, 8, 0, -2, 0, 10, 0, 10, 0, 6, 0, 2, 0, 4, 0, 0, 0, -2, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s1 : List ℤ := [552, 0, 40, 0, -24, 0, 30, 0, 0, 0, -8, 0, 8, 0, 0, 0, 12, 0, -2, 0, 0, 0, 6, 0, 6, 0, 0, 0, -4, 0, 2, 0, -2, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s0 : List ℤ := [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0]

set_option maxHeartbeats 100000 in
def linearCombo (terms : List (ℤ × List ℤ)) : List ℤ :=
  terms.foldr (fun t acc => List.zipWith (fun x y => t.1 * x + y) t.2 acc)
    (List.replicate 52 0)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  linearCombo [(1, t6), (4, t4), (3, t3), (24535, t2), (24541, t1)] =
    linearCombo [(2, s8), (2, s5), (24533, s3), (6, s2), (24537, s1), (24537, s0)]

end Audit.A2892s121
