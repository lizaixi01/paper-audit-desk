import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s118

-- Twice real part and the integral coefficient of the relevant quadratic
-- imaginary root in the 26 M24 classes of printed Table 1. Rows computed
-- independently from CTblLib 1.3.11 character tables and class fusions.

set_option maxHeartbeats 100000 in
def s14 : List ℤ := [966000, 0, -1680, 0, 240, 0, 390, 0, 0, 0, 16, 0, -80, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s8 : List ℤ := [88550, 0, 1510, 0, -154, 0, 350, 0, 2, 0, -26, 0, 70, 0, -10, 0, 60, 0, -2, 0, 2, 0, 14, 0, 14, 0, -2, 0, -4, 0, 0, 0, -2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def t8 : List ℤ := [598000, 0, 1360, 0, 0, 0, 40, 0, 16, 0, 0, 0, 40, 0, 0, 0, 0, 0, -8, 0, 0, 0, -10, 0, -10, 0, 4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def t7 : List ℤ := [340032, 0, -1344, 0, 0, 0, 228, 0, 0, 0, 0, 0, -32, 0, 0, 0, -8, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s7 : List ℤ := [75348, 0, 84, 0, -108, 0, 180, 0, 0, 0, 4, 0, -12, 0, 12, 0, 18, 0, -12, 0, 0, 0, 0, 0, 0, 0, -4, 0, 2, 0, -2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s4 : List ℤ := [17710, 0, -210, 0, 110, 0, 70, 0, -14, 0, -2, 0, -18, 0, -10, 0, 0, 0, 6, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def t2 : List ℤ := [4048, 0, -16, 0, 0, 0, 52, 0, 16, 0, 0, 0, -8, 0, 0, 0, 8, 0, -4, 0, 0, 0, 2, 0, 2, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s2 : List ℤ := [598, 0, 86, 0, 22, 0, 40, 0, -2, 0, 6, 0, 22, 0, -2, 0, 18, 0, 8, 0, -2, 0, 10, 0, 10, 0, 6, 0, 2, 0, 4, 0, 0, 0, -2, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s1 : List ℤ := [552, 0, 40, 0, -24, 0, 30, 0, 0, 0, -8, 0, 8, 0, 0, 0, 12, 0, -2, 0, 0, 0, 6, 0, 6, 0, 0, 0, -4, 0, 2, 0, -2, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def linearCombo (terms : List (ℤ × List ℤ)) : List ℤ :=
  terms.foldr (fun t acc => List.zipWith (fun x y => t.1 * x + y) t.2 acc)
    (List.replicate 52 0)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  linearCombo [(1, s14), (1, s8)] =
    linearCombo [(1, t8), (1, t7), (1, s7), (2, s4), (1, t2), (1, s2), (2, s1)]

end Audit.A2892s118
