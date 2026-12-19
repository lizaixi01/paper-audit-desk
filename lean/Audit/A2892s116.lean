import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s116

-- Twice real part and the integral coefficient of the relevant quadratic
-- imaginary root in the 26 M24 classes of printed Table 1. Rows computed
-- independently from CTblLib 1.3.11 character tables and class fusions.

set_option maxHeartbeats 100000 in
def t5 : List ℤ := [80960, 0, -320, 0, 0, 0, 140, 0, -16, 0, 0, 0, -32, 0, 0, 0, 0, 0, 4, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def t4 : List ℤ := [9152, 0, 320, 0, 0, 0, 116, 0, -16, 0, 0, 0, 32, 0, 0, 0, 32, 0, -4, 0, 0, 0, 10, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, -4, 0, -4, 0, -2, 0, -2, 0, -2, 0, -2, 0]

set_option maxHeartbeats 100000 in
def s3 : List ℤ := [3542, 0, -42, 0, 22, 0, 32, 0, 14, 0, 6, 0, -10, 0, -2, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s0 : List ℤ := [2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0]

set_option maxHeartbeats 100000 in
def s7 : List ℤ := [75348, 0, 84, 0, -108, 0, 180, 0, 0, 0, 4, 0, -12, 0, 12, 0, 18, 0, -12, 0, 0, 0, 0, 0, 0, 0, -4, 0, 2, 0, -2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s4 : List ℤ := [17710, 0, -210, 0, 110, 0, 70, 0, -14, 0, -2, 0, -18, 0, -10, 0, 0, 0, 6, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def s2 : List ℤ := [598, 0, 86, 0, 22, 0, 40, 0, -2, 0, 6, 0, 22, 0, -2, 0, 18, 0, 8, 0, -2, 0, 10, 0, 10, 0, 6, 0, 2, 0, 4, 0, 0, 0, -2, 0, 2, 0, 2, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0]

set_option maxHeartbeats 100000 in
def linearCombo (terms : List (ℤ × List ℤ)) : List ℤ :=
  terms.foldr (fun t acc => List.zipWith (fun x y => t.1 * x + y) t.2 acc)
    (List.replicate 52 0)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  linearCombo [(1, t5), (1, t4), (1, s3), (1, s0)] =
    linearCombo [(1, s7), (1, s4), (1, s2)]

end Audit.A2892s116
