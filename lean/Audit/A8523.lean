import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8523

-- traceList lists Tr(x^8 + x) in F_3 for x in F_81, at (ell, m) = (5, 1).
-- Here x runs over the 81 elements of F_81 in the order given by the
-- base 3 digits of its index, and beta = 1, alpha = 1.
def traceList : List (ZMod 3) := [0, 2, 0, 0, 0, 2, 1, 2, 2, 1, 2, 2, 1, 0, 0, 0, 1, 2, 0, 0, 2, 1, 2, 0, 1, 2, 1, 0, 0, 2, 1, 2, 0, 1, 0, 0, 2, 2, 0, 0, 0, 1, 0, 1, 0, 0, 1, 2, 2, 2, 1, 2, 0, 2, 1, 2, 2, 1, 2, 1, 0, 1, 2, 2, 0, 1, 0, 2, 2, 2, 0, 0, 2, 2, 0, 2, 1, 1, 1, 1, 2]

-- codeLen is the number of entries of traceList equal to 1,
-- that is, the size of the defining set D at alpha = 1 and beta = 1.
def codeLen : ℕ := (traceList.map (fun t => if t = 1 then 1 else 0)).sum

-- wtList lists the Hamming weight of the codeword c_gamma for gamma in F_81,
-- in the same order, at alpha = 1 and beta = 1, (ell, m) = (5, 1).
def wtList : List ℕ := [0, 12, 12, 15, 12, 15, 15, 15, 12, 15, 15, 12, 15, 18, 15, 12, 12, 12, 15, 12, 15, 12, 12, 12, 15, 15, 18, 15, 12, 15, 12, 12, 12, 15, 18, 15, 18, 15, 15, 18, 15, 15, 15, 15, 18, 18, 18, 18, 15, 12, 15, 15, 15, 18, 15, 15, 12, 15, 15, 18, 12, 12, 12, 18, 18, 18, 15, 18, 15, 15, 15, 12, 18, 15, 15, 15, 18, 15, 18, 15, 15]

-- countW21 is the number of codewords of weight 21.
def countW21 : ℕ := (wtList.filter (fun w => w = 21)).length

-- claim_1 is Theorem 4.2(b)(i), length, at (ell, m) = (7, 1):
-- n = q / 3 + (ell - 1) sqrt q / ell^m + (-ell^m + p - 1) / ell^m,
-- with q = 729, sqrt q = 27, p = 3, so the printed length is 1858 / 7.
def claim_1 : Prop := ∃ n : ℕ, (n : ℚ) = 729 / 3 + (7 - 1) * 27 / 7 + (-7 + 3 - 1) / 7

-- claim_2 is Theorem 4.2(b)(i), A_w4, at (ell, m) = (7, 1):
-- A_w4 = (ell - 1)^2 q / ell^(2m) + (ell - 1)(-ell^m + 2 ell - 2) sqrt q / ell^(2m)
-- - (ell - 1)(-p^m + p - 1) / ell^(2m), with q = 729, sqrt q = 27, p = 3,
-- so the printed value is 27060 / 49.
def claim_2 : Prop := ∃ a : ℕ, (a : ℚ) = (7 - 1) ^ 2 * 729 / 7 ^ 2 + (7 - 1) * (-7 + 2 * 7 - 2) * 27 / 7 ^ 2 - (7 - 1) * (-3 + 3 - 1) / 7 ^ 2

-- claim_3 is Theorem 4.2(c)(iv), length, at (ell, m) = (5, 1):
-- n = (q + 3 sqrt q) / 3 - (sqrt q + 1) / (2 ell^(m-1)), with q = 81, sqrt q = 9,
-- so the printed length is 31, while codeLen is the true size of D.
def claim_3 : Prop := 31 = codeLen

-- claim_4 is Theorem 4.2(c)(iv), A_w3, at (ell, m) = (5, 1):
-- the printed value is A_w3 = 1 for w3 = 2q / 9 + sqrt q / 3 = 21,
-- while countW21 is the true number of codewords of weight 21.
def claim_4 : Prop := 1 = countW21

end Audit.A8523
