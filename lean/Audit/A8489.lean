import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8489

open scoped BigOperators

-- zetaC is the primitive cube root of unity used in the paper, denoted zeta.
noncomputable def zetaC : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

-- trTab lists Tr(xi^j) in F_3 for j = 0, ..., 9, at (ell, m) = (5, 1).
-- Paper Lemma 2.4 gives 4, 1, -1, 1, -1, -4, -1, 1, -1, 1; reduced mod 3.
def trTab : Fin 10 → ZMod 3 := ![1, 1, 2, 1, 2, 2, 2, 1, 2, 1]

-- chiPow t is zeta^t, the value of the canonical additive character
-- on an element of trace t.
noncomputable def chiPow (t : ZMod 3) : ℂ := zetaC ^ t.val

-- Sone is S(1) = sum_{i=0}^{9} chi(xi^i), paper (2.1), at (ell, m) = (5, 1).
noncomputable def Sone : ℂ := ∑ i : Fin 10, chiPow (trTab i)

-- expTab lists Tr(xi^k) + Tr(g^k) in F_3 for k = 0, ..., 79, at (ell, m) = (5, 1),
-- where g is a primitive element of F_81 with g^8 = xi, so as k runs,
-- x = g^k runs over F_81^* and x^8 = xi^k.
-- The entries were computed by direct enumeration in F_81.
def expTab : Fin 80 → ZMod 3 := ![2, 0, 0, 0, 1, 2, 0, 2, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 0, 0, 1, 2, 2, 0, 0, 2, 2, 0, 1, 2, 0, 1, 1, 0, 2, 2, 1, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 2, 2, 0, 1, 0, 2, 0, 0, 1, 2, 1, 0, 2, 2, 1, 2, 2, 2, 0, 0, 2, 1, 0, 2, 2, 2, 0, 1, 2, 1]

-- S11 is S(1, 1) = sum_{x in F_81^*} chi(x^8 + x), paper (2.1), at (ell, m) = (5, 1),
-- written with x = g^k: chi(x^8 + x) = zeta^(Tr(xi^k) + Tr(g^k)).
noncomputable def S11 : ℂ := ∑ k : Fin 80, chiPow (expTab k)

-- Hval is H(zeta^{-1}) from Theorem 3.1(c), third branch, at (ell, m) = (5, 1):
-- H(x) = -x^{(-1)^m} + (sqrt q + 1)(2 ell^{m-1} x^{(-1)^m} - 2 ell^{m-1} + 3) / (2 ell^{m-1}),
-- with m = 1, sqrt q = 9, ell^{m-1} = 1, and (zeta^{-1})^{-1} = zeta.
noncomputable def Hval : ℂ := -zetaC + (9 + 1) * (2 * zetaC - 2 + 3) / 2

-- claim_1 is Lemma 2.1 at a = 1, b = 1, (ell, m) = (5, 1):
-- S(1, 1) = chi(1) sqrt q - (sqrt q + 1) / (2 ell^m) S(1),
-- with chi(1) = zeta since Tr(1) = 4 = 1 mod 3, sqrt q = 9, 2 ell^m = 10.
-- The printed statement writes the exponent as (q-1)/N; the proof (3.1)
-- uses N = 2 ell^m, which is the reading used here.
def claim_1 : Prop := S11 = zetaC * 9 - (9 + 1) / 10 * Sone

-- claim_2 is Theorem 3.1(c), third branch, at b = 1, (ell, m) = (5, 1):
-- b = 1 gives j = 0, which lies in {0} u J1^(2) u J3^(2), so S(1, 1) = H(zeta^{-1}).
def claim_2 : Prop := S11 = Hval

end Audit.A8489
