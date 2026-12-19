import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8466

open scoped BigOperators

-- zetaC is the primitive cube root of unity used in the paper, denoted zeta.
noncomputable def zetaC : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

-- trTab lists Tr(xi^j) in F_3 for j = 0, ..., 9, at (ell, m) = (5, 1).
-- Paper Lemma 2.4 gives 4, 1, -1, 1, -1, -4, -1, 1, -1, 1; reduced mod 3.
def trTab : Fin 10 → ZMod 3 := ![1, 1, 2, 1, 2, 2, 2, 1, 2, 1]

-- trTab2 lists Tr(2 xi^j) = 2 Tr(xi^j) in F_3 for j = 0, ..., 9.
def trTab2 : Fin 10 → ZMod 3 := ![2, 2, 1, 2, 1, 1, 1, 2, 1, 2]

-- chiPow t is zeta^t, the value of the canonical additive character
-- on an element of trace t.
noncomputable def chiPow (t : ZMod 3) : ℂ := zetaC ^ t.val

-- Sone is S(1) = sum_{i=0}^{9} chi(xi^i), paper (2.1), at (ell, m) = (5, 1).
noncomputable def Sone : ℂ := ∑ i : Fin 10, chiPow (trTab i)

-- Stwo is S(2) = sum_{i=0}^{9} chi(2 xi^i), paper (2.1), at (ell, m) = (5, 1).
noncomputable def Stwo : ℂ := ∑ i : Fin 10, chiPow (trTab2 i)

-- wAlphaZero a is w(a, 0) from paper (3.12), with S(a, 0) = 8 S(a) by (2.2),
-- since (q - 1) / (2 ell^m) = 80 / 10 = 8 at (ell, m) = (5, 1), q = 81.
-- The exponents are zeta^(-a) = zeta^(2 a.val) and zeta^a = zeta^(a.val).
noncomputable def wAlphaZero (a : ZMod 3) : ℂ :=
  zetaC ^ (2 * a.val) * (8 * Sone) + zetaC ^ a.val * (8 * Stwo)

-- claim_1 is Corollary 3.2(b), case alpha != 0 and beta = 0, at (ell, m) = (5, 1):
-- w(alpha, 0) = (-2 ell^{m-1} - 3)(q - 1) / (2 ell^{m-1}) = -200.
def claim_1 : Prop := ∀ a : ZMod 3, a ≠ 0 → wAlphaZero a = -200

end Audit.A8466
