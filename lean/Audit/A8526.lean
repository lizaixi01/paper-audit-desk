import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8526

open scoped BigOperators

-- trTab lists Tr(xi^j) in F_3 for j = 0, ..., 9, at (ell, m) = (5, 1).
-- Paper Lemma 2.4 gives 4, 1, -1, 1, -1, -4, -1, 1, -1, 1; reduced mod 3.
-- The table was checked against direct enumeration in F_81 (see REPORT.md).
def trTab : Fin 10 → ZMod 3 := ![1, 1, 2, 1, 2, 2, 2, 1, 2, 1]

-- dCard counts the indices i with Tr(xi^i) = 0; it is 0.
def dCard : ℕ := (Finset.univ.filter (fun i : Fin 10 => trTab i = 0)).card

-- codeLen is the length n of C_{0,0} at (ell, m) = (5, 1): each value xi^i is
-- attained by exactly 8 elements x in F_81^* under x -> x^8, so n = 8 * dCard.
def codeLen : ℕ := 8 * dCard

-- claim_1 is Theorem 5.1 at (ell, m) = (5, 1), alpha = beta = 0: the dual code
-- is an [n, n - (ell - 1) ell^{m-1}, 2] = [0, -4, 2] code, i.e. there is a
-- subspace of (Fin n -> ZMod 3) of dimension n - 4 (as an integer) containing
-- a codeword of weight 2.
def claim_1 : Prop :=
  ∃ V : Submodule (ZMod 3) (Fin codeLen → ZMod 3),
    (Module.finrank (ZMod 3) V : ℤ) = (codeLen : ℤ) - 4 ∧
    ∃ v ∈ V, v ≠ 0 ∧ (Finset.univ.filter (fun i => v i ≠ 0)).card = 2

-- hDigit m t is the t-th base-3 digit of m.
def hDigit (m t : ℕ) : ℕ := (m / 3 ^ t) % 3

-- hEntry is the (i, j) entry of the 6 by 104 parity check matrix H over F_3
-- used for Corollary 5.3 at (ell, m) = (7, 1), alpha = beta = 0. Columns
-- 0, ..., 5 are the standard basis vectors; column j >= 6 is (1, base-3
-- digits of j - 5). All 104 columns are nonzero and pairwise
-- non-proportional, and H has rank 6, so its kernel is a [104, 98, 3] code.
def hEntry (i : Fin 6) (j : Fin 104) : ZMod 3 :=
  if j.val < 6 then (if i.val = j.val then 1 else 0)
  else if i.val = 0 then 1
  else (hDigit (j.val - 5) (i.val - 1) : ZMod 3)

-- hMat is the 6 by 104 parity check matrix H.
def hMat : Matrix (Fin 6) (Fin 104) (ZMod 3) := Matrix.of hEntry

-- claim_2 is Corollary 5.3 at (ell, m) = (7, 1), alpha = beta = 0: the dual
-- code is [104, 98, 2] and optimal (Definition 5.2), so no [104, 98, 3] code
-- exists, i.e. no 6 by 104 parity check matrix over F_3 of rank 6 with
-- pairwise non-proportional nonzero columns exists.
def claim_2 : Prop :=
  ¬ ∃ H : Matrix (Fin 6) (Fin 104) (ZMod 3),
    (∀ i j : Fin 104, i ≠ j → ∀ a : ZMod 3, H.col j ≠ a • H.col i) ∧
    Function.Surjective H.toLin'

end Audit.A8526
