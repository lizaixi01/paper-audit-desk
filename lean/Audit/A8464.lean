import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8464

-- Evaluation points: every element of F7, in order
def alphaVec : Fin 7 → ZMod 7 := fun i => (i.val : ZMod 7)

-- u_i as written in the paper: product over j != i of (alpha_i - alpha_j) inverse
def uVec : Fin 7 → ZMod 7 :=
  fun i => ∏ j ∈ Finset.univ.erase i, (alphaVec i - alphaVec j)⁻¹

-- t-th complete symmetric polynomial in alpha, paper Definition 2.3:
-- sum over exponent vectors of total degree t of the product of alpha_i ^ e_i
def csymm (t : ℕ) : ZMod 7 :=
  ∑ e ∈ Finset.filter (fun e => ∑ i, e i = t)
      (Fintype.piFinset fun _ : Fin 7 => Finset.range (t + 1)),
    ∏ i, (alphaVec i) ^ (e i)

-- Twist parameter eta_0 = 1, nonzero in F7
def eta0 : ZMod 7 := 1

-- Theta_2 from Theorem 3.1: eta_0 * S_{k+2-n+1} * (1 + eta_0 * S_1) inverse,
-- with k = 4 and n = 7, so S_0 * (1 + S_1) inverse
def theta2 : ZMod 7 := eta0 * csymm 0 * (1 + eta0 * csymm 1)⁻¹

-- Gamma_{2,2} from the proof of Theorem 5.2, Case 1:
-- alpha^4 - Theta_2 alpha^5 + Theta_2^2 alpha^6, read pointwise
def gammaVec : Fin 7 → ZMod 7 :=
  fun i => (alphaVec i) ^ 4 - theta2 * (alphaVec i) ^ 5 + theta2 ^ 2 * (alphaVec i) ^ 6

-- The six vectors the proof of Theorem 5.2 (v4), Case 1, claims are
-- independent over F7, at q = 7, n = 7, k = 4, l = 0, alpha = (0, ..., 6),
-- eta_0 = 1. In order: u^2 * alpha^0, u^2 * alpha^1,
-- u^2 * alpha^2 - Theta_2 alpha^3, u^2 * alpha^3 - Theta_2 alpha^4,
-- u^2 * alpha^3 - Theta_2 alpha^4 (the 2n-2k-2l-3 term, which for l = 0
-- repeats the previous vector), u^2 * Gamma_{2,2} - Theta_2 alpha^5.
-- Schur products are pointwise products here.
def claimVec : Fin 6 → (Fin 7 → ZMod 7) :=
  ![fun i => (uVec i) ^ 2 * (alphaVec i) ^ 0,
    fun i => (uVec i) ^ 2 * (alphaVec i) ^ 1,
    fun i => (uVec i) ^ 2 * (alphaVec i) ^ 2 - theta2 * (alphaVec i) ^ 3,
    fun i => (uVec i) ^ 2 * (alphaVec i) ^ 3 - theta2 * (alphaVec i) ^ 4,
    fun i => (uVec i) ^ 2 * (alphaVec i) ^ 3 - theta2 * (alphaVec i) ^ 4,
    fun i => (uVec i) ^ 2 * gammaVec i - theta2 * (alphaVec i) ^ 5]

-- Theorem 5.2 (Proof), Case 1, as printed: the six listed vectors are
-- linearly independent over F7.
def claim_1 : Prop := LinearIndependent (ZMod 7) claimVec

end Audit.A8464
