import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s23

noncomputable def segProd {N : ℕ → ℕ}
    (W : ∀ l : ℕ, Matrix (Fin (N (l + 1))) (Fin (N l)) ℝ) :
    ∀ (a d : ℕ), Matrix (Fin (N (a + d))) (Fin (N a)) ℝ
  | _, 0 => 1
  | a, d + 1 => W (a + d) * segProd W a d

noncomputable def prodMat {N : ℕ → ℕ}
    (W : ∀ l : ℕ, Matrix (Fin (N (l + 1))) (Fin (N l)) ℝ)
    (a b : ℕ) (hab : a ≤ b + 1) :
    Matrix (Fin (N (b + 1))) (Fin (N a)) ℝ :=
  (segProd W a (b + 1 - a)).reindex (Equiv.cast (congrArg (fun k => Fin (N k)) (Nat.add_sub_of_le hab))) (Equiv.refl _)

noncomputable def multilayerLoss {N : ℕ → ℕ} (N_l : ℕ) (hNl : 2 ≤ N_l)
    {P : ℕ} (x : Fin P → Fin (N 0) → ℝ) (y : Fin P → Fin (N (N_l - 1)) → ℝ)
    (W : ∀ l : ℕ, Matrix (Fin (N (l + 1))) (Fin (N l)) ℝ) : ℝ :=
  let full := prodMat W 0 (N_l - 2) (Nat.zero_le _)
  let fullCast : Matrix (Fin (N (N_l - 1))) (Fin (N 0)) ℝ :=
    full.reindex (Equiv.cast (congrArg (fun k => Fin (N k)) (by omega))) (Equiv.refl _)
  (1 / 2 : ℝ) * ∑ mu : Fin P, ∑ j : Fin (N (N_l - 1)),
    (y mu j - (fullCast.mulVec (x mu)) j) ^ 2

def claim_1 : Prop :=
  ∀ (N_l : ℕ) (hNl : 2 ≤ N_l) (N : ℕ → ℕ) (P : ℕ) (tau : ℝ)
    (x : Fin P → Fin (N 0) → ℝ) (y : Fin P → Fin (N (N_l - 1)) → ℝ),
    0 < tau →
    let Sigma11 : Matrix (Fin (N 0)) (Fin (N 0)) ℝ :=
      ∑ mu : Fin P, Matrix.of (fun i j => x mu i * x mu j)
    let Sigma31 : Matrix (Fin (N (N_l - 1))) (Fin (N 0)) ℝ :=
      ∑ mu : Fin P, Matrix.of (fun i j => y mu i * x mu j)
    ∀ (W : ∀ l : ℕ, Matrix (Fin (N (l + 1))) (Fin (N l)) ℝ) (l : ℕ) (hl : l < N_l - 1),
      let topM : Matrix (Fin (N (N_l - 1))) (Fin (N (l + 1))) ℝ :=
        (prodMat W (l + 1) (N_l - 2) (by omega)).reindex
          (Equiv.cast (congrArg (fun k => Fin (N k)) (by omega))) (Equiv.refl _)
      let fullM : Matrix (Fin (N (N_l - 1))) (Fin (N 0)) ℝ :=
        (prodMat W 0 (N_l - 2) (Nat.zero_le _)).reindex
          (Equiv.cast (congrArg (fun k => Fin (N k)) (by omega))) (Equiv.refl _)
      let botM : Matrix (Fin (N l)) (Fin (N 0)) ℝ :=
        if hl0 : l = 0 then
          (1 : Matrix (Fin (N 0)) (Fin (N 0)) ℝ).reindex
            (Equiv.cast (congrArg (fun k => Fin (N k)) hl0.symm)) (Equiv.refl _)
        else
          (prodMat W 0 (l - 1) (Nat.zero_le _)).reindex
            (Equiv.cast (congrArg (fun k => Fin (N k)) (by omega))) (Equiv.refl _)
      let rhs : Matrix (Fin (N (l + 1))) (Fin (N l)) ℝ :=
        topM.transpose * (Sigma31 - fullM * Sigma11) * botM.transpose
      ∀ (alpha : Fin (N (l + 1))) (beta : Fin (N l)),
        -fderiv ℝ (fun M => multilayerLoss N_l hNl x y (Function.update W l M)) (W l)
          (Matrix.single alpha beta 1) = rhs alpha beta

end Audit.A10265s23
