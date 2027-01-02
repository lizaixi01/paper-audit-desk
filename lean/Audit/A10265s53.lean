import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s53

noncomputable def printedEnergy (m : ℕ) (tau s : ℝ) (a : Fin m → ℝ) : ℝ :=
  (1 / (2 * tau)) * (s - ∏ k : Fin m, a k)

noncomputable def segProd {N : ℕ → ℕ}
    (W : ∀ l : ℕ, Matrix (Fin (N (l + 1))) (Fin (N l)) ℝ) :
    ∀ (a d : ℕ), Matrix (Fin (N (a + d))) (Fin (N a)) ℝ
  | _, 0 => 1
  | a, d + 1 => W (a + d) * segProd W a d

noncomputable def prodMat {N : ℕ → ℕ}
    (W : ∀ l : ℕ, Matrix (Fin (N (l + 1))) (Fin (N l)) ℝ)
    (a b : ℕ) (hab : a ≤ b + 1) :
    Matrix (Fin (N (b + 1))) (Fin (N a)) ℝ :=
  (segProd W a (b + 1 - a)).reindex
    (Equiv.cast (congrArg (fun k => Fin (N k)) (Nat.add_sub_of_le hab))) (Equiv.refl _)

def claim_1 : Prop :=
  ∀ (N_l : ℕ) (hNl : 2 ≤ N_l) (N : ℕ → ℕ) (tau : ℝ)
    (R : ∀ l : ℕ, Matrix (Fin (N l)) (Fin (N l)) ℝ)
    (D : ∀ l : ℕ, Matrix (Fin (N (l + 1))) (Fin (N l)) ℝ)
    (sVec : ℕ → ℝ)
    (W : ℝ → ∀ l : ℕ, Matrix (Fin (N (l + 1))) (Fin (N l)) ℝ)
    (alpha : ℕ),
    0 < tau →
    (∀ l < N_l, (R l).transpose * R l = 1 ∧ R l * (R l).transpose = 1) →
    (∀ l < N_l - 1, ∀ i : Fin (N (l + 1)), ∀ j : Fin (N l), (i : ℕ) ≠ (j : ℕ) → D l i j = 0) →
    (∀ k, 0 ≤ sVec k) →
    let S31 : Matrix (Fin (N (N_l - 1))) (Fin (N 0)) ℝ :=
      Matrix.of (fun i j => if (i : ℕ) = (j : ℕ) then sVec i else 0)
    let Sigma31 := R (N_l - 1) * S31 * (R 0).transpose
    (∀ l < N_l - 1, (R (l + 1)).transpose * W 0 l * R l = D l) →
    (∀ t : ℝ, ∀ (l : ℕ) (hl : l < N_l - 1),
      let topM : Matrix (Fin (N (N_l - 1))) (Fin (N (l + 1))) ℝ :=
        (prodMat (W t) (l + 1) (N_l - 2) (by omega)).reindex
          (Equiv.cast (congrArg (fun k => Fin (N k)) (by omega))) (Equiv.refl _)
      let fullM : Matrix (Fin (N (N_l - 1))) (Fin (N 0)) ℝ :=
        (prodMat (W t) 0 (N_l - 2) (Nat.zero_le _)).reindex
          (Equiv.cast (congrArg (fun k => Fin (N k)) (by omega))) (Equiv.refl _)
      let botM : Matrix (Fin (N l)) (Fin (N 0)) ℝ :=
        if hl0 : l = 0 then
          (1 : Matrix (Fin (N 0)) (Fin (N 0)) ℝ).reindex
            (Equiv.cast (congrArg (fun k => Fin (N k)) hl0.symm)) (Equiv.refl _)
        else
          (prodMat (W t) 0 (l - 1) (Nat.zero_le _)).reindex
            (Equiv.cast (congrArg (fun k => Fin (N k)) (by omega))) (Equiv.refl _)
      let rhs : Matrix (Fin (N (l + 1))) (Fin (N l)) ℝ :=
        (1 / tau) • (topM.transpose * (Sigma31 - fullM) * botM.transpose)
      ∀ i j, HasDerivAt (fun t' => W t' l i j) (rhs i j) t) →
    ∀ halpha : (∀ l < N_l, alpha < N l),
    let a : ℝ → Fin (N_l - 1) → ℝ := fun t k =>
      ((R ((k : ℕ) + 1)).transpose * W t (k : ℕ) * R (k : ℕ))
        ⟨alpha, halpha ((k : ℕ) + 1) (by omega)⟩ ⟨alpha, halpha (k : ℕ) (by omega)⟩
    ∀ t : ℝ, ∀ i : Fin (N_l - 1),
      HasDerivAt (fun t' => a t' i)
        (-fderiv ℝ (printedEnergy (N_l - 1) tau (sVec alpha)) (a t) (Pi.single i 1)) t

end Audit.A10265s53
