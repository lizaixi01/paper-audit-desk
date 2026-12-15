import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3908s11

noncomputable def A_global (N p : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  fun i j => if i = j then 2 else if (i.val + 1 = j.val ∨ j.val + 1 = i.val) then (-1) else 0

noncomputable def B_block (N p k : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  fun i j =>
    let lo := (k - 1) * p
    let hi := k * p
    if lo ≤ i.val ∧ i.val ≤ hi ∧ lo ≤ j.val ∧ j.val ≤ hi then
      if i = j then if i.val = lo ∨ i.val = hi then 1 else 2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then (-1) else 0
    else 0

noncomputable def E_entry (m : ℕ) (i j : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun r c => if r.val = i ∧ c.val = j then 1 else 0

noncomputable def A_k (N p k : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  if k = 1 then B_block N p 1 + E_entry (N * p + 1) 0 0
  else if k = N then B_block N p N + E_entry (N * p + 1) (N * p) (N * p)
  else B_block N p k

noncomputable def b_k (N p k : ℕ) : Fin (N * p + 1) → ℝ :=
  fun i => if k = 1 ∧ i.val = 0 then 1 else 0

noncomputable def b_global (N p : ℕ) : Fin (N * p + 1) → ℝ :=
  fun i => if i.val = 0 then 1 else 0

noncomputable def w_star (N p : ℕ) : Fin (N * p + 1) → ℝ :=
  fun i => 1 - (i.val + 1 : ℝ) / (N * p + 2 : ℝ)

noncomputable def w_tilde (N p : ℕ) : Fin (N * p + 1) → ℝ :=
  fun i => if i.val ≤ p then 1 else 0

def row_support_in_block (N p k : ℕ) (x : Fin (N * p + 1) → ℝ) : Prop :=
  ∀ i : Fin (N * p + 1), x i ≠ 0 → (k - 1) * p ≤ i.val ∧ i.val ≤ k * p

def claim_1 : Prop :=
  ∀ (N p : ℕ), p > 1 → N > 1 →
  let A := A_global N p
  let b := b_global N p
  let ws := w_star N p
  let wt := w_tilde N p
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    Matrix.PosSemidef (A_k N p k) ∧
    ∀ v : Fin (N * p + 1) → ℝ, ‖(A_k N p k).mulVec v‖ ≤ 4 * ‖v‖) ∧
  (∀ k : ℕ, 2 ≤ k → k ≤ N - 1 → (A_k N p k).rank = p) ∧
  (A_k N p 1).rank = p + 1 ∧ (A_k N p N).rank = p + 1 ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ N →
    ∃ (Xk : Matrix (Fin (A_k N p k).rank) (Fin (N * p + 1)) ℝ),
      Xk.transpose * Xk = A_k N p k ∧
      ∀ j, row_support_in_block N p k (Xk j)) ∧
  (∃ (X : Matrix (Fin (N * p + 2)) (Fin (N * p + 1)) ℝ),
    A = X.transpose * X) ∧
  (A.mulVec ws = b) ∧
  (∀ i : Fin (N * p + 1), ws i = 1 - (i.val + 1 : ℝ) / (N * p + 2 : ℝ)) ∧
  (A_k N p 1).mulVec wt = b_k N p 1

end Audit.A3908s11
