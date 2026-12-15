import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3908s11

noncomputable def paperB (N p : ℕ) (k : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  fun i j =>
    if i = j ∧ ((i.val + 1 = (k - 1) * p + 1) ∨ (i.val + 1 = k * p + 1)) then 1
    else if i = j ∧ ((k - 1) * p + 1 < i.val + 1) ∧ (i.val + 1 < k * p + 1) then 2
    else if (if i.val ≤ j.val then j.val - i.val else i.val - j.val) = 1 ∧
        ((k - 1) * p + 1 ≤ i.val + 1) ∧ (i.val + 1 ≤ k * p + 1) ∧
        ((k - 1) * p + 1 ≤ j.val + 1) ∧ (j.val + 1 ≤ k * p + 1) then -1
    else 0

noncomputable def paperE (n a b : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val + 1 = a ∧ j.val + 1 = b then 1 else 0

noncomputable def paperA (N p : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  fun i j =>
    if i = j then 2
    else if (if i.val ≤ j.val then j.val - i.val else i.val - j.val) = 1 then -1
    else 0

noncomputable def paperAk (N p : ℕ) (k : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  if k = 1 then paperB N p 1 + paperE (N * p + 1) 1 1
  else if k = N then paperB N p N + paperE (N * p + 1) (N * p + 1) (N * p + 1)
  else paperB N p k

noncomputable def paperb (N p : ℕ) : Fin (N * p + 1) → ℝ :=
  fun i => if i.val + 1 = 1 then 1 else 0

noncomputable def paperbk (N p : ℕ) (k : ℕ) : Fin (N * p + 1) → ℝ :=
  if k = 1 then paperb N p else 0

noncomputable def paperF (N p : ℕ) (μ : ℝ) (w : Fin (N * p + 1) → ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * (∑ i, w i * (paperA N p).mulVec w i - 2 * ∑ i, paperb N p i * w i)
    + μ / 2 * ∑ i, w i ^ 2

noncomputable def paperL2 (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  ‖(WithLp.equiv 2 (Fin n → ℝ)).symm v‖

noncomputable def paperwstar (N p : ℕ) : Fin (N * p + 1) → ℝ :=
  fun i => 1 - ((i.val : ℝ) + 1) / ((N : ℝ) * (p : ℝ) + 2)

noncomputable def paperwtilde (N p : ℕ) : Fin (N * p + 1) → ℝ :=
  fun i => if i.val + 1 ≤ p + 1 then 1 else 0

noncomputable def paperMask (N p : ℕ) : Matrix (Fin (N * p + 1)) (Fin (N * p + 1)) ℝ :=
  fun i j => if i.val + 1 ≤ p + 1 ∧ j.val + 1 ≤ p + 1 then paperAk N p 1 i j else 0

def claim_1 : Prop :=
  ∀ (N p : ℕ), 1 < p → 1 < N → ∀ (μ : ℝ), 0 < μ →
    (∀ k : ℕ, 1 ≤ k → k ≤ N →
      (paperAk N p k).PosSemidef ∧
      ∀ v : Fin (N * p + 1) → ℝ, paperL2 _ ((paperAk N p k).mulVec v) ≤ 4 * paperL2 _ v) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ N - 1 → (paperAk N p k).rank = p) ∧
    (paperAk N p 1).rank = p + 1 ∧ (paperAk N p N).rank = p + 1 ∧
    (∃ X : ∀ k : Fin N,
        Matrix (Fin (paperAk N p (k.val + 1)).rank) (Fin (N * p + 1)) ℝ,
      (∀ k : Fin N, paperAk N p (k.val + 1) = Matrix.transpose (X k) * X k) ∧
      (∀ (k : Fin N) (i : Fin (paperAk N p (k.val + 1)).rank) (j : Fin (N * p + 1)),
        X k i j ≠ 0 → k.val * p + 1 ≤ j.val + 1 ∧ j.val + 1 ≤ (k.val + 1) * p + 1) ∧
      paperA N p = ∑ k : Fin N, paperAk N p (k.val + 1) ∧
      (∃ Xbig : Matrix (Fin (N * p + 2)) (Fin (N * p + 1)) ℝ,
        paperA N p = Matrix.transpose Xbig * Xbig ∧
        (∀ (k : Fin N) (i : Fin (paperAk N p (k.val + 1)).rank) (m : Fin (N * p + 2)),
          m.val = (∑ l ∈ Finset.univ.filter (fun l : Fin N => l.val < k.val),
            (paperAk N p (l.val + 1)).rank) + i.val → Xbig m = X k i) ∧
        (∀ m : Fin (N * p + 2),
          ∃ (k : Fin N) (i : Fin (paperAk N p (k.val + 1)).rank),
            m.val = (∑ l ∈ Finset.univ.filter (fun l : Fin N => l.val < k.val),
              (paperAk N p (l.val + 1)).rank) + i.val))) ∧
    (paperwstar N p = (paperA N p)⁻¹.mulVec (paperb N p) ∧
      IsMinOn (paperF N p μ) Set.univ (paperwstar N p) ∧
      (∀ i : Fin (N * p + 1), paperwstar N p i = 1 - ((i.val : ℝ) + 1) / ((N : ℝ) * (p : ℝ) + 2)) ∧
      paperAk N p 1 = Matrix.transpose (paperMask N p) * paperMask N p ∧
      (paperAk N p 1).mulVec (paperwtilde N p) = paperbk N p 1)

end Audit.A3908s11
