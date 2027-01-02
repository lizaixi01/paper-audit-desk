import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11510

open Matrix

-- arXiv:1903.06842v3, Theorem 2.  The t-th column is the measurement
-- at time t.  X1 uses the same experiment shifted by one sample.
def ctlColumns {r : ℕ} (T : ℕ) (d : ℕ → Fin r → ℝ) : Matrix (Fin r) (Fin T) ℝ :=
  Matrix.of fun i t => d t.val i

-- [REPAIR] SAFE_GENERALIZATION: We use the stated rank condition (6)
-- directly. Excitation and the length bound used to obtain that rank
-- are not needed again. Controllability and observability may be dropped
-- since only (1a) enters (11)-(13). Zero-size matrices are allowed as well.
-- The measured trajectory and the new closed-loop trajectory are distinct.
def claim_1 : Prop :=
  ∀ (n m T : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (xd : ℕ → Fin n → ℝ) (ud : ℕ → Fin m → ℝ),
    (∀ t : Fin T, xd (t.val + 1) = A *ᵥ xd t.val + B *ᵥ ud t.val) →
    let U := ctlColumns T ud
    let X0 := ctlColumns T xd
    let X1 := ctlColumns T (fun k => xd (k + 1))
    (fromRows U X0).rank = n + m →
    ∀ K : Matrix (Fin m) (Fin n) ℝ,
      (∃ G : Matrix (Fin T) (Fin n) ℝ,
        fromRows U X0 * G = fromRows K (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
      ∀ G : Matrix (Fin T) (Fin n) ℝ,
        fromRows U X0 * G = fromRows K (1 : Matrix (Fin n) (Fin n) ℝ) →
        X1 * G = A + B * K ∧ U * G = K ∧
        ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
          ((∀ k, x (k+1) = A *ᵥ x k + B *ᵥ u k) ∧ (∀ k, u k = K *ᵥ x k)) ↔
          ((∀ k, x (k+1) = (X1 * G) *ᵥ x k) ∧ (∀ k, u k = (U * G) *ᵥ x k))

-- Derive the measured matrix equation from each observed transition.
theorem ctlMeasured {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (xd : ℕ → Fin n → ℝ) (ud : ℕ → Fin m → ℝ)
    (h : ∀ t : Fin T, xd (t.val + 1) = A *ᵥ xd t.val + B *ᵥ ud t.val) :
    ctlColumns T (fun k => xd (k+1)) = A * ctlColumns T xd + B * ctlColumns T ud := by
  ext i t
  exact congrFun (h t) i

theorem prove_claim_1 : claim_1 := by
  intro n m T A B xd ud h U X0 X1 hr K
  have hx : X1 = A * X0 + B * U := ctlMeasured A B xd ud h
  constructor
  · have hs : Function.Surjective (fromRows U X0).mulVec := by
      rw [mulVec_surjective_iff_rank_eq_card, hr, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, Nat.add_comm]
    obtain ⟨R, hR⟩ := mulVec_surjective_iff_exists_right_inverse.mp hs
    let W : Matrix (Fin m ⊕ Fin n) (Fin n) ℝ := fromRows K 1
    exact ⟨R * W, (Matrix.mul_assoc (fromRows U X0) R W).symm.trans
      ((congrArg (fun P : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ => P * W) hR).trans (Matrix.one_mul W))⟩
  · intro G hG
    rw [fromRows_mul, fromRows_ext_iff] at hG
    obtain ⟨hu, h0⟩ := hG
    have hm : X1 * G = A + B * K := by
      rw [hx, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h0, hu, Matrix.mul_one]
    refine ⟨hm, hu, ?_⟩
    intro x u
    rw [hm, hu]
    constructor
    · rintro ⟨hs, hk⟩
      refine ⟨fun k => ?_, hk⟩
      rw [hs, hk, add_mulVec, mulVec_mulVec]
    · rintro ⟨hs, hk⟩
      refine ⟨fun k => ?_, hk⟩
      rw [hs, hk, add_mulVec, mulVec_mulVec]

end Audit.A11510
