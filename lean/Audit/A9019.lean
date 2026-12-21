import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9019

noncomputable def auditDet (d p : ℕ) [NeZero p] (A : Finset (ZMod p)) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun M : Matrix (Fin d) (Fin d) (ZMod p) => ∀ i j, M i j ∈ A)).image (fun M => M.det)).card

def auditSumImage {p : ℕ} (a b : Finset (ZMod p)) : Finset (ZMod p) :=
  (a ×ˢ b).image (fun q => q.1 + q.2)

def auditProductImage {p : ℕ} (a b : Finset (ZMod p)) : Finset (ZMod p) :=
  (a ×ˢ b).image (fun q => q.1 * q.2)

def auditSumPow {p : ℕ} (A : Finset (ZMod p)) : ℕ → Finset (ZMod p)
  | 0 => {0}
  | d + 1 => auditSumImage (auditSumPow A d) A

def auditProductPow {p : ℕ} (A : Finset (ZMod p)) : ℕ → Finset (ZMod p)
  | 0 => {1}
  | d + 1 => auditProductImage (auditProductPow A d) A

noncomputable def claim_1 : Prop :=
  ∀ d : ℕ, Odd d → 3 ≤ d →
    ∃ scale : ℝ, 0 < scale ∧
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → 2 < p →
        ∀ A : Finset (ZMod p),
          scale * min (Real.sqrt (auditDet (d - 1) p A : ℝ) * (A.card : ℝ)) (p : ℝ) ≤
            (auditDet d p A : ℝ)

noncomputable def claim_2 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ scale : ℝ, 0 < scale ∧
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → 2 < p →
        ∀ A : Finset (ZMod p), A.card ^ 2 ≤ p →
          scale * Real.rpow (A.card : ℝ) ((8 : ℝ) / 3 - (2 : ℝ) / 3 * (2 / 5 : ℝ) ^ (d - 1)) ≤
            ((auditProductPow A d).card : ℝ) * ((auditSumPow A d).card : ℝ)

end Audit.A9019
