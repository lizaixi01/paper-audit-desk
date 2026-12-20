import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8637

-- innerR, aFinset, gegen 均复制自仓库 lean/Audit/A2606.lean 的同名定义
def innerR {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

noncomputable def aFinset {n : ℕ} (X : Finset (Fin n → ℝ)) : Finset ℝ :=
  ((X ×ˢ X).filter (fun p => p.1 ≠ p.2)).image (fun p => innerR p.1 p.2)

noncomputable def gegen (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => ((2 * (k : ℝ) + (n : ℝ)) * x * gegen n (k + 1) x
      - ((k : ℝ) + 1) * gegen n k x) / ((k : ℝ) + (n : ℝ) - 1)

-- Lemma 4.2 修正版：原文 max 读作有界假设下的上确界，补 n 不小于 2
def claim_1 : Prop :=
  ∀ (n s pL : ℕ) (X : Finset (Fin n → ℝ)) (d : Fin s → ℝ),
    2 ≤ n → 1 ≤ pL → (∀ x ∈ X, ∑ i, (x i) ^ 2 = 1) →
    (aFinset X).card = s → aFinset X = Finset.univ.image d →
    BddAbove {y : ℝ | ∃ a : Fin s → ℝ, (∀ j, 0 ≤ a j) ∧
      (∀ kk : Fin pL, -1 ≤ ∑ i, a i * gegen n (kk.val + 1) (d i)) ∧ y = 1 + ∑ j, a j} →
    (X.card : ℝ) ≤ sSup {y : ℝ | ∃ a : Fin s → ℝ, (∀ j, 0 ≤ a j) ∧
      (∀ kk : Fin pL, -1 ≤ ∑ i, a i * gegen n (kk.val + 1) (d i)) ∧ y = 1 + ∑ j, a j}

end Audit.A8637
