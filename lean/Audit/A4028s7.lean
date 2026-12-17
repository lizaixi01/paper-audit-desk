import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4028s7

-- A4028.claim_7 第二版：照原文 Motivation 中引用的 Ouimet 结论盲写
-- g(t) = ∏Γ(α_i t+1)∏Γ(β_j t+1) / ∏∏Γ(λ_ij t+1) 在 (0,∞) 上对数完全单调
-- 条件：0<α_i,β_j,λ_ij≤1；行和=α_i，列和=β_j；
--       Σα = Σβ = ΣΣλ = ΣΣλ ≤ 1
-- 对数完全单调：(-1)^k (ln g)^(k) ≥ 0（k∈ℕ，t>0）

open Filter MeasureTheory Set Real
open scoped Topology Real BigOperators

noncomputable def oiRatio {m n : ℕ} (α : Fin m → ℝ) (β : Fin n → ℝ)
    (L : Fin m → Fin n → ℝ) (t : ℝ) : ℝ :=
  (∏ i, Gamma (α i * t + 1)) * (∏ j, Gamma (β j * t + 1)) /
    (∏ i, ∏ j, Gamma (L i j * t + 1))

def oiLogCM (f : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → 0 < f t ∧ DifferentiableAt ℝ (fun x => log (f x)) t) ∧
    ∀ (k : ℕ) (t : ℝ), 0 < t →
      DifferentiableAt ℝ (iteratedDeriv (k + 1) (fun x => log (f x))) t ∧
      0 ≤ (-1 : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) (fun x => log (f x)) t

def claim_1 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (α : Fin m → ℝ) (β : Fin n → ℝ)
    (L : Fin m → Fin n → ℝ),
    (∀ i, 0 < α i ∧ α i ≤ 1) → (∀ j, 0 < β j ∧ β j ≤ 1) →
    (∀ i j, 0 < L i j ∧ L i j ≤ 1) →
    (∀ i, ∑ j, L i j = α i) → (∀ j, ∑ i, L i j = β j) →
    (∑ i, α i) = (∑ j, β j) → (∑ j, β j) = ∑ i, ∑ j, L i j →
    (∑ i, ∑ j, L i j) = (∑ j, ∑ i, L i j) → (∑ j, ∑ i, L i j) ≤ 1 →
    oiLogCM (oiRatio α β L)

end Audit.A4028s7
