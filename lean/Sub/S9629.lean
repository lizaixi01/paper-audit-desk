import Mathlib
import Audit.A9079

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9629

open Audit.A9079
open scoped BigOperators

-- A9079 = arXiv 2006.04779（保守 Q 学习）。claim_3 是 Theorem 3.1（Equation 1 逐点下界）。
-- 反例：2 状态（s=0、s=1）、2 动作（a=0、a=1）、单结果 ω。MDP 与已证伪的 claim_2 反例同构。
-- MDP：任何 (s,a) 都以概率 1 跳到 s=1；奖励 r(s,a) = 1 若 s=1 否则 0。
-- 目标策略 wPi 确定性选 a=0；行为策略 wBeta 处处均匀。
-- 计数：s=0 每动作 4 次（StateCount=8，已访问），s=1 计数为 0（未访问）。
-- 参数 gamma=1/2，C=1，Rmax=1，bigVal=4，delta=1/2，prob=1，Good=True。
-- 关键新设置：惩罚分布 wMu = delta(a1)，即 mu(s,a) = 1 当 a=1 否则 0。
-- 逼近算子 wBhat f = Bellman f + D，D(1,0)=8、其余 0（Good 界内在 s=1 允许
-- C*Rmax/(1-gamma)*bigVal = 8，恰好取等）。
-- 带惩罚不动点族（对每个 alpha>=0）：QhatOf alpha 满足
--   QhatOf alpha = Bhat(QhatOf alpha) - alpha*(mu/beta)   （注意 Equation 1 无 -1 项）
-- 其解为 (s=0)=(9, 9-2*alpha)、(s=1)=(18, 10-2*alpha)，与 alpha 的关系只出现在
-- mu>0 的动作 a=1 上；在 pi 关心的 (·,a0) 上 mu=0，惩罚恒为 0。
-- 第二合取支断言：存在 alpha0，对一切 alpha>=alpha0，已访问状态上
-- QhatOf alpha s a <= Q s a（逐点下界）。
-- 反例破坏：未访问状态 s=1 的 Bellman 误差 8 经不动点回传，使
-- QhatOf alpha(0,0) = 9 > Q(0,0) = 1，且与 alpha 无关（mu(0,0)=0 惩罚为零），
-- 任意大的 alpha 都救不回来。根源是形式化（和论文原文一样）没有
-- supp(pi) 包含于 supp(mu) 的假设：惩罚分布 mu 可以完全避开目标策略 pi 的支撑，
-- 于是 Theorem 3.1 的充分大 alpha 条件永远无法成立。故 claim_3 为假。

def wProb : Fin 1 → ℝ := fun _ => 1

def wGood : Fin 1 → Prop := fun _ => True

def wReward : Fin 2 → Fin 2 → ℝ := fun s _ => if (s : ℕ) = 1 then 1 else 0

def wTrans : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ s' => if (s' : ℕ) = 1 then 1 else 0

def wM : MDPStruct (Fin 2) (Fin 2) where
  reward := wReward
  trans := wTrans
  trans_nonneg := by
    intro s a s'
    simp only [wTrans]
    split_ifs <;> norm_num
  trans_sum := by
    intro s a
    simp [wTrans]
    decide

noncomputable def wPi : Fin 2 → Fin 2 → ℝ := fun _ a => if (a : ℕ) = 0 then 1 else 0

noncomputable def wMu : Fin 2 → Fin 2 → ℝ := fun _ a => if (a : ℕ) = 1 then 1 else 0

noncomputable def wBeta : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ _ => 1 / 2

def wCounts : Fin 1 → Fin 2 → Fin 2 → ℕ := fun _ s _ => if (s : ℕ) = 0 then 4 else 0

noncomputable def wQ : Fin 2 → Fin 2 → ℝ := fun s _ => if (s : ℕ) = 0 then 1 else 2

noncomputable def wQhatOf : ℝ → Fin 1 → Fin 2 → Fin 2 → ℝ :=
  fun α _ s a =>
    if (s : ℕ) = 0 then (if (a : ℕ) = 0 then 9 else 9 - α * 2)
    else (if (a : ℕ) = 0 then 18 else 10 - α * 2)

noncomputable def wBhat : Fin 1 → (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ :=
  fun _ f s a => Bellman wM wPi (1 / 2) f s a + (if (s : ℕ) = 1 ∧ (a : ℕ) = 0 then 8 else 0)

theorem solution : ¬ Audit.A9079.claim_3 := by
  intro h
  have hrw : ∀ s a, wM.reward s a = wReward s a := fun _ _ => rfl
  have htw : ∀ s a s', wM.trans s a s' = wTrans s a s' := fun _ _ _ => rfl
  have hH1 : ∀ ω, 0 ≤ wProb ω := by
    intro ω; simp [wProb]
  have hH2 : ∑ ω, wProb ω = 1 := by
    simp [wProb, Fin.sum_univ_one]
  have hH3 : 0 < (1 / 2 : ℝ) := by norm_num
  have hH4 : (1 / 2 : ℝ) < 1 := by norm_num
  have hH5 : 1 - 1 / 2 ≤ EventProb wProb wGood := by
    have hE1 : EventProb wProb wGood = 1 := by
      simp [EventProb, wProb, wGood, Fin.sum_univ_one]
    rw [hE1]; norm_num
  have hH6 : IsPolicyFamily wPi := by
    intro s
    exact ⟨fun a => by fin_cases a <;> simp [wPi] <;> norm_num,
      by simp [wPi, Fin.sum_univ_two]⟩
  have hH7 : IsPolicyFamily wMu := by
    intro s
    refine ⟨fun a => by fin_cases a <;> simp [wMu] <;> norm_num, ?_⟩
    simp [wMu, Fin.sum_univ_two]
    decide
  have hH8 : ∀ ω, IsPolicyFamily (wBeta ω) := by
    intro ω s
    exact ⟨fun a => by simp only [wBeta]; norm_num,
      by simp [wBeta, Fin.sum_univ_two]⟩
  have hH9 : ∀ ω s a, 0 < StateCount (wCounts ω) s →
      wBeta ω s a = (wCounts ω s a : ℝ) / (StateCount (wCounts ω) s : ℝ) := by
    intro ω s a hs
    fin_cases s
    · norm_num [wBeta, wCounts, StateCount, Fin.sum_univ_two]
    · simp [wCounts, StateCount, Fin.sum_univ_two] at hs
  have hH10 : ∀ ω s a, 0 < wMu s a → 0 < wBeta ω s a := by
    intro ω s a _
    simp only [wBeta]; norm_num
  have hH11 : 0 < (1 / 2 : ℝ) := by norm_num
  have hH12 : (1 / 2 : ℝ) < 1 := by norm_num
  have hH13 : 0 ≤ (1 : ℝ) := by norm_num
  have hH14 : 0 ≤ (1 : ℝ) := by norm_num
  have hH15 : ∀ s a, |wM.reward s a| ≤ (1 : ℝ) := by
    intro s a
    fin_cases s <;> fin_cases a <;> simp [hrw, wReward] <;> norm_num
  have hH16 : 2 * 1 / (1 - 1 / 2) ≤ (4 : ℝ) := by norm_num
  have hH17 : ∀ s a, wQ s a = Bellman wM wPi (1 / 2) wQ s a := by
    intro s a
    fin_cases s <;> fin_cases a <;>
      simp [wQ, Bellman, PolicyExp, hrw, htw, wReward, wTrans, wPi, Fin.sum_univ_two] <;>
      norm_num
  have hH18 : ∀ α : ℝ, 0 ≤ α → ∀ ω s a,
      wQhatOf α ω s a = wBhat ω (wQhatOf α ω) s a - α * (wMu s a / wBeta ω s a) := by
    intro α _ ω s a
    fin_cases s <;> fin_cases a <;>
      simp [wQhatOf, wBhat, wBeta, wMu, wPi, Bellman, PolicyExp, hrw, htw, wReward, wTrans,
        Fin.sum_univ_two] <;>
      norm_num <;> ring
  have hH19 : ∀ ω, wGood ω → ∀ α : ℝ, 0 ≤ α → ∀ s a,
      |wBhat ω (wQhatOf α ω) s a - Bellman wM wPi (1 / 2) (wQhatOf α ω) s a| ≤
        1 * 1 / (1 - 1 / 2) * InvSqrtCountSA (wCounts ω) 4 (s, a) := by
    intro ω _ α _ s a
    fin_cases s <;> fin_cases a <;>
      simp [wQhatOf, wBhat, wPi, Bellman, PolicyExp, hrw, htw, wReward, wTrans,
        InvSqrtCountSA, wCounts, Fin.sum_univ_two] <;>
      norm_num
  obtain ⟨_, conj2, _⟩ :=
    h (Fin 1) (Fin 2) (Fin 2) wProb (1 / 2) wGood wM wPi wMu wBeta (1 / 2) 1 1 4
      wCounts wBhat wQ wQhatOf
      hH1 hH2 hH3 hH4 hH5 hH6 hH7 hH8 hH9 hH10 hH11 hH12 hH13 hH14 hH15 hH16 hH17 hH18 hH19
  obtain ⟨α₀, _, hAll⟩ := conj2
  have hP := hAll α₀ (le_refl α₀)
  have h0 : 0 < StateCount (wCounts 0) 0 := by
    simp [wCounts, StateCount, Fin.sum_univ_two] <;> norm_num
  have hE : ¬ (∀ s a, 0 < StateCount (wCounts 0) s → wQhatOf α₀ 0 s a ≤ wQ s a) := by
    intro hAll2
    have hbad := hAll2 0 0 h0
    simp only [wQhatOf, wQ] at hbad
    norm_num at hbad
  simp only [EventProb, Fin.sum_univ_one, wProb] at hP
  rw [if_neg hE] at hP
  norm_num at hP

end Sub.S9629
