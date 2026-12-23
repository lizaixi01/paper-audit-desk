import Mathlib
import Audit.A9079

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9537

open Audit.A9079
open scoped BigOperators

-- A9079 = arXiv 2006.04779（保守 Q 学习）。claim_2 是 Theorem 3.2。
-- 反例：2 状态（s=0、s=1）、2 动作（a=0、a=1）、单结果 ω。
-- MDP：任何 (s,a) 都以概率 1 跳到 s=1；奖励 r(s,a) = 1 若 s=1 否则 0。
-- 目标策略 wPi 确定性选 a=0；行为策略 wBeta 处处均匀。
-- 计数：s=0 每动作 2 次（N=4，已访问），s=1 计数为 0（未访问）。
-- 参数 gamma=1/2，alpha=2，C=1，Rmax=1，bigVal=4。
-- 逼近算子 wBhat f = Bellman f + D，D(1,0)=8、其余 0（Good 事件内合法：
-- 未访问状态误差上界为 C*Rmax/(1-gamma)*bigVal = 8）。
-- 精确 Bellman 不动点 wQ：s=0 取 1、s=1 取 2，故 V(0)=1、V(1)=2。
-- 带惩罚不动点 wQhat：(s=0)=(5,9)，(s=1)=(14,10)，故 E_pi[wQhat](0)=5。
-- 结论合取 2 的前件成立：在已访问状态 s=0，
--   C*Rmax/((1-gamma)*sqrt(4)) = 1 < alpha*CQLDiv = 2。
-- 但合取 2 的后件不成立：E_pi[wQhat](0)=5 > V(0)=1。
-- 原因：前件只在「正计数状态」要求散度支配统计误差，
-- 未访问状态 s=1 的 Bellman 误差 8 经 gamma 耦合回传到 s=0，
-- 把 E_pi[wQhat](0) 抬到 5。故 claim_2 为假。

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

noncomputable def wBeta : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ _ => 1 / 2

def wCounts : Fin 1 → Fin 2 → Fin 2 → ℕ := fun _ s _ => if (s : ℕ) = 0 then 2 else 0

noncomputable def wQ : Fin 2 → Fin 2 → ℝ := fun s _ => if (s : ℕ) = 0 then 1 else 2

noncomputable def wQhat : Fin 1 → Fin 2 → Fin 2 → ℝ :=
  fun _ s a =>
    if (s : ℕ) = 0 then (if (a : ℕ) = 0 then 5 else 9) else (if (a : ℕ) = 0 then 14 else 10)

noncomputable def wBhat : Fin 1 → (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ :=
  fun _ f s a => Bellman wM wPi (1 / 2) f s a + (if (s : ℕ) = 1 ∧ (a : ℕ) = 0 then 8 else 0)

theorem solution : ¬ Audit.A9079.claim_2 := by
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
  have hH7 : ∀ ω, IsPolicyFamily (wBeta ω) := by
    intro ω s
    exact ⟨fun a => by simp only [wBeta]; norm_num,
      by simp [wBeta, Fin.sum_univ_two]⟩
  have hH8 : ∀ ω s a, 0 < wBeta ω s a := by
    intro ω s a; simp only [wBeta]; norm_num
  have hH9 : ∀ ω s a, 0 < StateCount (wCounts ω) s →
      wBeta ω s a = (wCounts ω s a : ℝ) / (StateCount (wCounts ω) s : ℝ) := by
    intro ω s a hs
    fin_cases s
    · norm_num [wBeta, wCounts, StateCount, Fin.sum_univ_two]
    · simp [wCounts, StateCount, Fin.sum_univ_two] at hs
  have hH10 : 0 < (1 / 2 : ℝ) := by norm_num
  have hH11 : (1 / 2 : ℝ) < 1 := by norm_num
  have hH12 : 0 ≤ (2 : ℝ) := by norm_num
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
  have hH18 : ∀ ω s a,
      wQhat ω s a = wBhat ω (wQhat ω) s a - 2 * (wPi s a / wBeta ω s a - 1) := by
    intro ω s a
    fin_cases s <;> fin_cases a <;>
      simp [wQhat, wBhat, wBeta, wPi, Bellman, PolicyExp, hrw, htw, wReward, wTrans,
        Fin.sum_univ_two] <;>
      norm_num
  have hH19 : ∀ ω, wGood ω → ∀ s a,
      |wBhat ω (wQhat ω) s a - Bellman wM wPi (1 / 2) (wQhat ω) s a| ≤
        1 * 1 / (1 - 1 / 2) * InvSqrtCountS (wCounts ω) 4 s := by
    intro ω _ s a
    fin_cases s <;> fin_cases a <;>
      simp [wQhat, wBhat, wBeta, wPi, wQ, Bellman, PolicyExp, hrw, htw, wReward, wTrans,
        InvSqrtCountS, StateCount, wCounts, Fin.sum_univ_two] <;>
      norm_num
  obtain ⟨_, conj2, _⟩ :=
    h (Fin 1) (Fin 2) (Fin 2) wProb (1 / 2) wGood wM wPi wBeta (1 / 2) 2 1 1 4
      wCounts wBhat wQ wQhat
      hH1 hH2 hH3 hH4 hH5 hH6 hH7 hH8 hH9 hH10 hH11 hH12 hH13 hH14 hH15 hH16 hH17 hH18 hH19
  have hC2 : 1 - 1 / 2 ≤ EventProb wProb (fun ω =>
      (∀ s, 0 < StateCount (wCounts ω) s →
        1 * 1 / ((1 - 1 / 2) * Real.sqrt (StateCount (wCounts ω) s : ℝ)) <
          2 * CQLDiv (wPi s) (wBeta ω s)) →
      ∀ s, 0 < StateCount (wCounts ω) s →
        PolicyExp (wPi s) (wQhat ω s) ≤ (fun s => PolicyExp (wPi s) (wQ s)) s) := conj2
  have hAnte : ∀ s, 0 < StateCount (wCounts 0) s →
      1 * 1 / ((1 - 1 / 2) * Real.sqrt (StateCount (wCounts 0) s : ℝ)) <
        2 * CQLDiv (wPi s) (wBeta 0 s) := by
    intro s hs
    fin_cases s
    · norm_num [wCounts, StateCount, CQLDiv, wPi, wBeta, Fin.sum_univ_two]
    · simp [wCounts, StateCount, Fin.sum_univ_two] at hs
  have hConcl : ¬ (∀ s, 0 < StateCount (wCounts 0) s →
      PolicyExp (wPi s) (wQhat 0 s) ≤ (fun s => PolicyExp (wPi s) (wQ s)) s) := by
    intro hAll
    have h0 : 0 < StateCount (wCounts 0) 0 := by
      simp [wCounts, StateCount, Fin.sum_univ_two] <;> norm_num
    have hbad := hAll 0 h0
    simp only [PolicyExp, wPi, wQ, wQhat, Fin.sum_univ_two] at hbad
    norm_num at hbad
  have hE : ¬ ((∀ s, 0 < StateCount (wCounts 0) s →
        1 * 1 / ((1 - 1 / 2) * Real.sqrt (StateCount (wCounts 0) s : ℝ)) <
          2 * CQLDiv (wPi s) (wBeta 0 s)) →
      ∀ s, 0 < StateCount (wCounts 0) s →
        PolicyExp (wPi s) (wQhat 0 s) ≤ (fun s => PolicyExp (wPi s) (wQ s)) s) := by
    intro hAB
    exact hConcl (hAB hAnte)
  simp only [EventProb, Fin.sum_univ_one, wProb] at hC2
  rw [if_neg hE] at hC2
  norm_num at hC2

end Sub.S9537
