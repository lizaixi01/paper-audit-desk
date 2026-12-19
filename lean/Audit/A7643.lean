import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7643

/-- 论文印刷版的区间 I_m = [m/M,(m+1)/M)，并按论文第 166-168 行显式声明的周期延拓理解
（I_m = I_(m mod M)，m 取整数）：即成员关系允许相差一个整数平移。 -/
def part (M m : ℕ) : Set ℝ :=
  {x : ℝ | ∃ k : ℤ, x + (k : ℝ) ∈ Set.Ico ((m : ℝ) / (M : ℝ)) (((m : ℝ) + 1) / (M : ℝ))}

/-- 划分计数：照印刷版 I_m = [m/M,(m+1)/M) 并带上论文自己的周期延拓，
x_n 取论文全篇约定的闭区间 [0,1]，则各格计数之和为 N。 -/
def claim_13 : Prop := by
  classical
  exact ∀ (x : ℕ → ℝ) (N M : ℕ), 0 < M →
    (∀ n ∈ Finset.Icc 1 N, x n ∈ Set.Icc (0 : ℝ) 1) →
    ∑ m ∈ Finset.Icc 1 M,
      ((Finset.filter (fun n => x n ∈ part M m) (Finset.Icc 1 N)).card : ℝ) = (N : ℝ)

end Audit.A7643
