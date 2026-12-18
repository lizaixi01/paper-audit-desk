import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6764

/-- 实数矩阵的 Frobenius 范数平方。 -/
noncomputable def frobSq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ i, ∑ j, M i j ^ 2

/-- 去迹投影矩阵 P - (n/m) I。 -/
noncomputable def detraced (m n : ℕ) (P : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  P - ((n : ℝ) / (m : ℝ)) • 1

/-- 实 m x m 无迹对称矩阵构成的实向量空间（继承矩阵的 Frobenius 内积），去迹投影表示的环境空间。 -/
def tracelessSymm (m : ℕ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ) where
  carrier := {M | Matrix.transpose M = M ∧ Matrix.trace M = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    exact ⟨by rw [Matrix.transpose_add, hx.1, hy.1],
      by rw [Matrix.trace_add, hx.2, hy.2, add_zero]⟩
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact ⟨by rw [Matrix.transpose_smul, hx.1],
      by rw [Matrix.trace_smul, hx.2, smul_zero]⟩

/-- D = C(m+1,2) - 1，无迹对称矩阵空间的维数。 -/
def grassmannDim (m : ℕ) : ℕ := m * (m + 1) / 2 - 1

/-- 定理 2 的印刷版：去迹投影矩阵给出 G(m,n) 到 R^D 中球面的等距嵌入，
D = C(m+1,2) - 1，半径按印刷版为 sqrt(n(m-n)/n)，且 d_c = (1/sqrt 2) 乘 Frobenius 距离。 -/
def claim_2 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n → n ≤ m →
    ∀ (P Q : Matrix (Fin m) (Fin m) ℝ),
      Matrix.transpose P = P → P * P = P → Matrix.trace P = (n : ℝ) →
      Matrix.transpose Q = Q → Q * Q = Q → Matrix.trace Q = (n : ℝ) →
      (detraced m n P ∈ tracelessSymm m) ∧
      (detraced m n Q ∈ tracelessSymm m) ∧
      (Module.finrank ℝ (tracelessSymm m) = grassmannDim m) ∧
      (grassmannDim m = Nat.choose (m + 1) 2 - 1) ∧
      (Real.sqrt (frobSq (detraced m n P)) = Real.sqrt (((n : ℝ) * ((m : ℝ) - n)) / n)) ∧
      (detraced m n P = detraced m n Q → P = Q) ∧
      (Real.sqrt ((n : ℝ) - Matrix.trace (P * Q)) =
        (1 / Real.sqrt 2) * Real.sqrt (frobSq (P - Q)))

/-- 四元数左乘线性映射。 -/
noncomputable def qLeftMul (a : Quaternion ℝ) : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ :=
  LinearMap.mul ℝ (Quaternion ℝ) a

/-- 四元数右乘线性映射。 -/
noncomputable def qRightMul (b : Quaternion ℝ) : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ :=
  (LinearMap.mul ℝ (Quaternion ℝ)).flip b

/-- x 映射到 (-l) x r。 -/
noncomputable def qInvLR (l r : Quaternion ℝ) : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ :=
  (qLeftMul (-l)).comp (qRightMul r)

/-- 平面：满足 (-l) x r = x 的 x。 -/
noncomputable def qPlaneOf (l r : Quaternion ℝ) : Submodule ℝ (Quaternion ℝ) :=
  LinearMap.ker (qInvLR l r - 1)

/-- 纯虚单位四元数，即球面 S^2 上的点。 -/
def qIsPureUnit (q : Quaternion ℝ) : Prop := q * q = -1 ∧ ‖q‖ = 1

/-- 定理 1 的识别部分：对球面点 l、r，(-l,-r) 与 (l,r) 给出同一个平面。 -/
def claim_3 : Prop :=
  ∀ l r : Quaternion ℝ, qIsPureUnit l → qIsPureUnit r → qPlaneOf (-l) (-r) = qPlaneOf l r

/-- 去迹点是半径 r 的球面上正则 orthoplex 顶点的子集：每个点范数平方 r^2，两两内积为 0 或 -r^2，
其中 r^2 = n(m-n)/m。 -/
def orthoplexSubset (m n : ℕ) {N : ℕ} (P : Fin N → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i : Fin N, Matrix.trace (detraced m n (P i) * detraced m n (P i)) =
      ((n : ℝ) * ((m : ℝ) - n)) / m) ∧
  ∀ i j : Fin N, i ≠ j →
    Matrix.trace (detraced m n (P i) * detraced m n (P j)) = 0 ∨
    Matrix.trace (detraced m n (P i) * detraced m n (P j)) = -(((n : ℝ) * ((m : ℝ) - n)) / m)

/-- 推论 (ii) 的印刷版（orthoplex 界）：N 大于 C(m+1,2) 时 d_c 的平方不超过 n(m-n)/m；
取等号时要求 N 不超过 2D = (m-1)(m+2)；若 N 个点构成正则 orthoplex 的 2D 个顶点的子集则取等号；
N = 2D 时该条件也是必要的。 -/
def claim_6 : Prop :=
  ∀ (m n N : ℕ), 0 < m → 0 < n → n ≤ m →
    ∀ P : Fin N → Matrix (Fin m) (Fin m) ℝ,
      (∀ i, Matrix.transpose (P i) = P i ∧ P i * P i = P i ∧ Matrix.trace (P i) = (n : ℝ)) →
      Function.Injective P →
      (m * (m + 1) / 2 < N →
        ∃ i j : Fin N, i ≠ j ∧
          ((n : ℝ) - Matrix.trace (P i * P j)) ≤ ((n : ℝ) * ((m : ℝ) - n)) / m) ∧
      (m * (m + 1) / 2 < N →
        (∀ i j : Fin N, i ≠ j →
          ((n : ℝ) * ((m : ℝ) - n)) / m ≤ ((n : ℝ) - Matrix.trace (P i * P j))) →
        N ≤ (m - 1) * (m + 2)) ∧
      (m * (m + 1) / 2 < N → orthoplexSubset m n P →
        (∀ i j : Fin N, i ≠ j →
          ((n : ℝ) * ((m : ℝ) - n)) / m ≤ ((n : ℝ) - Matrix.trace (P i * P j))) ∧
        (∃ i j : Fin N, i ≠ j ∧
          ((n : ℝ) - Matrix.trace (P i * P j)) = ((n : ℝ) * ((m : ℝ) - n)) / m)) ∧
      (N = (m - 1) * (m + 2) →
        (∀ i j : Fin N, i ≠ j →
          ((n : ℝ) * ((m : ℝ) - n)) / m ≤ ((n : ℝ) - Matrix.trace (P i * P j))) →
        orthoplexSubset m n P)

end Audit.A6764
