import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6815

open scoped BigOperators
open MeasureTheory

/-- 论文第 6 节的广义 permutohedron：P_n^z = {t | sum t = z_[n]，且对任意非空 I 有 sum_{i in I} t_i ≥ z_I}。 -/
def genPerm (n : ℕ) (z : Finset (Fin n) → ℝ) : Set (Fin n → ℝ) :=
  {t | (∑ i, t i) = z Finset.univ ∧ ∀ I : Finset (Fin n), I.Nonempty → z I ≤ ∑ i ∈ I, t i}

/-- 相邻换位 s_i = (i, i+1) 作用的位置 i（i : Fin (n-1) 看成 Fin n）。 -/
def adjIdx (n : ℕ) (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

/-- 相邻换位 s_i 作用的另一个位置 i+1。 -/
def adjIdxSucc (n : ℕ) (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

/-- 论文第 6 节的定义：广义 permutohedron 是顶点沿固定边方向移动得到的多面体。 -/
def isGenPerm (n : ℕ) (P : Set (Fin n → ℝ)) : Prop :=
  ∃ v : Equiv.Perm (Fin n) → Fin n → ℝ,
    (∀ (w : Equiv.Perm (Fin n)) (i : Fin (n - 1)),
      ∃ k : ℝ, 0 ≤ k ∧
        v w - v (w * Equiv.swap (adjIdx n i) (adjIdxSucc n i)) =
          k • (Pi.single (w (adjIdx n i)) 1 - Pi.single (w (adjIdxSucc n i)) 1)) ∧
    P = convexHull ℝ (Set.range v)

/-- 论文的变形锥 D_n：z 是 P_n^z 的坐标，且每个 z_I 都是 P_n^z 上 sum_{i in I} t_i 的最小值（即 z 由多面体决定）。 -/
def deformCone (n : ℕ) : Set (Finset (Fin n) → ℝ) :=
  {z | z ∅ = 0 ∧ isGenPerm n (genPerm n z) ∧
    ∀ I : Finset (Fin n), I.Nonempty → ∃ t ∈ genPerm n z, ∑ i ∈ I, t i = z I}

/-- 论文第 2 节：P ⊂ H_c 的体积定义为投影 p(t_1,...,t_n) = (t_1,...,t_{n-1}) 后的 (n-1) 维体积。 -/
def projFin (n : ℕ) (t : Fin n → ℝ) : Fin (n - 1) → ℝ := fun i => t ⟨i.val, by omega⟩

/-- 投影后的体积。 -/
noncomputable def projVol (n : ℕ) (P : Set (Fin n → ℝ)) : ℝ :=
  (volume (projFin n '' P)).toReal

/-- P_n^z 中的整点个数。 -/
noncomputable def latCount (n : ℕ) (z : Finset (Fin n) → ℤ) : ℕ :=
  Nat.card {t : Fin n → ℤ | (∑ i, t i) = z Finset.univ ∧
    ∀ I : Finset (Fin n), I.Nonempty → z I ≤ ∑ i ∈ I, t i}

/-- 第 6 节的命题：体积在变形锥上是 z_I 的多项式，格点数在变形锥的整点上也是 z_I 的多项式。 -/
def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∃ p : MvPolynomial (Finset (Fin n)) ℝ,
      ∀ z ∈ deformCone n, projVol n (genPerm n z) = MvPolynomial.eval z p) ∧
    (∃ q : MvPolynomial (Finset (Fin n)) ℚ,
      ∀ z : Finset (Fin n) → ℤ,
        (fun I => (z I : ℝ)) ∈ deformCone n →
        (latCount n z : ℚ) = MvPolynomial.eval (fun I => (z I : ℚ)) q)

end Audit.A6815
