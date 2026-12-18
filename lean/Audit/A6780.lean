import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6780

/-- 两个布尔向量不同坐标组成的集合。 -/
def diffSet {n : ℕ} (x y : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ y i

/-- 汉明距离为不同坐标个数。 -/
def ham {n : ℕ} (x y : Fin n → Bool) : ℕ := (diffSet x y).card

/-- 在单个坐标翻转。 -/
def flipAt {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !(x j) else x j

/-- 按顶点计邻居数并求和：每条边被两个端点各计一次。 -/
def eCube (n : ℕ) : ℕ :=
  ∑ x : Fin n → Bool, (Finset.univ.filter fun y => ham x y = 1).card

/-- 超立方体 Q_n 的边数：度数和的一半。 -/
def edgeCube (n : ℕ) : ℕ := eCube n / 2

/-- 族中至多出现三个不同的基数。 -/
def size3 {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  (F.image Finset.card).card ≤ 3

/-- Q2-自由：不存在两个互异的真包含对。 -/
def q2Free {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ ((a ⊆ b ∧ a ≠ b) ∧ (c ⊆ d ∧ c ≠ d))

/-- 至多三个不同基数且 Q2-自由的族的最大成员数。 -/
noncomputable def maxCard3 (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun F : Finset (Finset (Fin n)) => size3 F ∧ q2Free F).sup Finset.card

/-- Theorem 3 印刷版：对一切 n，至多三个不同基数且 Q2-自由的族不超过 2.15121·C(n, n/2)。
原 (intended) 渐近读法按审核意见撤回，改为与印刷版一致的精确全称形式。 -/
def claim_4 : Prop :=
  ∀ n : ℕ, (maxCard3 n : ℝ) ≤ 2.15121 * (n.choose (n / 2) : ℝ)

/-- 边数命题：Q_n 的边数为 n·2^(n-1)。 -/
def claim_6 : Prop :=
  ∀ n : ℕ, edgeCube n = n * 2 ^ (n - 1)

/-- 汉明距离保持的映射在定义域上单射（任意维数、任意子集）。 -/
def claim_7 : Prop :=
  ∀ {m n : ℕ} (V : Finset (Fin m → Bool)) (U : Finset (Fin n → Bool))
    (f : (Fin m → Bool) → (Fin n → Bool)),
    (∀ v ∈ V, f v ∈ U) →
    (∀ u ∈ V, ∀ v ∈ V, ham (f u) (f v) = ham u v) →
    ∀ u ∈ V, ∀ v ∈ V, f u = f v → u = v

lemma ham_self {n : ℕ} (x : Fin n → Bool) : ham x x = 0 := by
  simp [ham, diffSet]

lemma ham_eq_zero {n : ℕ} {x y : Fin n → Bool} (h : ham x y = 0) : x = y := by
  unfold ham diffSet at h
  have hempty : Finset.univ.filter (fun i => x i ≠ y i) = ∅ := Finset.card_eq_zero.mp h
  funext i
  by_contra hne
  have hi : i ∈ Finset.univ.filter (fun i => x i ≠ y i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
  rw [hempty] at hi
  simp at hi

theorem prove_claim_7 : claim_7 := by
  intro m n V U f _ hpres u hu v hv huv
  apply ham_eq_zero
  rw [← hpres u hu v hv, huv]
  exact ham_self _

lemma diffSet_flipAt {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    diffSet x (flipAt x i) = {i} := by
  ext j
  by_cases hj : j = i
  · rw [hj]
    cases hx : x i <;> simp [diffSet, flipAt, hx]
  · simp [diffSet, flipAt, hj]

lemma neighCard {n : ℕ} (x : Fin n → Bool) :
    (Finset.univ.filter fun y => ham x y = 1).card = n := by
  have hcard : (Finset.univ : Finset (Fin n)).card =
      (Finset.univ.filter fun y => ham x y = 1).card := by
    apply Finset.card_bij (fun i _ => flipAt x i)
    · intro i _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [ham, diffSet_flipAt]; simp⟩
    · intro i _ k _ hik
      by_contra hne
      have h1 := congrFun hik i
      cases hx : x i <;> simp [flipAt, hne, hx] at h1
    · intro y hy
      rw [Finset.mem_filter] at hy
      have hham : ham x y = 1 := hy.2
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hham
      refine ⟨i, Finset.mem_univ i, ?_⟩
      funext j
      by_cases hj : j = i
      · rw [hj]
        have hmem : i ∈ diffSet x y := by rw [hi]; exact Finset.mem_singleton_self i
        have hne : x i ≠ y i := (Finset.mem_filter.mp hmem).2
        cases hx : x i <;> cases hyi : y i <;> simp [flipAt, hx, hyi] at hne ⊢
      · have hnot : j ∉ diffSet x y := by
          rw [hi]
          simp [hj]
        have heq : x j = y j := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [flipAt, hj, heq]
  rw [← hcard]
  simp

lemma eCube_eq (n : ℕ) : eCube n = n * 2 ^ n := by
  unfold eCube
  rw [Finset.sum_congr rfl (fun x _ => neighCard x)]
  simp [Finset.sum_const, Finset.card_univ]
  ring

theorem prove_claim_6 : claim_6 := by
  intro n
  unfold edgeCube
  rw [eCube_eq]
  cases n with
  | zero => simp
  | succ k =>
    have h : (k + 1) * 2 ^ (k + 1) / 2 = (k + 1) * 2 ^ k := by
      rw [pow_succ, ← mul_assoc, Nat.mul_comm ((k + 1) * 2 ^ k) 2,
        Nat.mul_div_right _ (by norm_num : 0 < 2)]
    rw [h, Nat.add_sub_cancel]

end Audit.A6780
