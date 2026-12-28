import Mathlib
import Audit.A3313

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10623

/-!
Audit.A3313（arXiv 1010.3884v1，符号图）claim_68 / claim_70 / claim_71 证明

模块约定与本文用到的边界条件
- sgRing A r（环）要求 3 ≤ n：这是「简单圈至少三个顶点」的标准约定；边恰为
  (0,1), (1,2), …, (n-2,n-1) 加封口边 (n-1,0)，每条边取值 ±1，r = sgNegEdges A
  是负边条数。claim_70、claim_71 对所有满足 3 ≤ m、3 ≤ n 的环参数化成立，
  证明不依赖 m、n 之外的任何隐含假设。
- sgPath B s（路径）只要求 0 < n（长度为 1 的平凡路径也允许，此时 s = 0 且无边）。
  claim_70 的证明对这种退化情形同样成立：switchRaw B 恒为 1，切换函数退化为只看环分量。
- sgCycle A n v 要求 3 ≤ n、v n = v 0、前 n 项单射、相邻非零；sgBalanced 即「每个圈上
  的边乘积为 1」。
- sgCartesian A B x y：第一坐标相同时取 B，第二坐标相同时取 A，否则为 0。

证明思路
1. 切换函数：switchRaw B k 是前 k 条正向相邻边之积。对路径，每条非零边
   B i j = switchRaw B i * switchRaw B j（switchRaw_spec_path）。对环，当负边数为偶数时
   封口边也满足同一公式（switchRaw_spec_ring，关键引理 ring_close_edge）。
2. 闭圈乘积为 1（prod_switch_cycle）：若每条非零边都是 f (v i) * f (v i+1)（f = ±1），
   则圈上乘积逐项相消得 1。笛卡尔积图取 f x = switchRaw A x.1 * switchRaw B x.2（cartesian_switch）。
3. 必要性：把环 A（或 B）沿一行/一列嵌入乘积图，得到长度 m（或 n）的圈；
   ring_prod_eq_neg_one_pow 证明环上乘积 = (-1)^r（负边条数个 -1），故平衡 ⇔ (-1)^r = 1 ⇔ Even r。
4. claim_68：路径 × 路径恒平衡（同 2）；而 m、n ≥ 2 的网格图把 (0,0)-(0,1) 一条边改为 -1，
   其 4-圈 (0,0)→(1,0)→(1,1)→(0,1)→(0,0) 的乘积为 -1，故不平衡（gridNeg_not_balanced）。
-/












/-! ## 一、指示量 `ind` 与 `if … then 1 else 0` 的小工具 -/

/-- 指示量：`a = b` 时为 1，否则为 0。 -/
noncomputable def ind {α : Type} [DecidableEq α] (a b : α) : ℝ := if a = b then 1 else 0

theorem ind_symm {α : Type} [DecidableEq α] (a b : α) : ind a b = ind b a := by
  unfold ind
  by_cases h : a = b
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm]

theorem ind_self {α : Type} [DecidableEq α] (a : α) : ind a a = 1 := if_pos rfl

theorem ind_eq {α : Type} [DecidableEq α] {a b : α} (h : a = b) : ind a b = 1 := by
  rw [h, ind_self]

theorem ind_ne {α : Type} [DecidableEq α] {a b : α} (h : a ≠ b) : ind a b = 0 := if_neg h

theorem if_ne_zero {α : Type} [DecidableEq α] {a b : α} (h : a ≠ b) :
    (if a = b then (1 : ℝ) else 0) = 0 := if_neg h

/-! ## 二、环 `sgRing A r` 的顶点枚举 `ringV`

模块约定 `sgRing A r` 要求 `3 ≤ n`（简单圈至少三个顶点），边恰为
(0,1), (1,2), …, (n-2, n-1) 以及封口边 (n-1, 0)，每条边取值 `±1`，且 `sgNegEdges A = r`。 -/

/-- 环上第 `k` 个顶点：`k < n` 时为 `⟨k⟩`，`k ≥ n` 时回到 `⟨0⟩`（所以 `ringV n = ringV 0`）。 -/
def ringV {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : Fin n :=
  if h : k < n then ⟨k, h⟩ else ⟨0, by omega⟩

theorem ringV_eq {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : k < n) : ringV hn k = ⟨k, hk⟩ := by
  simp [ringV, hk]

theorem ringV_ge {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : n ≤ k) : ringV hn k = ⟨0, by omega⟩ := by
  simp [ringV, show ¬ k < n by omega]

theorem ringV_val_lt {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : k < n) :
    (ringV hn k).val = k := by
  rw [ringV_eq hn hk]

theorem ringV_val_ge {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : n ≤ k) :
    (ringV hn k).val = 0 := by
  rw [ringV_ge hn hk]

theorem ringV_val_add_one {n : ℕ} (hn : 3 ≤ n) {i : ℕ} (hi : i < n) :
    (ringV hn (i + 1)).val = if i + 1 < n then i + 1 else 0 := by
  by_cases h : i + 1 < n
  · rw [ringV_val_lt hn h, if_pos h]
  · rw [ringV_val_ge hn (show n ≤ i + 1 by omega), if_neg h]

theorem ringV_inj {n : ℕ} (hn : 3 ≤ n) {i j : ℕ} (hi : i < n) (hj : j < n)
    (heq : ringV hn i = ringV hn j) : i = j := by
  have hval := congrArg Fin.val heq
  rw [ringV_val_lt hn hi, ringV_val_lt hn hj] at hval
  exact hval

theorem entry_pm1 {V : Type} {B : Matrix V V ℝ} (hg : Audit.A3313.sgGraph B) {i j : V}
    (h : |B i j| = 1) : B i j = 1 ∨ B i j = -1 := by
  rcases hg.2.2 i j with h0 | h1 | hm1
  · rw [h0, abs_zero] at h; norm_num at h
  · left; exact h1
  · right; exact hm1

/-- 环上相邻顶点 (i, i+1) 之间的边取值 `±1`；`i + 1 = n` 时即封口边 (n-1, 0)。 -/
theorem ring_adj_pm1 {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hr : Audit.A3313.sgRing A r) {i : ℕ} (hi : i < n) :
    A (ringV hr.1 i) (ringV hr.1 (i + 1)) = 1 ∨ A (ringV hr.1 i) (ringV hr.1 (i + 1)) = -1 := by
  have hn : 3 ≤ n := hr.1
  have habs : |A (ringV hn i) (ringV hn (i + 1))| = 1 := by
    have hrel := hr.2.2.2.2 (ringV hn i) (ringV hn (i + 1))
    simp only [Audit.A3313.sgNext] at hrel
    by_cases hlt : i + 1 < n
    · rw [ringV_val_lt hn hi, ringV_val_lt hn hlt] at hrel
      rw [if_pos rfl, if_neg (show ¬ (i + 1 + 1 = i) by omega),
        if_neg (show ¬ (i = 0 ∧ i + 1 + 1 = n) by omega),
        if_neg (show ¬ (i + 1 = 0 ∧ i + 1 = n) by omega)] at hrel
      norm_num at hrel
      exact hrel
    · rw [ringV_val_lt hn hi, ringV_val_ge hn (show n ≤ i + 1 by omega)] at hrel
      rw [if_neg (show ¬ (i + 1 = 0) by omega), if_neg (show ¬ (0 + 1 = i) by omega),
        if_neg (show ¬ (i = 0 ∧ 0 + 1 = n) by omega),
        if_pos (show 0 = 0 ∧ i + 1 = n by omega)] at hrel
      norm_num at hrel
      exact hrel
  exact entry_pm1 hr.2.2.1 habs

theorem ring_adj_ne_zero {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hr : Audit.A3313.sgRing A r) {i : ℕ} (hi : i < n) :
    A (ringV hr.1 i) (ringV hr.1 (i + 1)) ≠ 0 := by
  rcases ring_adj_pm1 hr hi with h | h <;> rw [h] <;> norm_num

/-- `ringV` 给出一条长为 `n` 的圈。 -/
theorem ring_is_cycle {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hr : Audit.A3313.sgRing A r) :
    Audit.A3313.sgCycle A n (ringV hr.1) := by
  have hn : 3 ≤ n := hr.1
  refine ⟨hn, Fin.ext ((ringV_val_ge hr.1 le_rfl).trans
    (ringV_val_lt hr.1 (lt_of_lt_of_le (by decide) hn)).symm), ?_, ?_⟩
  · intro i hi j hj heq
    exact ringV_inj hr.1 hi hj heq
  · intro i hi
    exact ring_adj_ne_zero hr hi

/-- `ringV` 上相邻两点必不同（`i < n` 时）。 -/
theorem ringV_adj_ne {n : ℕ} (hn : 3 ≤ n) {i : ℕ} (hi : i < n) : ringV hn i ≠ ringV hn (i + 1) := by
  have hne : i ≠ i + 1 := by omega
  intro h
  by_cases hlt : i + 1 < n
  · exact absurd (ringV_inj hn hi hlt h) hne
  · rw [ringV_eq hn hi, ringV_ge hn (Nat.ge_of_not_lt hlt), Fin.mk.injEq] at h
    have hn1 : i + 1 = n := by omega
    omega

/-! ## 三、切换函数 `switchRaw` -/

/-- `switchRaw B k`：前 `k` 条正向相邻边 `B ⟨0⟩⟨1⟩, …, B ⟨k-1⟩⟨k⟩` 的乘积（越界即停）。 -/
def switchRaw {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if h : k + 1 < n then switchRaw B k * B ⟨k, Nat.lt_of_succ_lt h⟩ ⟨k + 1, h⟩ else 1

theorem switchRaw_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k + 1 < n) :
    switchRaw B (k + 1) = switchRaw B k * B ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ := by
  simp [switchRaw, hk]

/-- 相邻两点 (i, i+1) 之间的边值 = 切换函数在两端的比值。 -/
theorem switchRaw_step {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (h : i.val + 1 = j.val) : switchRaw B j.val = switchRaw B i.val * B i j := by
  by_cases hk : i.val + 1 < n
  · have hj : j = ⟨i.val + 1, hk⟩ := Fin.ext h.symm
    have hi : (⟨i.val, Nat.lt_of_succ_lt hk⟩ : Fin n) = i := Fin.ext rfl
    rw [← h, switchRaw_succ B hk, hj, hi]
  · exfalso
    apply hk
    rw [h]
    exact j.isLt

theorem switch_cancel {a g : ℝ} (h : g * g = 1) : a = (g * a) * g := by
  rw [mul_assoc, mul_comm a g, ← mul_assoc, h, one_mul]

theorem switch_mul_sq {g : ℝ} (h : g = 1 ∨ g = -1) (x y : ℝ) : (g * x) * (g * y) = x * y := by
  rcases h with h | h <;> rw [h] <;> ring

theorem switch_mul_sq' {g : ℝ} (h : g = 1 ∨ g = -1) (x y : ℝ) : (x * g) * (y * g) = x * y := by
  rcases h with h | h <;> rw [h] <;> ring

theorem path_adj_pm1 {n s : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hp : Audit.A3313.sgPath B s) {k : ℕ} (hk : k + 1 < n) :
    B ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = 1 ∨ B ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = -1 := by
  have habs : |B ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩| = 1 := by
    have hrel := hp.2.2.2.2 ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
    simp only [Audit.A3313.sgNext, if_ne_zero (show k + 1 + 1 ≠ k by omega), if_true, add_zero] at hrel
    exact hrel
  exact entry_pm1 hp.2.2.1 habs

theorem switchRaw_pm1_path {n s : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hp : Audit.A3313.sgPath B s) (k : ℕ) : switchRaw B k = 1 ∨ switchRaw B k = -1 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    by_cases hk : k + 1 < n
    · rw [switchRaw_succ B hk]
      rcases ih with h1 | hm1
      · rcases path_adj_pm1 hp hk with ha | ha <;> simp [h1, ha]
      · rcases path_adj_pm1 hp hk with ha | ha <;> simp [hm1, ha]
    · simp [switchRaw, hk]

theorem switchRaw_pm1_ring {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hr : Audit.A3313.sgRing A r) (k : ℕ) : switchRaw A k = 1 ∨ switchRaw A k = -1 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    by_cases hk : k + 1 < n
    · have hadj : A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = 1 ∨
          A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ = -1 := by
        have h := ring_adj_pm1 hr (i := k) (Nat.lt_of_succ_lt hk)
        rwa [ringV_eq hr.1 (Nat.lt_of_succ_lt hk), ringV_eq hr.1 hk] at h
      rw [switchRaw_succ A hk]
      rcases ih with h1 | hm1
      · rcases hadj with ha | ha <;> simp [h1, ha]
      · rcases hadj with ha | ha <;> simp [hm1, ha]
    · simp [switchRaw, hk]

theorem switchRaw_spec_path {n s : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hp : Audit.A3313.sgPath B s) (i j : Fin n) (hij : B i j ≠ 0) :
    B i j = switchRaw B i.val * switchRaw B j.val := by
  have habs : |B i j| = 1 := by
    rcases hp.2.2.1.2.2 i j with h0 | h1 | hm1
    · exact absurd h0 hij
    · rw [h1, abs_one]
    · rw [hm1, abs_neg, abs_one]
  have hrel := hp.2.2.2.2 i j
  rw [habs] at hrel
  simp only [Audit.A3313.sgNext] at hrel
  have hsqi : switchRaw B i.val * switchRaw B i.val = 1 := by
    rcases switchRaw_pm1_path hp i.val with h | h <;> rw [h] <;> norm_num
  have hsqj : switchRaw B j.val * switchRaw B j.val = 1 := by
    rcases switchRaw_pm1_path hp j.val with h | h <;> rw [h] <;> norm_num
  by_cases h1 : i.val + 1 = j.val
  · rw [switchRaw_step B h1, ← mul_assoc, hsqi, one_mul]
  · have h2 : j.val + 1 = i.val := by
      by_contra h2
      rw [if_neg h1, if_neg h2] at hrel
      norm_num at hrel
    rw [hp.2.2.1.2.1 i j, switchRaw_step B h2]
    exact switch_cancel hsqj

theorem switchRaw_eq_prod {n : ℕ} (hn : 3 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) {m : ℕ}
    (hm : m + 1 ≤ n) :
    switchRaw B m = ∏ i ∈ Finset.range m, B (ringV hn i) (ringV hn (i + 1)) := by
  induction m with
  | zero => simp [switchRaw]
  | succ m ih =>
    have hk : m + 1 < n := by omega
    have hm1 : m + 1 ≤ n := by omega
    rw [Finset.prod_range_succ, ← ih hm1, switchRaw_succ B hk]
    rw [ringV_eq hn (Nat.lt_of_succ_lt hk), ringV_eq hn hk]

theorem ring_prod_split {n : ℕ} (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Audit.A3313.sgProd A n (ringV hn) = switchRaw A (n - 1) * A (ringV hn (n - 1)) (ringV hn n) := by
  have hn1 : n - 1 + 1 = n := by omega
  unfold Audit.A3313.sgProd
  rw [show Finset.range n = Finset.range (n - 1 + 1) from by rw [hn1], Finset.prod_range_succ,
    ← switchRaw_eq_prod hn A (by omega), hn1]

theorem prod_pm1_eq_neg_one_pow {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, f a = 1 ∨ f a = -1) :
    ∏ a ∈ s, f a = (-1 : ℝ) ^ (s.filter (fun a => f a = -1)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hfx : f x = 1 ∨ f x = -1 := hf x (Finset.mem_insert_self x s)
    have hfs : ∀ a ∈ s, f a = 1 ∨ f a = -1 := fun a ha => hf a (Finset.mem_insert_of_mem ha)
    rw [Finset.prod_insert hx, Finset.filter_insert, ih hfs]
    rcases hfx with h1 | hm1
    · rw [h1, if_neg (by norm_num : ¬ ((1 : ℝ) = -1)), one_mul]
    · have hnotmem : x ∉ s.filter (fun a => f a = -1) := fun h => hx (Finset.mem_filter.mp h).1
      rw [hm1, if_pos rfl, Finset.card_insert_of_notMem hnotmem, pow_succ']

/-! ## 四、环上乘积 = (-1) ^ r -/

/-- 环上全部正向边 (i, i+1)（含封口边）组成的集合。 -/
def ringFwd {n : ℕ} (hn : 3 ≤ n) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i : Fin n => (ringV hn i.val, ringV hn (i.val + 1)))

/-- 环上全部反向边 (i+1, i)（含封口边）组成的集合。 -/
def ringBwd {n : ℕ} (hn : 3 ≤ n) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i : Fin n => (ringV hn (i.val + 1), ringV hn i.val))

theorem ring_step_inj {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (fun i : Fin n => (ringV hn i.val, ringV hn (i.val + 1))) := by
  intro i j heq
  have h1 : ringV hn i.val = ringV hn j.val := congrArg Prod.fst heq
  have hi : i.val = j.val := ringV_inj hn i.isLt j.isLt h1
  exact Fin.ext hi

theorem ring_step_disjoint {n : ℕ} (hn : 3 ≤ n) : Disjoint (ringFwd hn) (ringBwd hn) := by
  unfold ringFwd ringBwd
  rw [Finset.disjoint_left]
  intro ⟨a, b⟩ ha hb
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at ha hb
  rcases ha with ⟨i, hi1, hi2⟩
  rcases hb with ⟨j, hj1, hj2⟩
  have hij : i.val = (j.val + 1) % n := by
    have hval := congrArg Fin.val (hi1.trans hj1.symm)
    rw [ringV_val_lt hn i.isLt] at hval
    by_cases hlt : j.val + 1 < n
    · rw [ringV_val_lt hn hlt] at hval
      rw [Nat.mod_eq_of_lt hlt]
      exact hval
    · rw [ringV_val_ge hn (show n ≤ j.val + 1 by omega)] at hval
      have hjn : j.val + 1 = n := by omega
      rw [hjn, Nat.mod_self]
      exact hval
  have hji : j.val = (i.val + 1) % n := by
    have hval := congrArg Fin.val (hj2.trans hi2.symm)
    rw [ringV_val_lt hn j.isLt] at hval
    by_cases hlt : i.val + 1 < n
    · rw [ringV_val_lt hn hlt] at hval
      rw [Nat.mod_eq_of_lt hlt]
      exact hval
    · rw [ringV_val_ge hn (show n ≤ i.val + 1 by omega)] at hval
      have hin : i.val + 1 = n := by omega
      rw [hin, Nat.mod_self]
      exact hval
  by_cases hi1lt : i.val + 1 < n
  · by_cases hj1lt : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hj1lt] at hij; rw [Nat.mod_eq_of_lt hi1lt] at hji; omega
    · have hjn : j.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hi1lt] at hji
      rw [hjn, Nat.mod_self] at hij
      omega
  · by_cases hj1lt : j.val + 1 < n
    · have hin : i.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hj1lt] at hij
      rw [hin, Nat.mod_self] at hji
      omega
    · have hin : i.val + 1 = n := by omega
      have hjn : j.val + 1 = n := by omega
      rw [hin, Nat.mod_self] at hji
      rw [hjn, Nat.mod_self] at hij
      omega

/-- 环上负边计数：`sgNegEdges A` 恰等于「取 -1 的正向边条数」。 -/
theorem ring_neg_count {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hr : Audit.A3313.sgRing A r) :
    Audit.A3313.sgNegEdges A =
      ((Finset.univ.filter (fun i : Fin n => A (ringV hr.1 i.val) (ringV hr.1 (i.val + 1)) = -1)).card : ℝ) := by
  classical
  obtain ⟨hn, -, hgraph, -, hrel_all⟩ := hr
  change Audit.A3313.sgNegEdges A =
    ((Finset.univ.filter (fun i : Fin n => A (ringV hn i.val) (ringV hn (i.val + 1)) = -1)).card : ℝ)
  have hsym : ∀ i j, A i j = A j i := hgraph.2.1
  -- (1) 每个取 `-1` 的元素都是环上的某条正向或反向边
  have hsub : (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = -1)) ⊆
      ringFwd hn ∪ ringBwd hn := by
    intro p hp
    obtain ⟨i, j⟩ := p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    change A i j = -1 at hp
    change (i, j) ∈ ringFwd hn ∪ ringBwd hn
    have habs : |A i j| = 1 := by rw [hp, abs_neg, abs_one]
    have hrel := hrel_all i j
    rw [habs] at hrel
    simp only [Audit.A3313.sgNext, ringFwd, ringBwd, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.mk.injEq] at hrel ⊢
    by_cases h1 : i.val + 1 = j.val
    · left; refine ⟨i, ringV_eq hn i.isLt, ?_⟩
      rw [h1]; exact ringV_eq hn j.isLt
    · by_cases h2 : j.val + 1 = i.val
      · right; refine ⟨j, ?_, ringV_eq hn j.isLt⟩
        rw [h2]; exact ringV_eq hn i.isLt
      · by_cases h3 : i.val = 0 ∧ j.val + 1 = n
        · right; refine ⟨j, Fin.ext ?_, ringV_eq hn j.isLt⟩
          rw [ringV_val_add_one hn j.isLt, if_neg (show ¬ (j.val + 1 < n) by omega)]
          exact h3.1.symm
        · have h4 : j.val = 0 ∧ i.val + 1 = n := by
            by_contra h4
            rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4] at hrel
            norm_num at hrel
          left; refine ⟨i, ringV_eq hn i.isLt, Fin.ext ?_⟩
          rw [ringV_val_add_one hn i.isLt, if_neg (show ¬ (i.val + 1 < n) by omega)]
          exact h4.1.symm
  -- (2) 全部取 `-1` 的元素之和 = 正向边集合与反向边集合上的和
  have hsum_all : (∑ i : Fin n, ∑ j : Fin n, if A i j = -1 then (1 : ℝ) else 0) =
      ∑ p ∈ ringFwd hn ∪ ringBwd hn, if A p.1 p.2 = -1 then (1 : ℝ) else 0 := by
    have h1 : (∑ p : Fin n × Fin n, if A p.1 p.2 = -1 then (1 : ℝ) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if A i j = -1 then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
    rw [← h1]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro p _ hpnot
    have hne : A p.1 p.2 ≠ -1 := fun heq => hpnot (hsub (by simp [heq]))
    simp [hne]
  -- (3) 两个像集上的和都等于负边条数（像集单射求和）
  have hFsum : ∑ p ∈ ringFwd hn, (if A p.1 p.2 = -1 then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun i : Fin n => A (ringV hn i.val) (ringV hn (i.val + 1)) = -1)).card : ℝ) := by
    rw [ringFwd, Finset.sum_image (ring_step_inj hn).injOn]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_num
  have hBsum : ∑ p ∈ ringBwd hn, (if A p.1 p.2 = -1 then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun i : Fin n => A (ringV hn i.val) (ringV hn (i.val + 1)) = -1)).card : ℝ) := by
    have hinjB : Function.Injective (fun i : Fin n => (ringV hn (i.val + 1), ringV hn i.val)) := by
      intro i j heq
      exact ring_step_inj hn (Prod.ext_iff.2 ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩)
    rw [ringBwd, Finset.sum_image hinjB.injOn]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (if A (ringV hn (i.val + 1)) (ringV hn i.val) = -1 then (1 : ℝ) else 0) =
      (if A (ringV hn i.val) (ringV hn (i.val + 1)) = -1 then (1 : ℝ) else 0)
    rw [hsym]
  have hneg : Audit.A3313.sgNegEdges A =
      (∑ i : Fin n, ∑ j : Fin n, if A i j = -1 then (1 : ℝ) else 0) / 2 := rfl
  rw [hneg, hsum_all, Finset.sum_union (ring_step_disjoint hn), hFsum, hBsum]
  ring

/-- 环上乘积 = (-1) ^ r（r 为负边条数）。 -/
theorem ring_prod_eq_neg_one_pow {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hr : Audit.A3313.sgRing A r) :
    Audit.A3313.sgProd A n (ringV hr.1) = (-1 : ℝ) ^ r := by
  classical
  have hn : 3 ≤ n := hr.1
  have hcount : (Finset.univ.filter (fun i : Fin n => A (ringV hr.1 i.val) (ringV hr.1 (i.val + 1)) = -1)).card = r := by
    have h := hr.2.2.2.1
    rw [ring_neg_count hr] at h
    exact Nat.cast_injective h
  unfold Audit.A3313.sgProd
  rw [← Fin.prod_univ_eq_prod_range (fun k => A (ringV hr.1 k) (ringV hr.1 (k + 1))) n]
  rw [prod_pm1_eq_neg_one_pow Finset.univ (fun i : Fin n => A (ringV hr.1 i.val) (ringV hr.1 (i.val + 1)))
    (fun i _ => ring_adj_pm1 hr i.isLt)]
  rw [hcount]

/-- 偶环上封口边 (n-1, 0) 的值等于 `switchRaw A (n-1)`。 -/
theorem ring_close_edge {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hr : Audit.A3313.sgRing A r) (heven : Even r) {i j : Fin n}
    (hi : i.val + 1 = n) (hj : j.val = 0) :
    A i j = switchRaw A (n - 1) := by
  have hn : 3 ≤ n := hr.1
  have hn1 : 0 < n := lt_of_lt_of_le (by decide) hn
  have hnm1 : n - 1 < n := Nat.sub_lt hn1 (by decide)
  have hprod := ring_prod_eq_neg_one_pow hr
  have h1 : (-1 : ℝ) ^ r = 1 :=
    (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mpr heven
  rw [h1, ring_prod_split hn, ringV_eq hn hnm1, ringV_ge hn le_rfl] at hprod
  have hij : i = ⟨n - 1, hnm1⟩ := Fin.ext (show i.val = n - 1 by omega)
  have hjj : j = ⟨0, hn1⟩ := Fin.ext hj
  rw [hij, hjj]
  rcases switchRaw_pm1_ring hr (n - 1) with hp | hp
  · rw [hp] at hprod ⊢; linarith [hprod]
  · rw [hp] at hprod ⊢; linarith [hprod]

theorem switchRaw_spec_ring {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hr : Audit.A3313.sgRing A r) (heven : Even r) (i j : Fin n) (hij : A i j ≠ 0) :
    A i j = switchRaw A i.val * switchRaw A j.val := by
  have hn : 3 ≤ n := hr.1
  have habs : |A i j| = 1 := by
    rcases hr.2.2.1.2.2 i j with h0 | h1 | hm1
    · exact absurd h0 hij
    · rw [h1, abs_one]
    · rw [hm1, abs_neg, abs_one]
  have hrel := hr.2.2.2.2 i j
  rw [habs] at hrel
  simp only [Audit.A3313.sgNext] at hrel
  have hsqi : switchRaw A i.val * switchRaw A i.val = 1 := by
    rcases switchRaw_pm1_ring hr i.val with h | h <;> rw [h] <;> norm_num
  have hsqj : switchRaw A j.val * switchRaw A j.val = 1 := by
    rcases switchRaw_pm1_ring hr j.val with h | h <;> rw [h] <;> norm_num
  by_cases h1 : i.val + 1 = j.val
  · rw [switchRaw_step A h1, ← mul_assoc, hsqi, one_mul]
  · by_cases h2 : j.val + 1 = i.val
    · rw [hr.2.2.1.2.1 i j, switchRaw_step A h2]
      exact switch_cancel hsqj
    · by_cases h3 : i.val = 0 ∧ j.val + 1 = n
      · have hiv : switchRaw A i.val = 1 := by rw [h3.1]; rfl
        have hjv : switchRaw A j.val = switchRaw A (n - 1) := by
          rw [show j.val = n - 1 from by omega]
        rw [hiv, hjv, one_mul, hr.2.2.1.2.1 i j, ring_close_edge hr heven h3.2 h3.1]
      · have h4 : j.val = 0 ∧ i.val + 1 = n := by
          by_contra h4
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4] at hrel
          norm_num at hrel
        have hjv : switchRaw A j.val = 1 := by rw [h4.1]; rfl
        have hiv : switchRaw A i.val = switchRaw A (n - 1) := by
          rw [show i.val = n - 1 from by omega]
        rw [hjv, hiv, mul_one, ring_close_edge hr heven h4.2 h4.1]

/-! ## 五、闭圈乘积为 1 与笛卡尔积图上的切换函数 -/

/-- 若每条非零边都是切换函数的乘积 `f (v i) * f (v (i+1))`，则任何闭圈上的乘积都为 1。 -/
theorem prod_switch_cycle {V : Type} {A : Matrix V V ℝ} (f : V → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    {k : ℕ} {v : ℕ → V} (hv : v k = v 0)
    (hedge : ∀ i < k, A (v i) (v (i + 1)) = f (v i) * f (v (i + 1))) :
    Audit.A3313.sgProd A k v = 1 := by
  unfold Audit.A3313.sgProd
  have h1 : (∏ i ∈ Finset.range k, A (v i) (v (i + 1))) =
      ∏ i ∈ Finset.range k, (f (v i) * f (v (i + 1))) :=
    Finset.prod_congr rfl fun i hi => hedge i (Finset.mem_range.mp hi)
  rw [h1, Finset.prod_mul_distrib]
  have hshift : (∏ i ∈ Finset.range k, f (v (i + 1))) = ∏ i ∈ Finset.range k, f (v i) := by
    have hstep : ∀ m, (∏ i ∈ Finset.range m, f (v (i + 1))) * f (v 0) =
        (∏ i ∈ Finset.range m, f (v i)) * f (v m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        linear_combination f (v (m + 1)) * ih
    have hres := hstep k
    rw [hv] at hres
    have hf0ne : f (v 0) ≠ 0 := by rcases hf (v 0) with h | h <;> rw [h] <;> norm_num
    exact mul_right_cancel₀ hf0ne hres
  rw [hshift, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rcases hf (v i) with h | h <;> rw [h] <;> norm_num

/-- 笛卡尔积图上，切换函数取两个分量切换函数的乘积。 -/
theorem cartesian_switch {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    {gA : Fin m → ℝ} {gB : Fin n → ℝ}
    (hgA : ∀ x, gA x = 1 ∨ gA x = -1) (hgB : ∀ x, gB x = 1 ∨ gB x = -1)
    (hA : ∀ i j, A i j ≠ 0 → A i j = gA i * gA j)
    (hB : ∀ i j, B i j ≠ 0 → B i j = gB i * gB j)
    {x y : Fin m × Fin n} (hne : Audit.A3313.sgCartesian A B x y ≠ 0) :
    Audit.A3313.sgCartesian A B x y = (gA x.1 * gB x.2) * (gA y.1 * gB y.2) := by
  unfold Audit.A3313.sgCartesian at hne ⊢
  simp only [Matrix.of_apply] at hne ⊢
  by_cases h1 : x.1 = y.1
  · rw [if_pos h1, hB x.2 y.2 (by rw [if_pos h1] at hne; exact hne), ← h1]
    exact (switch_mul_sq (hgA x.1) (gB x.2) (gB y.2)).symm
  · rw [if_neg h1] at hne ⊢
    by_cases h2 : x.2 = y.2
    · rw [if_pos h2, hA x.1 y.1 (by rw [if_pos h2] at hne; exact hne), ← h2]
      exact (switch_mul_sq' (hgB x.2) (gA x.1) (gA y.1)).symm
    · rw [if_neg h2] at hne
      exact absurd rfl hne

/-- 把环 `A` 的第 `hb` 列嵌入到乘积图里，得到长度为 `m` 的圈。 -/
theorem ring_cycle_in_cart {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hr : Audit.A3313.sgRing A r) (hb : Fin n) :
    Audit.A3313.sgCycle (Audit.A3313.sgCartesian A B) m (fun k => (ringV hr.1 k, hb)) := by
  rcases ring_is_cycle hr with ⟨hm, hv0, hinj, hadj⟩
  refine ⟨hm, ?_, ?_, ?_⟩
  · exact congrArg (fun x => (x, hb)) hv0
  · intro i hi j hj heq
    exact hinj hi hj (congrArg Prod.fst heq)
  · intro i hi
    show (if ringV hr.1 i = ringV hr.1 (i + 1) then B hb hb
        else if hb = hb then A (ringV hr.1 i) (ringV hr.1 (i + 1)) else 0) ≠ 0
    rw [if_neg (ringV_adj_ne hr.1 hi), if_pos rfl]
    exact hadj i hi

theorem ring_prod_in_cart {m n r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hr : Audit.A3313.sgRing A r) (hb : Fin n) :
    Audit.A3313.sgProd (Audit.A3313.sgCartesian A B) m (fun k => (ringV hr.1 k, hb)) =
      Audit.A3313.sgProd A m (ringV hr.1) := by
  unfold Audit.A3313.sgProd
  refine Finset.prod_congr rfl fun i hi => ?_
  have him : i < m := Finset.mem_range.mp hi
  show (if ringV hr.1 i = ringV hr.1 (i + 1) then B hb hb
      else if hb = hb then A (ringV hr.1 i) (ringV hr.1 (i + 1)) else 0) =
    A (ringV hr.1 i) (ringV hr.1 (i + 1))
  rw [if_neg (ringV_adj_ne hr.1 him), if_pos rfl]

/-- 把环 `B` 的第 `ha` 行嵌入到乘积图里，得到长度为 `n` 的圈。 -/
theorem ring_cycle_in_cart' {m n s : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hs : Audit.A3313.sgRing B s) (ha : Fin m) :
    Audit.A3313.sgCycle (Audit.A3313.sgCartesian A B) n (fun k => (ha, ringV hs.1 k)) := by
  rcases ring_is_cycle hs with ⟨hn, hv0, hinj, hadj⟩
  refine ⟨hn, ?_, ?_, ?_⟩
  · exact congrArg (fun x => (ha, x)) hv0
  · intro i hi j hj heq
    exact hinj hi hj (congrArg Prod.snd heq)
  · intro i hi
    show (if ha = ha then B (ringV hs.1 i) (ringV hs.1 (i + 1))
        else if ringV hs.1 i = ringV hs.1 (i + 1) then A ha ha else 0) ≠ 0
    rw [if_pos rfl]
    exact hadj i hi

theorem ring_prod_in_cart' {m n s : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hs : Audit.A3313.sgRing B s) (ha : Fin m) :
    Audit.A3313.sgProd (Audit.A3313.sgCartesian A B) n (fun k => (ha, ringV hs.1 k)) =
      Audit.A3313.sgProd B n (ringV hs.1) := by
  unfold Audit.A3313.sgProd
  refine Finset.prod_congr rfl fun i _ => ?_
  show (if ha = ha then B (ringV hs.1 i) (ringV hs.1 (i + 1))
      else if ringV hs.1 i = ringV hs.1 (i + 1) then A ha ha else 0) =
    B (ringV hs.1 i) (ringV hs.1 (i + 1))
  rw [if_pos rfl]

/-! ## 六、`claim_70` 与 `claim_71` -/

/-- **圆柱网格平衡性**：环 `A` × 路径 `B` 平衡 ⇔ 环上负边数为偶数。 -/
theorem prove_claim_70 : Audit.A3313.claim_70 := by
  intro m n r s A B hr hp
  constructor
  · -- ⇒：把环 `A` 嵌入乘积图（固定第二坐标），平衡性给出 (-1)^r = 1
    intro hbal
    have hb : Fin n := ⟨0, hp.1⟩
    have hprod := hbal m _ (ring_cycle_in_cart hr hb)
    rw [ring_prod_in_cart hr hb, ring_prod_eq_neg_one_pow hr] at hprod
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp hprod
  · -- ⇐：切换函数 = `switchRaw A` × `switchRaw B`
    intro heven k v hcyc
    classical
    exact prod_switch_cycle (fun x : Fin m × Fin n => switchRaw A x.1.val * switchRaw B x.2.val)
      (fun x : Fin m × Fin n => by
        rcases switchRaw_pm1_ring hr x.1.val with h1 | h1 <;>
          rcases switchRaw_pm1_path hp x.2.val with h2 | h2 <;> simp [h1, h2])
      hcyc.2.1 (fun i hi => cartesian_switch (fun x : Fin m => switchRaw_pm1_ring hr x.val)
        (fun x : Fin n => switchRaw_pm1_path hp x.val)
        (fun i j hij => switchRaw_spec_ring hr heven i j hij)
        (fun i j hij => switchRaw_spec_path hp i j hij) (hcyc.2.2.2 i hi))

/-- **环面网格平衡性**：环 `A` × 环 `B` 平衡 ⇔ 两个环上负边数均为偶数。 -/
theorem prove_claim_71 : Audit.A3313.claim_71 := by
  intro m n r s A B hr hs
  constructor
  · intro hbal
    have hm3 : 3 ≤ m := hr.1
    have hn3 : 3 ≤ n := hs.1
    have hn0 : 0 < n := by omega
    have hm0 : 0 < m := by omega
    have hprodA : Audit.A3313.sgProd (Audit.A3313.sgCartesian A B) m
        (fun k => (ringV hr.1 k, ⟨0, hn0⟩)) = (-1 : ℝ) ^ r := by
      rw [ring_prod_in_cart hr ⟨0, hn0⟩, ring_prod_eq_neg_one_pow hr]
    have hprodB : Audit.A3313.sgProd (Audit.A3313.sgCartesian A B) n
        (fun k => (⟨0, hm0⟩, ringV hs.1 k)) = (-1 : ℝ) ^ s := by
      rw [ring_prod_in_cart' hs ⟨0, hm0⟩, ring_prod_eq_neg_one_pow hs]
    have hbalA := hbal m _ (ring_cycle_in_cart hr ⟨0, hn0⟩)
    have hbalB := hbal n _ (ring_cycle_in_cart' hs ⟨0, hm0⟩)
    rw [hprodA] at hbalA
    rw [hprodB] at hbalB
    exact ⟨(neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp hbalA,
           (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp hbalB⟩
  · rintro ⟨hevenR, hevenS⟩ k v hcyc
    classical
    exact prod_switch_cycle (fun x : Fin m × Fin n => switchRaw A x.1.val * switchRaw B x.2.val)
      (fun x : Fin m × Fin n => by
        rcases switchRaw_pm1_ring hr x.1.val with h1 | h1 <;>
          rcases switchRaw_pm1_ring hs x.2.val with h2 | h2 <;> simp [h1, h2])
      hcyc.2.1 (fun i hi => cartesian_switch (fun x : Fin m => switchRaw_pm1_ring hr x.val)
        (fun x : Fin n => switchRaw_pm1_ring hs x.val)
        (fun i j hij => switchRaw_spec_ring hr hevenR i j hij)
        (fun i j hij => switchRaw_spec_ring hs hevenS i j hij) (hcyc.2.2.2 i hi))

/-! ## 七、`claim_68`：路径 × 路径恒平衡，但 2×2 以上网格改一条边为 `-1` 后不平衡 -/

/-- `m × n` 网格（路径 × 路径）的邻接权重：同行相邻或同列相邻时为 1，否则为 0。 -/
noncomputable def gridA {m n : ℕ} (x y : Fin m × Fin n) : ℝ :=
  Audit.A3313.sgNext x.1 y.1 * ind x.2 y.2 + Audit.A3313.sgNext y.1 x.1 * ind x.2 y.2 +
    ind x.1 y.1 * (Audit.A3313.sgNext x.2 y.2 + Audit.A3313.sgNext y.2 x.2)

/-- 把 (0,0)-(0,1) 这条边改成 `-1` 的网格符号图。 -/
noncomputable def gridNeg {m n : ℕ} : Audit.A3313.SgM (Fin m × Fin n) := Matrix.of fun x y =>
  if x.1.val = 0 ∧ y.1.val = 0 ∧ x.2.val + y.2.val = 1 then -gridA x y else gridA x y

theorem gridNeg_apply {m n : ℕ} (x y : Fin m × Fin n) :
    gridNeg x y = if x.1.val = 0 ∧ y.1.val = 0 ∧ x.2.val + y.2.val = 1 then -gridA x y else gridA x y := rfl

theorem sgNext_diag {n : ℕ} (i : Fin n) : Audit.A3313.sgNext i i = 0 := by
  unfold Audit.A3313.sgNext
  rw [if_ne_zero (show i.val + 1 ≠ i.val by omega)]

theorem sgNext_pair_entry {n : ℕ} (i j : Fin n) :
    Audit.A3313.sgNext i j + Audit.A3313.sgNext j i = 0 ∨
      Audit.A3313.sgNext i j + Audit.A3313.sgNext j i = 1 := by
  unfold Audit.A3313.sgNext
  split_ifs with h1 h2
  · exfalso; omega
  · right; norm_num
  · right; norm_num
  · left; norm_num

theorem gridA_nonneg {m n : ℕ} (x y : Fin m × Fin n) : 0 ≤ gridA x y := by
  unfold gridA ind Audit.A3313.sgNext
  positivity

theorem gridA_diag {m n : ℕ} (x : Fin m × Fin n) : gridA x x = 0 := by
  unfold gridA
  rw [ind_self, ind_self, sgNext_diag, sgNext_diag]
  ring

theorem gridA_symm {m n : ℕ} (x y : Fin m × Fin n) : gridA x y = gridA y x := by
  unfold gridA
  rw [ind_symm x.2 y.2, ind_symm x.1 y.1]
  ring

theorem gridA_entry {m n : ℕ} (x y : Fin m × Fin n) : gridA x y = 0 ∨ gridA x y = 1 := by
  unfold gridA
  by_cases c2 : x.2 = y.2
  · rw [ind_eq c2, mul_one, mul_one]
    by_cases c1 : x.1 = y.1
    · rw [← c1, ← c2, ind_eq rfl, sgNext_diag, sgNext_diag]
      norm_num
    · rw [ind_ne c1, zero_mul, add_zero]
      exact sgNext_pair_entry x.1 y.1
  · rw [ind_ne c2, mul_zero, mul_zero, add_zero, zero_add]
    by_cases c1 : x.1 = y.1
    · rw [ind_eq c1, one_mul]
      exact sgNext_pair_entry x.2 y.2
    · rw [ind_ne c1, zero_mul]
      norm_num

theorem gridNeg_abs {m n : ℕ} (x y : Fin m × Fin n) : |gridNeg x y| = gridA x y := by
  rw [gridNeg_apply]
  split_ifs <;> simp [gridA_nonneg x y]

theorem gridNeg_graph (m n : ℕ) : Audit.A3313.sgGraph (gridNeg (m := m) (n := n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [gridNeg_apply, if_neg (show ¬ (x.1.val = 0 ∧ x.1.val = 0 ∧ x.2.val + x.2.val = 1) by omega),
      gridA_diag]
  · intro x y
    rw [gridNeg_apply, gridNeg_apply, ← gridA_symm]
    by_cases h : x.1.val = 0 ∧ y.1.val = 0 ∧ x.2.val + y.2.val = 1
    · rw [if_pos h, if_pos (show y.1.val = 0 ∧ x.1.val = 0 ∧ y.2.val + x.2.val = 1 by omega)]
    · rw [if_neg h, if_neg (show ¬ (y.1.val = 0 ∧ x.1.val = 0 ∧ y.2.val + x.2.val = 1) by omega)]
  · intro x y
    have he := gridA_entry x y
    unfold Audit.A3313.sgEntry Audit.A3313.sgSign
    rw [gridNeg_apply]
    split_ifs
    · rcases he with h | h <;> rw [h] <;> norm_num
    · rcases he with h | h <;> simp [h]

/-- 4-圈 (0,0) → (1,0) → (1,1) → (0,1) → (0,0) 上恰有一条边为 `-1`，乘积为 `-1`。 -/
theorem gridNeg_not_balanced (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ¬ Audit.A3313.sgBalanced (gridNeg (m := m) (n := n)) := by
  intro hbal
  set v : ℕ → Fin m × Fin n := fun k =>
    if k = 1 then ((⟨1, by omega⟩ : Fin m), ⟨0, by omega⟩)
    else if k = 2 then ((⟨1, by omega⟩ : Fin m), ⟨1, by omega⟩)
    else if k = 3 then ((⟨0, by omega⟩ : Fin m), ⟨1, by omega⟩)
    else ((⟨0, by omega⟩ : Fin m), ⟨0, by omega⟩) with hv
  have hcyc : Audit.A3313.sgCycle (gridNeg (m := m) (n := n)) 4 v := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · simp [hv]
    · intro i hi j hj heq
      have hi4 : i < 4 := hi
      have hj4 : j < 4 := hj
      interval_cases i <;> interval_cases j <;> simp [hv] at heq ⊢ <;> omega
    · intro i hi
      interval_cases i <;> simp [hv, gridNeg_apply, gridA, ind, Audit.A3313.sgNext] <;> norm_num
  -- 四条边的取值：只有封口边 (0,1)→(0,0) 为 -1
  have hprod := hbal 4 v hcyc
  unfold Audit.A3313.sgProd at hprod
  set g : ℕ → ℝ := fun i => gridNeg (v i) (v (i + 1)) with hg
  have e0 : g 0 = 1 := by simp [hg, hv, gridNeg_apply, gridA, ind, Audit.A3313.sgNext]
  have e1 : g 1 = 1 := by simp [hg, hv, gridNeg_apply, gridA, ind, Audit.A3313.sgNext]
  have e2 : g 2 = 1 := by simp [hg, hv, gridNeg_apply, gridA, ind, Audit.A3313.sgNext]
  have e3 : g 3 = -1 := by simp [hg, hv, gridNeg_apply, gridA, ind, Audit.A3313.sgNext]
  rw [show (∏ i ∈ Finset.range 4, g i) = g 0 * g 1 * g 2 * g 3 from by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul]] at hprod
  rw [e0, e1, e2, e3] at hprod
  norm_num at hprod

/-- **网格签名在乘积族之外**：路径 × 路径恒平衡，但网格图本身并非只有平衡签名。 -/
theorem prove_claim_68 : Audit.A3313.claim_68 := by
  refine ⟨?_, ?_⟩
  · intro m n r s A B hpA hpB k v hcyc
    exact prod_switch_cycle (fun x : Fin m × Fin n => switchRaw A x.1.val * switchRaw B x.2.val)
      (fun x : Fin m × Fin n => by
        rcases switchRaw_pm1_path hpA x.1.val with h1 | h1 <;>
          rcases switchRaw_pm1_path hpB x.2.val with h2 | h2 <;> simp [h1, h2])
      hcyc.2.1 (fun i hi => cartesian_switch (fun x : Fin m => switchRaw_pm1_path hpA x.val)
        (fun x : Fin n => switchRaw_pm1_path hpB x.val)
        (fun i j hij => switchRaw_spec_path hpA i j hij)
        (fun i j hij => switchRaw_spec_path hpB i j hij) (hcyc.2.2.2 i hi))
  · intro m n hm hn
    exact ⟨gridNeg, gridNeg_graph m n, gridNeg_not_balanced m n hm hn, fun x y => gridNeg_abs x y⟩

end Sub.S10623
