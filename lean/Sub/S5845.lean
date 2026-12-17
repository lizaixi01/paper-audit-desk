import Mathlib
import Audit.A5117
import Audit.A5117s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5845

open Finset

-- 同一集合上的删除与可判定相等实例无关
theorem eqv_erase_inst {α : Type} (s : Finset α) (a : α) (h1 h2 : DecidableEq α) :
    @Finset.erase α h1 s a = @Finset.erase α h2 s a := by
  ext i
  simp only [Finset.mem_erase]

-- 隐式版本，便于统一
theorem eqv_erase_inst' {α : Type} {s : Finset α} {a : α} {h1 h2 : DecidableEq α} :
    @Finset.erase α h1 s a = @Finset.erase α h2 s a := by
  ext i
  simp only [Finset.mem_erase]

-- 于是乘积也与实例无关
theorem eqv_prod_erase_inst {α : Type} (s : Finset α) (a : α) (f : α → ℂ) (h1 h2 : DecidableEq α) :
    (∏ i ∈ @Finset.erase α h1 s a, f i) = ∏ i ∈ @Finset.erase α h2 s a, f i := by
  rw [eqv_erase_inst s a h1 h2]

-- 第二版划分集合的成员判定
theorem eqv_block_mem (m p : ℕ) (P : Finset (Finset (Fin m))) :
    P ∈ Audit.A5117s17.blockPartitionSet m p ↔ Audit.A5117s17.IsBlockPartition m p P := by
  unfold Audit.A5117s17.blockPartitionSet
  simp

-- 原版的划分集合与第二版的划分集合相同
theorem eqv_parts_univ (m p : ℕ) :
    Audit.A5117.parts (univ : Finset (Fin m)) p = Audit.A5117s17.blockPartitionSet m p := by
  classical
  ext P
  rw [eqv_block_mem, Audit.A5117.parts_spec, Audit.A5117s17.IsBlockPartition]
  simp only [mem_univ, subset_univ, implies_true, forall_const, true_and]
  constructor
  · rintro ⟨hc, hn, he⟩
    refine ⟨hc, hn, ?_, ?_⟩
    · intro I hI J hJ hne
      rw [Finset.disjoint_left]
      intro i hiI hiJ
      obtain ⟨B, ⟨hB, hiB⟩, hu⟩ := he i
      exact hne ((hu I ⟨hI, hiI⟩).trans (hu J ⟨hJ, hiJ⟩).symm)
    · ext i
      simp only [mem_biUnion, mem_univ]
      constructor
      · intro _
        trivial
      · intro _
        obtain ⟨B, ⟨hB, hiB⟩, _⟩ := he i
        exact ⟨B, hB, hiB⟩
  · rintro ⟨hc, hn, hd, hu⟩
    refine ⟨hc, hn, fun i => ?_⟩
    have hi : i ∈ P.biUnion (fun I => I) := by rw [hu]; exact mem_univ i
    simp only [mem_biUnion] at hi
    obtain ⟨B, hB, hiB⟩ := hi
    refine ⟨B, ⟨hB, hiB⟩, fun D hD => ?_⟩
    by_contra hne
    have hdj := hd B hB D hD.1 (Ne.symm hne)
    rw [Finset.disjoint_left] at hdj
    exact hdj hiB hD.2

-- 原版的森林求和与第二版的划分求和相同
theorem eqv_forestSum (m p : ℕ) (x : Fin m → ℂ) :
    Audit.A5117.forestSum (univ : Finset (Fin m)) p x = Audit.A5117s17.partitionSum m p x := by
  rw [Audit.A5117.forestSum, Audit.A5117s17.partitionSum, eqv_parts_univ]
  refine sum_congr rfl fun P _ => ?_
  refine prod_congr rfl fun B _ => ?_
  simp only [Audit.A5117.blockW, Audit.A5117s17.blockPower]

-- 平移记号就是只改一个坐标
theorem eqv_shiftEntry (m : ℕ) (x : Fin m → ℂ) (i : Fin m) (z : ℂ) :
    Audit.A5117.shiftEntry x i z = Function.update x i (z + x i) := by
  funext j
  rw [Audit.A5117.shiftEntry, Function.update_apply]
  split <;> simp_all

-- 多次求导与平移可交换（把求导点移到 0）
theorem eqv_iteratedDeriv_shift (g : ℂ → ℂ) (d : ℕ) (c : ℂ) :
    iteratedDeriv d (fun t => g (t - c)) c = iteratedDeriv d g 0 := by
  rw [iteratedDeriv_comp_sub_const]
  simp

-- 多项式求值函数的迭代导数就是多项式导数的迭代
theorem eqv_deriv_iterate_poly (q : Polynomial ℂ) (d : ℕ) :
    deriv^[d] (fun w => q.eval w) = fun z => ((Polynomial.derivative^[d]) q).eval z := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    funext z
    rw [Polynomial.deriv, Function.iterate_succ_apply']

-- 点值形式
theorem eqv_poly_iteratedDeriv (q : Polynomial ℂ) (d : ℕ) (z : ℂ) :
    iteratedDeriv d (fun w => q.eval w) z = ((Polynomial.derivative^[d]) q).eval z := by
  rw [iteratedDeriv_eq_iterate]
  exact congrFun (eqv_deriv_iterate_poly q d) z

-- 平移之后的多项式求值
theorem eqv_iteratedDeriv_shift_eval (q : Polynomial ℂ) (d : ℕ) (c : ℂ) :
    iteratedDeriv d (fun t => q.eval (t - c)) c = iteratedDeriv d (fun z => q.eval z) 0 := by
  simpa only [] using eqv_iteratedDeriv_shift (fun u => q.eval u) d c

-- 划分求和关于第 i 个坐标的偏导数等于原式的 diffZero
theorem eqv_diffZero_shiftPartition (m p d : ℕ) (x : Fin m → ℂ) (i : Fin m) :
    Audit.A5117.diffZero d (Audit.A5117.shiftPartition (univ : Finset (Fin m)) p x i) =
      Audit.A5117s17.partialIterDeriv m d i (Audit.A5117s17.partitionSum m p) x := by
  have hq : ∀ z : ℂ, (Audit.A5117.shiftPartition (univ : Finset (Fin m)) p x i).eval z =
      Audit.A5117s17.partitionSum m p (Function.update x i (z + x i)) := by
    intro z
    rw [Audit.A5117.shift_evaluates, eqv_forestSum, eqv_shiftEntry]
  have hfun : (fun t => Audit.A5117s17.partitionSum m p (Function.update x i t)) =
      fun t => (Audit.A5117.shiftPartition (univ : Finset (Fin m)) p x i).eval (t - x i) := by
    funext t
    rw [hq (t - x i), sub_add_cancel]
  rw [Audit.A5117.diffZero, Audit.A5117s17.partialIterDeriv, ← eqv_poly_iteratedDeriv,
    hfun, eqv_iteratedDeriv_shift_eval]

-- 单个块的偏导数对齐
theorem eqv_diffZero_shiftBlock (m : ℕ) (x : Fin m → ℂ) (i : Fin m) (B : Finset (Fin m))
    (d : ℕ) :
    Audit.A5117.diffZero d (Audit.A5117.shiftBlock x i B) =
      Audit.A5117s17.partialIterDeriv m d i (fun y => Audit.A5117s17.blockPower m y B) x := by
  rw [Audit.A5117.diffZero, Audit.A5117s17.partialIterDeriv, ← eqv_poly_iteratedDeriv]
  by_cases hi : i ∈ B
  · have hS : (∑ j ∈ B, x j) = x i + ∑ j ∈ B.erase i, x j := by
      have h := Finset.sum_update_of_mem (s := B) hi (f := x) (b := x i)
      rw [Function.update_eq_self] at h
      rw [Finset.erase_eq]
      exact h
    have hfun : (fun t => Audit.A5117s17.blockPower m (Function.update x i t) B) =
        fun t => (Audit.A5117.shiftBlock x i B).eval (t - x i) := by
      funext t
      rw [Audit.A5117s17.blockPower, Finset.sum_update_of_mem hi, Audit.A5117.shiftBlock,
        ite_eq_left hi, hS]
      simp only [Finset.erase_eq, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      ring_nf
    rw [hfun, eqv_iteratedDeriv_shift_eval]
  · have hfun : (fun t => Audit.A5117s17.blockPower m (Function.update x i t) B) =
        fun t => (Audit.A5117.shiftBlock x i B).eval (t - x i) := by
      funext t
      rw [Audit.A5117s17.blockPower, Finset.sum_update_of_notMem hi, Audit.A5117.shiftBlock,
        ite_eq_right hi]
      simp only [Polynomial.eval_C, Audit.A5117.blockW]
    rw [hfun, eqv_iteratedDeriv_shift_eval]

-- 原式的 groupedPartial 与第二版的右端相同
theorem eqv_groupedPartial (m p d : ℕ) (x : Fin m → ℂ) :
    Audit.A5117.groupedPartial (univ : Finset (Fin m)) p d x =
      Audit.A5117s17.eq8Rhs m p (d + 1) x := by
  rw [Audit.A5117.groupedPartial, Audit.A5117s17.eq8Rhs, eqv_parts_univ]
  simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun P _ => ?_
  refine sum_congr rfl fun B _ => ?_
  have hsum : (∑ i ∈ B, Audit.A5117.diffZero d (Audit.A5117.shiftBlock x i B)) =
      ∑ i ∈ B, Audit.A5117s17.partialIterDeriv m d i (fun y => Audit.A5117s17.blockPower m y B) x :=
    sum_congr rfl fun i _ => eqv_diffZero_shiftBlock m x i B d
  rw [hsum]
  congr 1
  exact prod_congr eqv_erase_inst' fun D _ => by
    simp only [Audit.A5117.blockW, Audit.A5117s17.blockPower]

-- 原式左端的求和与第二版左端相同
theorem eqv_eq8Lhs (m p d : ℕ) (x : Fin m → ℂ) :
    (∑ i, Audit.A5117.diffZero d (Audit.A5117.shiftPartition (univ : Finset (Fin m)) p x i)) =
      Audit.A5117s17.eq8Lhs m p (d + 1) x := by
  rw [Audit.A5117s17.eq8Lhs]
  simp only [Nat.add_sub_cancel]
  exact sum_congr rfl fun i _ => eqv_diffZero_shiftPartition m p d x i

-- 两个命题等价
theorem solution : Audit.A5117.claim_17 ↔ Audit.A5117s17.claim_1 := by
  unfold Audit.A5117.claim_17 Audit.A5117s17.claim_1
  constructor
  · intro h m p n x h1 h2 h3 h4
    have hn : n - 1 + 1 = n := by omega
    rw [← hn, ← eqv_eq8Lhs m p (n - 1), ← eqv_groupedPartial m p (n - 1)]
    exact h m p n h1 h2 h3 h4 x
  · intro h m p n h1 h2 h3 h4 x
    have hn : n - 1 + 1 = n := by omega
    rw [eqv_eq8Lhs m p (n - 1), eqv_groupedPartial m p (n - 1), hn]
    exact h m p n x h1 h2 h3 h4

end Sub.S5845
