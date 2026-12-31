import Mathlib
import Audit.A3374

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11425

/-
原文在讨论 k 正则图的推论证明中引用森林的计数判据。这里去掉正则性，
因为该判据对任意有限简单图都成立，包括含孤立顶点的图。
sgInc 要求每列的绝对值之和为二，而非零项的绝对值为一，故每列恰有
两个不同的端点，不会出现自环。对不同的顶点，共同关联的列数等于
邻接矩阵相应项的绝对值，只能为零或一。因此无重边，每条边恰对应一列，
Fintype.card E 就是原文的边数 m，无需另加假设。
原文的 m − n + c(G) = 0 按整数运算，移项后等价于自然数等式 m + c = n，
避免了自然数减法的截断。若 V 为空，列和条件迫使 E 也为空，此时没有
连通分量，也没有圈，等式和无圈性都成立。
-/

-- 生成森林与原图有相同的可达关系。若边数也相同，则没有删去任何边。
lemma forest75_count {V : Type} [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard + Nat.card G.ConnectedComponent = Nat.card V ↔ G.IsAcyclic := by
  refine ⟨fun h => ?_, fun h => h.ncard_edgeSet_add_card_connectedComponent⟩
  obtain ⟨F, hle, hac, hr⟩ := G.exists_isAcyclic_reachable_eq_le
  have hc : F.ConnectedComponent = G.ConnectedComponent :=
    congrArg (fun r : V → V → Prop => Quot r) hr
  have hf := hac.ncard_edgeSet_add_card_connectedComponent
  rw [hc, ← h] at hf
  have he : F.edgeSet.ncard = G.edgeSet.ncard := Nat.add_right_cancel hf
  have heq : F = G := SimpleGraph.edgeSet_inj.mp
    (Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hle) he.ge)
  exact heq ▸ hac

-- 每个商类的顶点集恰好是由一个顶点出发的可达集。
lemma forest75_components {V : Type} {A : Audit.A3374.SgM V} (G : SimpleGraph V)
    (ha : ∀ i j, G.Adj i j ↔ A i j ≠ 0) :
    Audit.A3374.sgC A = Nat.card G.ConnectedComponent := by
  have rel : G.Adj = fun i j => A i j ≠ 0 :=
    funext fun i => funext fun j => propext (ha i j)
  have supp (i : V) : (G.connectedComponentMk i).supp =
      {j | Relation.ReflTransGen (fun v w => A v w ≠ 0) i j} := by
    ext j
    change G.connectedComponentMk j = G.connectedComponentMk i ↔ _
    rw [eq_comm, SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_iff_reflTransGen, rel]
    rfl
  have sets : {s : Set V | Audit.A3374.sgComp A s} =
      Set.range (SimpleGraph.ConnectedComponent.supp (G := G)) := by
    ext s
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨G.connectedComponentMk i, supp i⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨i, hi⟩ := c.nonempty_supp
      change G.connectedComponentMk i = c at hi
      exact ⟨i, hi ▸ supp i⟩
  change Nat.card ↥{s : Set V | Audit.A3374.sgComp A s} = _
  rw [sets]
  exact (Nat.card_congr (Equiv.ofInjective _
    (SimpleGraph.ConnectedComponent.supp_injective (G := G)))).symm

-- 把给定的简单圈看作标准圈图的单射同态，单独处理末点到起点的边。
lemma forest75_cycle {V : Type} {A : Audit.A3374.SgM V} (G : SimpleGraph V)
    (ha : ∀ i j, G.Adj i j ↔ A i j ≠ 0) {n : ℕ} {v : ℕ → V}
    (h : Audit.A3374.sgCycle A n v) : ¬ G.IsAcyclic := by
  obtain ⟨hn, hclose, hinj, hadj⟩ := h
  have step {i j : Fin n} (hij : (j - i).val = 1) : G.Adj (v i.val) (v j.val) := by
    have hv : v (i.val + 1) = v j.val := by
      rcases lt_or_ge j i with hlt | hle
      · rw [Fin.coe_sub_iff_lt.mpr hlt] at hij
        rw [show i.val + 1 = n by lia, hclose, show j.val = 0 by lia]
      · rw [Fin.sub_val_of_le hle] at hij
        rw [show i.val + 1 = j.val by lia]
    rw [← hv]
    exact (ha _ _).mpr (hadj i.val i.isLt)
  apply SimpleGraph.not_isAcyclic_iff_exists_isCycle.mpr
  have hc : (SimpleGraph.cycleGraph n).Copy G := by
    refine ⟨⟨fun i => v i.val, fun {i j} hij => ?_⟩, ?_⟩
    · exact (SimpleGraph.cycleGraph_adj'.mp hij).elim (fun h => (step h).symm) step
    · intro i j hij
      exact Fin.ext (hinj i.isLt j.isLt hij)
  obtain ⟨u, p, hp, _⟩ := (SimpleGraph.cycleGraph_isContained_iff (G := G) hn).mp ⟨hc⟩
  exact ⟨u, p, hp⟩

-- 反向直接读取闭游走的顶点序列，去掉重复的终点后各顶点互异。
lemma forest75_acyclic {V : Type} {A : Audit.A3374.SgM V} (G : SimpleGraph V)
    (ha : ∀ i j, G.Adj i j ↔ A i j ≠ 0) :
    G.IsAcyclic ↔ Audit.A3374.sgAcyclic A := by
  constructor
  · exact fun h n v hc => forest75_cycle G ha hc h
  · intro h u p hp
    apply h p.length p.getVert
    refine ⟨hp.three_le_length, by simp, ?_, fun i hi => (ha _ _).mp (p.adj_getVert_succ hi)⟩
    intro i hi j hj hij
    exact hp.getVert_injOn' (Nat.le_sub_one_of_lt hi) (Nat.le_sub_one_of_lt hj) hij

-- 由关联矩阵乘其转置的对角项，读出各行绝对值之和等于对应顶点的度。
lemma forest75_degree {V E : Type} [Fintype V] [Fintype E]
    {A : Audit.A3374.SgM V} {H : Matrix V E ℝ} (h : Audit.A3374.sgInc A H)
    (G : SimpleGraph V) [DecidableRel G.Adj] (ha : ∀ i j, G.Adj i j ↔ A i j ≠ 0) (i : V) :
    (G.degree i : ℝ) = ∑ e, |H i e| := by
  classical
  have hd : (G.degree i : ℝ) = Audit.A3374.sgDeg A i := by
    rw [← G.card_neighborFinset_eq_degree i, G.neighborFinset_eq_filter, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : G.Adj i j
    · have hn := (ha i j).mp hij
      rcases h.1.2.2 i j with hz | hp | hm
      · exact (hn hz).elim
      · simp [hij, hp]
      · simp [hij, hm]
    · have hz := not_ne_iff.mp (mt (ha i j).mpr hij)
      simp [hij, hz]
  have diag := congrArg (fun M : Matrix V V ℝ => M i i)
    (Audit.A3374.prove_claim_43 V E A H h)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Audit.A3374.sgL, Matrix.sub_apply,
    Audit.A3374.sgD, Matrix.diagonal_apply_eq, h.1.1 i, sub_zero] at diag
  simp_rw [fun e => (Audit.A3374.sgAbs (h.2.1 i e)).1] at diag
  exact hd.trans diag.symm

-- 按行求和得到度数和，按列求和得到列数的两倍，与握手定理比较。
lemma forest75_edges {V E : Type} [Fintype V] [Fintype E]
    {A : Audit.A3374.SgM V} {H : Matrix V E ℝ} (h : Audit.A3374.sgInc A H)
    (G : SimpleGraph V) (ha : ∀ i j, G.Adj i j ↔ A i j ≠ 0) :
    Fintype.card E = G.edgeSet.ncard := by
  classical
  have total : ((∑ i, G.degree i : ℕ) : ℝ) = 2 * (Fintype.card E : ℝ) := by
    rw [Nat.cast_sum]
    simp_rw [forest75_degree h G ha]
    rw [Finset.sum_comm]
    simp [h.2.2.1, mul_comm]
  rw [G.sum_degrees_eq_twice_card_edges] at total
  have twice : 2 * G.edgeFinset.card = 2 * Fintype.card E := by exact_mod_cast total
  rw [← Set.fintypeCard_eq_ncard, G.card_edgeSet]
  exact (Nat.mul_left_cancel (by decide : 0 < 2) twice).symm

/-!
本定理把原文的 $m-n+c(G)=0$ 改写为自然数等式 `m + c = n`，从而避免自然数减法截断。
`sgInc` 的列条件给出每条边恰有两个不同端点，`sgGraph` 排除自环并限制端点权值，
所以 `Fintype.card E` 正好是简单图的边数。证明同时覆盖空图、孤立点、单边和非连通图，
并把 `sgAcyclic` 的长度至少三的简单圈条件与 `SimpleGraph.IsAcyclic` 对齐。
-/

theorem prove_claim_75 : Audit.A3374.claim_75 := by
  intro V E _ _ A H hp h
  let G : SimpleGraph V :=
    { Adj := fun i j => A i j ≠ 0
      symm := ⟨fun i j hij => by rwa [hp.1.2.1 j i]⟩
      loopless := ⟨fun i hii => hii (hp.1.1 i)⟩ }
  have ha : ∀ i j, G.Adj i j ↔ A i j ≠ 0 := fun _ _ => Iff.rfl
  rw [forest75_edges h G ha, forest75_components G ha, ← Nat.card_eq_fintype_card,
    forest75_count G, forest75_acyclic G ha]

end Sub.S11425
