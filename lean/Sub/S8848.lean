import Mathlib
import Audit.A5510
import Audit.A5510s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8848

-- 两版都是「对任意连续 t-norm，补距离 d_S = 1 - S 满足三角不等式」。
-- 原版：Res U52 / FN52 / S52（经 P52、peak52）/ dist52 = 1 - (S52).val。
-- 第二版：Resid2 Val2 / FN2 / sim2（逐点 inf <->）/ dS2 = 1 - (sim2).val。
-- 两版底层取值格同为 unitInterval，模糊数结构逐字对应，剩余格字段名对调。
-- 原版 prove_claim_4 把 S52 写成逐点 inf bImp52，正是第二版 sim2 的写法，故 dist52 = dS2。

-- 剩余格结构字段对调：unit <-> one，adj <-> adjoint
def resToResid2 (r : Audit.A5510.Res Audit.A5510.U52) : Audit.A5510s36.Resid2 Audit.A5510s36.Val2 where
  mul := r.mul
  imp := r.imp
  comm := r.comm
  assoc := r.assoc
  one := r.unit
  adjoint := r.adj

def resid2ToRes (r : Audit.A5510s36.Resid2 Audit.A5510s36.Val2) : Audit.A5510.Res Audit.A5510.U52 where
  mul := r.mul
  imp := r.imp
  comm := r.comm
  assoc := r.assoc
  unit := r.one
  adj := r.adjoint

-- 模糊数结构逐字对应（usc 与支集的定义体相同）
def fuzzyToFuzzy2 (u : ℝ → ℝ) (h : Audit.A5510.fp52_IsFuzzyNumber u) : Audit.A5510s36.Fuzzy2 u where
  mem_Icc := h.mem_Icc
  normal := h.normal
  convex := h.convex
  usc := h.usc
  compact_support := h.compact_support

def fuzzy2ToFuzzy (u : ℝ → ℝ) (h : Audit.A5510s36.Fuzzy2 u) : Audit.A5510.fp52_IsFuzzyNumber u where
  mem_Icc := h.mem_Icc
  normal := h.normal
  convex := h.convex
  usc := h.usc
  compact_support := h.compact_support

-- 模糊数子类型之间互转
def fn52ToFN2 (u : Audit.A5510.FN52) : Audit.A5510s36.FN2 :=
  ⟨u.val, fuzzyToFuzzy2 u.val u.property⟩

def fn2ToFN52 (u : Audit.A5510s36.FN2) : Audit.A5510.FN52 :=
  ⟨u.val, fuzzy2ToFuzzy u.val u.property⟩

-- 逐点相似度相等：把原版 S52 展开成 fzbi_S，再用原版通用引理 fzbi_S_eq
-- 写成逐点 inf（与 prove_claim_4 内部同样的推法，但不引用任何 prove_/refute_ 定理）。
lemma sim_eq (r : Audit.A5510.Res Audit.A5510.U52) (u v : Audit.A5510.FN52) :
    Audit.A5510.S52 r u v = Audit.A5510s36.sim2 (resToResid2 r) (fn52ToFN2 u) (fn52ToFN2 v) := by
  change Audit.A5510.fzbi_S r (Audit.A5510.val52 u) (Audit.A5510.peak52 u)
      (Audit.A5510.val52 v) (Audit.A5510.peak52 v) =
    Audit.A5510s36.sim2 (resToResid2 r) (fn52ToFN2 u) (fn52ToFN2 v)
  rw [Audit.A5510.fzbi_S_eq r
    (Audit.A5510.ispeak52 u).1 (Audit.A5510.ispeak52 u).2.1 (Audit.A5510.ispeak52 u).2.2
    (Audit.A5510.ispeak52 v).1 (Audit.A5510.ispeak52 v).2.1 (Audit.A5510.ispeak52 v).2.2]
  rfl

-- 补距离相等
lemma dist_eq (r : Audit.A5510.Res Audit.A5510.U52) (u v : Audit.A5510.FN52) :
    Audit.A5510.dist52 r u v = Audit.A5510s36.dS2 (resToResid2 r) (fn52ToFN2 u) (fn52ToFN2 v) := by
  unfold Audit.A5510.dist52 Audit.A5510s36.dS2
  rw [sim_eq]

-- 两次结构/子类型转换的往返是恒等
lemma res_conv (r : Audit.A5510s36.Resid2 Audit.A5510s36.Val2) :
    resToResid2 (resid2ToRes r) = r := by
  cases r
  rfl

lemma fn_conv (u : Audit.A5510s36.FN2) :
    fn52ToFN2 (fn2ToFN52 u) = u := by
  apply Subtype.ext
  rfl

theorem solution : Audit.A5510.claim_36 ↔ Audit.A5510s36.claim_1 := by
  constructor
  · intro H r hcont u v w
    have hcont' : Continuous (Function.uncurry (resid2ToRes r).mul) := by
      exact hcont
    have H' := H (resid2ToRes r) hcont' (fn2ToFN52 u) (fn2ToFN52 v) (fn2ToFN52 w)
    simpa only [dist_eq, res_conv, fn_conv] using H'
  · intro H r hcont u v w
    have hcont' : Continuous (Function.uncurry (resToResid2 r).mul) := by
      exact hcont
    have H' := H (resToResid2 r) hcont' (fn52ToFN2 u) (fn52ToFN2 v) (fn52ToFN2 w)
    simpa only [dist_eq] using H'

end Sub.S8848
