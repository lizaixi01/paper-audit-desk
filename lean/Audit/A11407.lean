import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11407

open Filter Topology
open scoped BigOperators RealInnerProductSpace

abbrev PV (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev PGraph (n : ℕ) := ℕ → Fin n → Fin n → Bool

def pushEdge {n : ℕ} (G : PGraph n) (t : ℕ) (j i : Fin n) : Prop :=
  j = i ∨ G t j i = true

def pushOut {n : ℕ} (G : PGraph n) (t : ℕ) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => j = i ∨ G t j i = true

noncomputable def pushMat {n : ℕ} (G : PGraph n) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i ∈ pushOut G t j then ((pushOut G t j).card : ℝ)⁻¹ else 0

-- 并图强连通用每个非空真子集有出边表达。
def pushConn {n : ℕ} (G : PGraph n) (B : ℕ) : Prop :=
  ∀ (k : ℕ) (S : Finset (Fin n)), S.Nonempty → S ≠ Finset.univ →
    ∃ t j i, k * B ≤ t ∧ t < (k + 1) * B ∧ j ∈ S ∧ i ∉ S ∧ pushEdge G t j i

noncomputable def pushProd {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | s + 1 => M (t + s) * pushProd M t s

def pushSub {d : ℕ} (f : PV d → ℝ) (z g : PV d) : Prop :=
  ∀ v, f z + ⟪g, v - z⟫ ≤ f v

noncomputable def pushF {n d : ℕ} (f : Fin n → PV d → ℝ) (v : PV d) : ℝ :=
  ∑ i, f i v

def pushData {n d : ℕ} (f : Fin n → PV d → ℝ) (L : Fin n → ℝ) : Prop :=
  (∀ i, ConvexOn ℝ Set.univ (f i)) ∧ (∃ v, ∀ w, pushF f v ≤ pushF f w) ∧
  (∀ i z g, pushSub (f i) z g → ‖g‖ ≤ L i)

noncomputable def pushMean {n d : ℕ} (x : Fin n → PV d) : PV d :=
  (n : ℝ)⁻¹ • ∑ i, x i

-- 第405–426行。按发送者已知出度加权，代入 w。a、z、g 的下标 t 对应原文 t+1。
def pushRun {n d : ℕ} (G : PGraph n) (f : Fin n → PV d → ℝ)
    (a : ℕ → ℝ) (x : ℕ → Fin n → PV d) (y : ℕ → Fin n → ℝ)
    (z g : ℕ → Fin n → PV d) : Prop :=
  (∀ i, y 0 i = 1) ∧
  (∀ t i, y (t+1) i = ∑ j, pushMat G t i j * y t j) ∧
  (∀ t i, z t i = (y (t+1) i)⁻¹ • ∑ j, pushMat G t i j • x t j) ∧
  (∀ t i, x (t+1) i = (∑ j, pushMat G t i j • x t j) - a t • g t i) ∧
  (∀ t i, pushSub (f i) (z t i) (g t i))

-- [REPAIR] 两定理均取节点数 n>0，第358–360、504行的网络平均值须除以 n。
def claim_1 : Prop :=
  ∀ (n d B : ℕ), 0 < n → 0 < B → ∀ (G : PGraph n), pushConn G B →
    ∀ (f : Fin n → PV d → ℝ) (L : Fin n → ℝ), pushData f L →
    ∀ (a : ℕ → ℝ), (∀ t, 0 < a t) → Antitone a → ¬ Summable a →
    Summable (fun t => a t ^ 2) →
    ∀ (x : ℕ → Fin n → PV d) (y : ℕ → Fin n → ℝ) (z g : ℕ → Fin n → PV d),
      pushRun G f a x y z g →
      ∃ v, (∀ w, pushF f v ≤ pushF f w) ∧ ∀ i, Tendsto (fun t => z t i) atTop (𝓝 v)

-- [REPAIR] 第469–471、484–485行继承(a)–(c)，步长换为1/√s，同时保留平方可和会矛盾。
noncomputable def pushRate (t : ℕ) : ℝ := 1 / Real.sqrt ((t : ℝ) + 1)

noncomputable def pushS (t : ℕ) : ℝ := ∑ k ∈ Finset.range t, pushRate k

noncomputable def pushOne {d : ℕ} (v : PV d) : ℝ := ∑ k, |v k|

def pushRegular {n : ℕ} (G : PGraph n) (t : ℕ) : Prop :=
  ∃ m : ℕ, ∀ i, (pushOut G t i).card = m ∧
    (Finset.univ.filter (fun j => i ∈ pushOut G t j)).card = m

noncomputable def pushSigma {n : ℕ} (G : PGraph n) (t : ℕ) : ℝ :=
  (Matrix.toEuclideanLin (pushMat G t)).singularValues 1

-- [REPAIR] 第505–519行允许固定图（含时刻0）和 B 统一选取满足所列界的常数，精确平均允许 λ=0。一般图按第508行仅取δ下界，放宽第1069行的δ≤1，允许更多常数仍失败。本例为正则图，δ=1。
-- 正则性从1起，奇异值从0起，有限取值的上确界即最大值。奇异值从0编号并补零，含 n=1。
def pushConstants {n : ℕ} (G : PGraph n) (B : ℕ) (δ lam : ℝ) : Prop :=
  1 / (n : ℝ) ^ (n * B) ≤ δ ∧
  lam ≤ (1 - 1 / (n : ℝ) ^ (n * B)) ^ (1 / ((n : ℝ) * B) : ℝ) ∧
  0 ≤ lam ∧ lam < 1 ∧
  ((∀ t, 1 ≤ t → pushRegular G t) → δ = 1 ∧
    lam ≤ min ((1 - 1 / (4 * (n : ℝ) ^ 3)) ^ (1 / (B : ℝ) : ℝ))
      (⨆ t : ℕ, pushSigma G t))

def pushWeighted {n d : ℕ} (z u : ℕ → Fin n → PV d) : Prop :=
  ∀ t i, u (t+1) i = (pushS (t+1))⁻¹ • (pushRate t • z t i + pushS t • u t i)

-- 第495、1378、1488行按印刷保留未平方的一范数。
noncomputable def pushRhs {n d : ℕ} (x₀ : Fin n → PV d) (v : PV d)
    (L δ lam : ℝ) (t : ℕ) : ℝ :=
  (n : ℝ) / 2 * pushOne (pushMean x₀ - v) / Real.sqrt ((t : ℝ) + 1) +
  L ^ 2 * (1 + Real.log ((t : ℝ) + 1)) / (2 * n * Real.sqrt ((t : ℝ) + 1)) +
  24 * L * (∑ j, pushOne (x₀ j)) / (δ * (1 - lam) * Real.sqrt ((t : ℝ) + 1)) +
  24 * d * L ^ 2 * (1 + Real.log t) / (δ * (1 - lam) * Real.sqrt ((t : ℝ) + 1))

-- [REPAIR] 第504行的网络平均值要求节点数 n>0。
def claim_2 : Prop :=
  ∀ (n B : ℕ), 0 < n → 0 < B → ∀ (G : PGraph n), pushConn G B →
    ∃ δ lam : ℝ, pushConstants G B δ lam ∧
      ∀ (d : ℕ) (f : Fin n → PV d → ℝ) (L : Fin n → ℝ), pushData f L →
      ∀ (x : ℕ → Fin n → PV d) (y : ℕ → Fin n → ℝ) (z g u : ℕ → Fin n → PV d),
        pushRun G f pushRate x y z g → pushWeighted z u →
        ∀ t, 1 ≤ t → ∀ (i : Fin n) (v : PV d), (∀ w, pushF f v ≤ pushF f w) →
          pushF f (u (t+1) i) - pushF f v ≤ pushRhs (x 0) v (∑ j, L j) δ lam t

-- Every interval of length twice the block size contains an aligned block.
theorem push_window (s B : ℕ) (hB : 0 < B) :
    ∃ k : ℕ, s ≤ k * B ∧ (k + 1) * B ≤ s + (B + B) := by
  refine ⟨s / B + 1, ?_⟩
  have hmod := Nat.mod_lt s hB
  have hdiv := Nat.div_add_mod' s B
  simp only [Nat.add_mul, Nat.one_mul]
  omega

-- A persistent reachable set gains a vertex on each such interval until full.
theorem push_full {n : ℕ} (R : ℕ → Finset (Fin n)) (D : ℕ)
    (h0 : (R 0).Nonempty) (hm : Monotone R)
    (hg : ∀ r, R r ≠ Finset.univ → ∃ i, i ∈ R (r + D) ∧ i ∉ R r) :
    R (n * D) = Finset.univ := by
  by_contra hbad
  have hcard : ∀ m : ℕ, m ≤ n → m < (R (m * D)).card := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa only [Nat.zero_mul] using Finset.card_pos.mpr h0
    | succ m ih =>
      intro h
      have hmn : m ≤ n := Nat.le_of_succ_le h
      have hne : R (m * D) ≠ Finset.univ := by
        intro he
        apply hbad
        apply Finset.eq_univ_of_forall
        intro i
        exact hm (Nat.mul_le_mul_right D hmn) (by rw [he]; exact Finset.mem_univ i)
      obtain ⟨i, hi, hnot⟩ := hg (m * D) hne
      rw [Nat.succ_mul]
      have hlt : R (m * D) ⊂ R (m * D + D) :=
        ⟨hm (Nat.le_add_right _ _), fun hsub => hnot (hsub hi)⟩
      exact Nat.lt_of_le_of_lt (ih hmn) (Finset.card_lt_card hlt)
  have hle : (R (n * D)).card ≤ n := by
    simpa only [Fintype.card_fin] using (R (n * D)).card_le_univ
  exact (hcard n le_rfl).not_ge hle

theorem push_spread {n B : ℕ} (hB : 0 < B) (t : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (x : ℕ → Fin n → ℝ) (h0 : ∃ i, 1 ≤ x 0 i)
    (hs : ∀ r i, c * x r i ≤ x (r + 1) i)
    (hg : ∀ k : ℕ, ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      ∃ u a b, k * B ≤ u ∧ u < (k + 1) * B ∧ a ∈ S ∧ b ∉ S ∧
        (t ≤ u → c * x (u - t) a ≤ x (u - t + 1) b))
    (i : Fin n) : c ^ (n * (B + B)) ≤ x (n * (B + B)) i := by
  classical
  let R (r : ℕ) := Finset.univ.filter fun j => c ^ r ≤ x r j
  have hr : ∀ r j, j ∈ R r ↔ c ^ r ≤ x r j := by
    intro r j
    simp [R]
  have hi : (R 0).Nonempty := by
    obtain ⟨j, hj⟩ := h0
    exact ⟨j, (hr 0 j).mpr (by rwa [pow_zero])⟩
  have hm : Monotone R := by
    apply monotone_nat_of_le_succ
    intro r j hj
    apply (hr (r + 1) j).mpr
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ((hr r j).mp hj) hc).trans (hs r j)
  have hstep : ∀ r, R r ≠ Finset.univ → ∃ j, j ∈ R (r + (B + B)) ∧ j ∉ R r := by
    intro r hne
    obtain ⟨k, hk, hk'⟩ := push_window (t + r) B hB
    obtain ⟨u, a, b, hu, hu', ha, hb, hab⟩ :=
      hg k (R r) (hi.mono (hm (Nat.zero_le r))) hne
    have ha' : a ∈ R (u - t) := hm (show r ≤ u - t by omega) ha
    have hb' : b ∈ R (u - t + 1) := by
      apply (hr _ _).mpr
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ((hr _ _).mp ha') hc).trans (hab (by omega))
    exact ⟨b, hm (show u - t + 1 ≤ r + (B + B) by omega) hb', hb⟩
  exact (hr _ _).mp (by rw [push_full R (B + B) hi hm hstep]; exact Finset.mem_univ i)

theorem push_weight {n : ℕ} (G : PGraph n) (t : ℕ) (j : Fin n) :
    0 < ((pushOut G t j).card : ℝ) := by
  have hj : j ∈ pushOut G t j := by simp [pushOut]
  exact_mod_cast Finset.card_pos.mpr ⟨j, hj⟩

theorem push_graph {n B : ℕ} (G : PGraph n) (hn : 0 < n) (hb : 0 < B)
    (hc : pushConn G B) :
    (∀ t i j, 0 ≤ pushMat G t i j) ∧ (∀ t j, ∑ i, pushMat G t i j = 1) ∧
    (∀ t i, 0 < pushMat G t i i) ∧
    ∃ K : ℕ, 0 < K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t i j, δ ≤ pushProd (pushMat G) t K i j := by
  have hm (t : ℕ) (i j : Fin n) : 0 ≤ pushMat G t i j := by
    simp only [pushMat, Matrix.of_apply]
    split
    · exact (inv_pos.mpr (push_weight G t j)).le
    · exact le_rfl
  have hs (t : ℕ) (j : Fin n) : ∑ i, pushMat G t i j = 1 := by
    simp only [pushMat, Matrix.of_apply, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (push_weight G t j).ne'
  let c : ℝ := 1 / (n : ℝ)
  have hcp : 0 < c := by unfold c; positivity
  have hw (t : ℕ) (j i : Fin n) (he : pushEdge G t j i) : c ≤ pushMat G t i j := by
    have hi : i ∈ pushOut G t j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩
    have hd : (pushOut G t j).card ≤ n := by
      simpa only [Fintype.card_fin] using (pushOut G t j).card_le_univ
    simp only [pushMat, Matrix.of_apply, ite_eq_left hi, ← one_div]
    exact one_div_le_one_div_of_le (push_weight G t j) (by exact_mod_cast hd)
  refine ⟨hm, hs, fun t i => hcp.trans_le (hw t i i (Or.inl rfl)),
    n * (B + B), Nat.mul_pos hn (Nat.add_pos_left hb _),
    c ^ (n * (B + B)), pow_pos hcp _, ?_⟩
  intro t i j
  let x (r : ℕ) (a : Fin n) := pushProd (pushMat G) t r a j
  have hx (r : ℕ) (a : Fin n) : 0 ≤ x r a := by
    induction r generalizing a with
    | zero =>
      simp only [x, pushProd, Matrix.one_apply]
      split <;> simp
    | succ r ih =>
      simp only [x, pushProd, Matrix.mul_apply]
      exact Finset.sum_nonneg fun b _ => mul_nonneg (hm _ _ _) (ih b)
  have hstep (r : ℕ) (a b : Fin n) (he : pushEdge G (t + r) a b) :
      c * x r a ≤ x (r + 1) b := by
    apply (mul_le_mul_of_nonneg_right (hw _ _ _ he) (hx r a)).trans
    simp only [x, pushProd, Matrix.mul_apply]
    exact Finset.single_le_sum (fun k _ => mul_nonneg (hm _ _ _) (hx r k)) (Finset.mem_univ a)
  refine push_spread hb t c hcp.le x ⟨j, ?_⟩ (fun r a => hstep r a a (Or.inl rfl)) ?_ i
  · simp [x, pushProd]
  · intro k S hne hprop
    obtain ⟨u, a, b, hu, hu', ha, hb', he⟩ := hc k S hne hprop
    refine ⟨u, a, b, hu, hu', ha, hb', fun htu => hstep _ a b ?_⟩
    rwa [Nat.add_sub_of_le htu]

theorem push_mix_bound {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → PV d)
    (b : ℝ) (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ j, ∑ i, A i j = b) :
    (∑ i, ‖∑ j, A i j • v j‖) ≤ b * ∑ j, ‖v j‖ := by
  calc
    _ ≤ ∑ i, ∑ j, A i j * ‖v j‖ := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun j _ => (norm_smul_of_nonneg (hA i j) _).le
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hb j]

theorem push_mix_zero {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → PV d)
    (δ : ℝ) (hA : ∀ i j, δ ≤ A i j) (hc : ∀ j, ∑ i, A i j = 1)
    (hz : ∑ j, v j = 0) :
    (∑ i, ‖∑ j, A i j • v j‖) ≤ (1 - (n : ℝ) * δ) * ∑ j, ‖v j‖ := by
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A i j - δ
  have hB : ∀ i j, 0 ≤ B i j := fun i j => sub_nonneg.mpr (hA i j)
  have hsum (j : Fin n) : ∑ i, B i j = 1 - (n : ℝ) * δ := by
    simp only [B, Matrix.of_apply, Finset.sum_sub_distrib, hc, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have heq (i : Fin n) : (∑ j, B i j • v j) = ∑ j, A i j • v j := by
    simp only [B, Matrix.of_apply, sub_smul, Finset.sum_sub_distrib,
      ← Finset.smul_sum, hz, smul_zero, sub_zero]
  simpa only [heq] using push_mix_bound B v _ hB hsum

theorem push_mix_apply {n d : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → PV d) (i : Fin n) :
    (∑ j, (A * B) i j • v j) = ∑ k, A i k • ∑ j, B k j • v j := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem push_mix_step {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y r : Fin n → PV d) (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ j, ∑ i, A i j = 1) :
    (∑ i, ‖(∑ j, A i j • x j) + r i - ∑ j, A i j • y j‖)
      ≤ (∑ j, ‖x j - y j‖) + ∑ i, ‖r i‖ := by
  calc
    _ ≤ ∑ i, (‖∑ j, A i j • (x j - y j)‖ + ‖r i‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [add_sub_right_comm]
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      have h := push_mix_bound A (fun j => x j - y j) 1 hA hc
      rw [one_mul] at h
      exact add_le_add h le_rfl

theorem push_mix_col {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ t j, ∑ i, M t i j = 1) (t s : ℕ) (j : Fin n) :
    ∑ i, pushProd M t s i j = 1 := by
  induction s with
  | zero => simp [pushProd, Matrix.one_apply]
  | succ s ih =>
    simp only [pushProd, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hc, one_mul, ih]

theorem push_mix_error {n d : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (u r : ℕ → Fin n → PV d) (a : ℕ → ℝ) (C : ℝ)
    (hM : ∀ t i j, 0 ≤ M t i j) (hc : ∀ t j, ∑ i, M t i j = 1)
    (hC : 0 ≤ C) (ham : Antitone a)
    (hs : ∀ t i, u (t+1) i = (∑ j, M t i j • u t j) + r t i)
    (hr : ∀ t, (∑ i, ‖r t i‖) ≤ C * a t) (t s : ℕ) :
    (∑ i, ‖u (t+s) i - ∑ j, pushProd M t s i j • u t j‖) ≤ (s : ℝ) * C * a t := by
  induction s with
  | zero => simp [pushProd, Matrix.one_apply, ite_smul]
  | succ s ih =>
    rw [show t + s.succ = (t+s)+1 from rfl]
    simp only [hs, pushProd, push_mix_apply]
    refine (push_mix_step (M (t+s)) (u (t+s))
      (fun i => ∑ j, pushProd M t s i j • u t j) (r (t+s)) (hM _) (hc _)).trans ?_
    calc
      _ ≤ (s : ℝ) * C * a t + C * a t :=
        add_le_add ih ((hr (t+s)).trans (mul_le_mul_of_nonneg_left
          (ham (Nat.le_add_right t s)) hC))
      _ = _ := by rw [Nat.cast_succ]; ring

theorem push_mix {n d : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (u r : ℕ → Fin n → PV d) (a : ℕ → ℝ) (C : ℝ) (K : ℕ) (δ : ℝ)
    (hn : 0 < n) (hM : ∀ t i j, 0 ≤ M t i j) (hc : ∀ t j, ∑ i, M t i j = 1)
    (hδ : 0 < δ) (hp : ∀ t i j, δ ≤ pushProd M t K i j)
    (hC : 0 ≤ C) (ham : Antitone a) (hz : ∀ t, ∑ j, u t j = 0)
    (hs : ∀ t i, u (t+1) i = (∑ j, M t i j • u t j) + r t i)
    (hr : ∀ t, (∑ i, ‖r t i‖) ≤ C * a t) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ t,
      (∑ i, ‖u (t+K) i‖) ≤ q * (∑ i, ‖u t i‖) + (K : ℝ) * C * a t := by
  have hpos : 0 < (n : ℝ) * δ := mul_pos (Nat.cast_pos.mpr hn) hδ
  refine ⟨max 0 (1 - (n : ℝ) * δ), le_max_left _ _,
    max_lt zero_lt_one (sub_lt_self _ hpos), ?_⟩
  intro t
  let w := fun i => ∑ j, pushProd M t K i j • u t j
  have hmain := push_mix_zero (pushProd M t K) (u t) δ (hp t)
    (push_mix_col M hc t K) (hz t)
  have herr := push_mix_error M u r a C hM hc hC ham hs hr t K
  calc
    _ ≤ ∑ i, (‖w i‖ + ‖u (t+K) i - w i‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := norm_add_le (w i) (u (t+K) i - w i)
      rw [add_comm, sub_add_cancel] at h
      exact h
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hmain.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _))) herr

-- A contraction after K steps suffices. Summing the shifted square inequality
-- over every starting time simultaneously accounts for all residue classes.
theorem push_block (E a : ℕ → ℝ) (K : ℕ) (C q : ℝ) (hK : 0 < K) (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hq1 : q < 1) (he : ∀ t, 0 ≤ E t) (ha : ∀ t, 0 ≤ a t)
    (_ham : Antitone a) (has : Summable fun t => a t ^ 2)
    (hs : ∀ t, E (t + K) ≤ q * E t + C * a t) : Summable fun t => E t ^ 2 := by
  have hr : 0 < 1 - q := sub_pos.mpr hq1
  have step (t : ℕ) :
      (1 - q) * E (K + t) ^ 2 ≤ q * (1 - q) * E t ^ 2 + C ^ 2 * a t ^ 2 := by
    rw [Nat.add_comm K t]
    have hpos := add_nonneg (mul_nonneg hq (he t)) (mul_nonneg hC (ha t))
    calc
      _ ≤ (1 - q) * (q * E t + C * a t) ^ 2 :=
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ (he _) hpos).2 (hs t)) hr.le
      _ ≤ _ := by
        linarith only [mul_nonneg hq (sq_nonneg ((1 - q) * E t - C * a t))]
  refine summable_of_sum_range_le (c :=
    ((1 - q) * (∑ t ∈ Finset.range K, E t ^ 2) + C ^ 2 * (∑' t, a t ^ 2)) /
      (1 - q) ^ 2) (fun t => sq_nonneg (E t)) ?_
  intro n
  have hnk : n < K + n := Nat.lt_add_of_pos_left hK
  have hprefix : (∑ t ∈ Finset.range n, E t ^ 2) ≤
      ∑ t ∈ Finset.range (K + n), E t ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnk.le)
      (fun t _ _ => sq_nonneg (E t))
  rw [Finset.sum_range_add (fun t => E t ^ 2) K n] at hprefix
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun t _ => step t)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have htail := has.sum_le_tsum (Finset.range n) (fun t _ => sq_nonneg (a t))
  apply (le_div_iff₀ (pow_pos hr 2)).2
  linarith only [mul_le_mul_of_nonneg_left hprefix hr.le, hsum,
    mul_le_mul_of_nonneg_left htail (sq_nonneg C)]

open Filter

theorem push_gap_index (a c gap : ℕ → ℝ) (ha : ∀ t, 0 < a t) (had : ¬ Summable a)
    (hc : BddBelow (Set.range c))
    (hstep : ∀ t, c (t+1) ≤ c t - a t * gap t)
    (n : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ m ≥ n, gap m < ε := by
  obtain ⟨b, hb⟩ := hc
  by_contra! h
  apply had
  refine (summable_nat_add_iff n).mp ?_
  refine summable_of_sum_range_le (c := (c n - b) / ε) (fun t => (ha (t+n)).le) ?_
  intro k
  have hk : (∑ t ∈ Finset.range k, a (t+n)) * ε ≤ c n - c (k+n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.succ_add, add_mul]
      linarith only [ih, hstep (k+n),
        mul_le_mul_of_nonneg_left (h (k+n) (Nat.le_add_left n k)) (ha (k+n)).le]
  exact (le_div_iff₀ hε).mpr (hk.trans (sub_le_sub_left (hb ⟨k+n, rfl⟩) _))

theorem push_fejer {d : ℕ} (F : PV d → ℝ) (x : ℕ → PV d) (a e : ℕ → ℝ)
    (hF : Continuous F) (hmin : ∃ v, ∀ w, F v ≤ F w) (ha : ∀ t, 0 < a t)
    (had : ¬ Summable a) (he : Summable e)
    (hs : ∀ t v, ‖x (t+1) - v‖ ^ 2 ≤ ‖x t - v‖ ^ 2 - a t * (F (x t) - F v) + e t) :
    ∃ v, (∀ w, F v ≤ F w) ∧ Tendsto x atTop (nhds v) := by
  let E (n : ℕ) := ∑ t ∈ Finset.range n, e t
  let c (v : PV d) (n : ℕ) := ‖x n - v‖ ^ 2 - E n
  have hE : Tendsto E atTop (nhds (∑' t, e t)) := he.hasSum.tendsto_sum_nat
  obtain ⟨M, hM⟩ := hE.bddAbove_range
  have hbound (n : ℕ) : E n ≤ M := hM ⟨n, rfl⟩
  have hlow (v : PV d) : BddBelow (Set.range (c v)) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨n, rfl⟩
    change -M ≤ ‖x n - v‖ ^ 2 - E n
    linarith only [hbound n, sq_nonneg ‖x n - v‖]
  have hstep (v : PV d) (t : ℕ) :
      c v (t+1) ≤ c v t - a t * (F (x t) - F v) := by
    unfold c E
    rw [Finset.sum_range_succ]
    linarith only [hs t v]
  have hanti (v : PV d) (hv : ∀ w, F v ≤ F w) : Antitone (c v) := by
    refine antitone_nat_of_succ_le fun t => (hstep v t).trans ?_
    exact sub_le_self _ (mul_nonneg (ha t).le (sub_nonneg.mpr (hv _)))
  obtain ⟨u, hu⟩ := hmin
  have hmem (n : ℕ) : x n ∈ Metric.closedBall u (Real.sqrt (c u 0 + M)) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply Real.le_sqrt_of_sq_le
    have hh : ‖x n - u‖ ^ 2 - E n ≤ c u 0 := hanti u hu (Nat.zero_le n)
    linarith only [hh, hbound n]
  have hgood (n : ℕ) : ∃ m ≥ n, F (x m) - F u < 1 / ((n : ℝ) + 1) :=
    push_gap_index a (c u) (fun m => F (x m) - F u) ha had (hlow u) (hstep u) n _
      (by positivity)
  choose ψ hψ hgap using hgood
  have hψtop : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ tendsto_id
  obtain ⟨v, _, φ, hφ, hv⟩ :=
    (isCompact_closedBall u (Real.sqrt (c u 0 + M))).tendsto_subseq
      (x := x ∘ ψ) (fun n => hmem (ψ n))
  have hzero : Tendsto (fun n => F (x (ψ n)) - F u) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => sub_nonneg.mpr (hu _))
      (fun n => (hgap n).le)
  have heq : F v - F u = 0 :=
    tendsto_nhds_unique (((hF.tendsto v).comp hv).sub_const (F u))
      (hzero.comp hφ.tendsto_atTop)
  have hopt (w : PV d) : F v ≤ F w := (sub_eq_zero.mp heq).le.trans (hu w)
  refine ⟨v, hopt, ?_⟩
  have hlim := (tendsto_atTop_ciInf (hanti v hopt) (hlow v)).add hE
  have hnorm : Tendsto (fun n => ‖x n - v‖) atTop
      (nhds (Real.sqrt ((⨅ n, c v n) + ∑' t, e t))) := by
    simpa only [c, sub_add_cancel, Real.sqrt_sq (norm_nonneg _)] using hlim.sqrt
  have hsub : Tendsto (fun n => ‖x (ψ (φ n)) - v‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hv
  have hz := tendsto_nhds_unique (hnorm.comp (hψtop.comp hφ.tendsto_atTop)) hsub
  rw [hz] at hnorm
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

-- Separate a boundary point from the open strict epigraph. Its vertical
-- component is positive, so the separator determines a subgradient.
theorem push_support {d : ℕ} (f : PV d → ℝ)
    (hf : ConvexOn ℝ Set.univ f) (x : PV d) : ∃ g, pushSub f x g := by
  have hc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have ho : IsOpen {p : PV d × ℝ | p.1 ∈ Set.univ ∧ f p.1 < p.2} := by
    simpa only [Set.mem_univ, true_and, Function.comp_apply] using
      (isOpen_lt (hc.comp (continuous_fst : Continuous (Prod.fst : PV d × ℝ → PV d)))
        continuous_snd)
  obtain ⟨l, hl⟩ := geometric_hahn_banach_point_open (x := (x, f x))
    hf.convex_strict_epigraph ho (by simp)
  let c := l (0, 1)
  let h : StrongDual ℝ (PV d) := l.comp (ContinuousLinearMap.inl ℝ (PV d) ℝ)
  have splitL (u : PV d) (r : ℝ) : l (u, r) = h u + r * c := by
    calc
      l (u, r) = l ((u, (0 : ℝ)) + r • ((0 : PV d), (1 : ℝ))) := by
        apply congrArg l
        apply Prod.ext <;> simp
      _ = h u + r * c := by
        change l _ = l (u, 0) + r * l (0, 1)
        rw [map_add, map_smul, smul_eq_mul]
  have hcpos : 0 < c := by
    have hz := hl (x, f x + 1) ⟨Set.mem_univ _, by dsimp; linarith⟩
    rw [splitL, splitL] at hz
    linarith
  let p := (InnerProductSpace.toDual ℝ (PV d)).symm h
  refine ⟨(-c⁻¹) • p, ?_⟩
  intro y
  apply le_of_not_gt
  intro hbad
  have hsep := hl (y, f x + ⟪(-c⁻¹) • p, y - x⟫) ⟨Set.mem_univ _, hbad⟩
  dsimp only [p] at hsep
  rw [splitL, splitL, real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
    map_sub] at hsep
  have hcancel : c⁻¹ * c = 1 := inv_mul_cancel₀ hcpos.ne'
  linarith only [hsep, congrArg (fun r : ℝ => r * (h y - h x)) hcancel]

theorem push_slope_bound {d : ℕ} (f : PV d → ℝ) (L : ℝ)
    (hf : ConvexOn ℝ Set.univ f) (hb : ∀ z g, pushSub f z g → ‖g‖ ≤ L)
    (x z g v : PV d) (hg : pushSub f z g) :
    f x - f v - 2 * L * ‖z - x‖ ≤ ⟪g, x - v⟫ := by
  obtain ⟨p, hp⟩ := push_support f hf x
  have hc (y : PV d) (hy : ‖y‖ ≤ L) :
      ⟪y, z - x⟫ ≤ L * ‖z - x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have hneg := hc (-p) (by rw [norm_neg]; exact hb _ _ hp)
  rw [inner_neg_left] at hneg
  have hsg := hg v
  rw [inner_sub_right] at hsg
  have hcx := hc g (hb _ _ hg)
  rw [inner_sub_right] at hcx ⊢
  linarith only [hp z, hneg, hsg, hcx]

theorem push_group_bound {n d : ℕ} (f : Fin n → PV d → ℝ) (L : Fin n → ℝ)
    (hf : pushData f L) (x : PV d) (z g : Fin n → PV d) (v : PV d)
    (hg : ∀ i, pushSub (f i) (z i) (g i)) :
    pushF f x - pushF f v - ∑ i, 2 * L i * ‖z i - x‖ ≤
      ⟪∑ i, g i, x - v⟫ := by
  unfold pushF
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, sum_inner]
  exact Finset.sum_le_sum fun i _ =>
    push_slope_bound (f i) (L i) (hf.1 i) (hf.2.2 i) x (z i) (g i) v (hg i)

theorem push_summable_product (a b : ℕ → ℝ) (ha : ∀ t, 0 < a t)
    (hb : ∀ t, 0 ≤ b t) (has : Summable fun t => a t ^ 2)
    (hbs : Summable fun t => b t ^ 2) : Summable fun t => a t * b t := by
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (ha t).le (hb t)) ?_ (has.add hbs)
  intro t
  nlinarith [sq_nonneg (a t - b t)]

theorem push_descent {n d : ℕ} (f : Fin n → PV d → ℝ) (L : Fin n → ℝ)
    (x : ℕ → PV d) (z g : ℕ → Fin n → PV d) (a : ℕ → ℝ)
    (hf : pushData f L) (ha : ∀ t, 0 < a t) (has : Summable fun t => a t ^ 2)
    (hg : ∀ t i, pushSub (f i) (z t i) (g t i))
    (hz : ∀ i, Summable fun t => ‖z t i - x t‖ ^ 2)
    (hx : ∀ t, x (t+1) = x t - (a t / (n : ℝ)) • ∑ i, g t i) :
    ∃ e : ℕ → ℝ, Summable e ∧ ∀ t v,
      ‖x (t+1) - v‖ ^ 2 ≤ ‖x t - v‖ ^ 2 -
        (2 / (n : ℝ) * a t) * (pushF f (x t) - pushF f v) + e t := by
  let R (t : ℕ) := ∑ i, 2 * L i * ‖z t i - x t‖
  have hR : Summable fun t => a t * R t := by
    have hprod : Summable fun t => ∑ i, 2 * L i * (a t * ‖z t i - x t‖) := by
      refine summable_sum (f := fun i t => 2 * L i * (a t * ‖z t i - x t‖)) ?_
      intro i _
      exact (push_summable_product a (fun t => ‖z t i - x t‖) ha
        (fun _ => norm_nonneg _) has (hz i)).mul_left _
    refine hprod.congr fun t => ?_
    dsimp only [R]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  let W := ∑ i, L i
  refine ⟨fun t => 2 / (n : ℝ) * (a t * R t) +
    a t ^ 2 * ((n : ℝ)⁻¹ ^ 2 * W ^ 2),
    (hR.mul_left _).add (has.mul_right _), ?_⟩
  intro t v
  have hb : ‖∑ i, g t i‖ ≤ W := by
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun i _ => hf.2.2 i _ _ (hg t i)
  have hs : 0 ≤ a t / (n : ℝ) := div_nonneg (ha t).le (Nat.cast_nonneg _)
  have hnorm : ‖(a t / (n : ℝ)) • ∑ i, g t i‖ ^ 2 ≤
      a t ^ 2 * ((n : ℝ)⁻¹ ^ 2 * W ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hs, mul_pow, div_eq_mul_inv, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _)) (sq_nonneg _)
  have hd : pushF f (x t) - pushF f v - R t ≤ ⟪∑ i, g t i, x t - v⟫ :=
    push_group_bound f L hf (x t) (z t) (g t) v (hg t)
  have hcross := mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs)
  rw [hx, sub_right_comm, norm_sub_sq_real, real_inner_comm, real_inner_smul_left]
  simp only [div_eq_mul_inv] at hcross hnorm ⊢
  linarith only [hcross, hnorm]

theorem push_mass {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (y : ℕ → Fin n → ℝ)
    (hc : ∀ t j, ∑ i, M t i j = 1) (y0 : ∀ i, y 0 i = 1)
    (hy : ∀ t i, y (t+1) i = ∑ j, M t i j * y t j) (t : ℕ) :
    ∑ i, y t i = (n : ℝ) := by
  induction t with
  | zero => simp [y0]
  | succ t ih =>
    simp only [hy t]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hc, one_mul, ih]

theorem push_y_pos {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (y : ℕ → Fin n → ℝ)
    (hm : ∀ t i j, 0 ≤ M t i j) (hd : ∀ t i, 0 < M t i i) (y0 : ∀ i, y 0 i = 1)
    (hy : ∀ t i, y (t+1) i = ∑ j, M t i j * y t j) (t : ℕ) (i : Fin n) :
    0 < y t i := by
  induction t generalizing i with
  | zero => simp [y0]
  | succ t ih =>
    rw [hy]
    exact (mul_pos (hd t i) (ih i)).trans_le
      (Finset.single_le_sum (f := fun j => M t i j * y t j)
        (fun j _ => mul_nonneg (hm t i j) (ih j).le) (Finset.mem_univ i))

theorem push_y_prod {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (y : ℕ → Fin n → ℝ)
    (hy : ∀ t i, y (t+1) i = ∑ j, M t i j * y t j) (t k : ℕ) :
    y (t+k) = Matrix.mulVec (pushProd M t k) (y t) := by
  have step (s : ℕ) : y (s+1) = Matrix.mulVec (M s) (y s) := funext (hy s)
  induction k with
  | zero => simp [pushProd]
  | succ k ih =>
    rw [Nat.add_succ, step, ih, Matrix.mulVec_mulVec, pushProd]

theorem push_y_lower {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (y : ℕ → Fin n → ℝ)
    (hs : ∀ t, ∑ i, y t i = (n : ℝ)) (hp : ∀ t i, 0 < y t i)
    (hy : ∀ t i, y (t+1) i = ∑ j, M t i j * y t j)
    (K : ℕ) (δ : ℝ) (hP : ∀ t i j, δ ≤ pushProd M t K i j) (t : ℕ) (i : Fin n) :
    δ * (n : ℝ) ≤ y (t + K) i := by
  rw [push_y_prod M y hy t K]
  change δ * (n : ℝ) ≤ ∑ j, pushProd M t K i j * y t j
  calc
    _ = ∑ j, δ * y t j := by rw [← Finset.mul_sum, hs]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hP t i j) (hp t j).le

theorem push_mean_step {n d : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x g : ℕ → Fin n → PV d) (a : ℕ → ℝ) (hc : ∀ t j, ∑ i, M t i j = 1)
    (hx : ∀ t i, x (t+1) i = (∑ j, M t i j • x t j) - a t • g t i) (t : ℕ) :
    pushMean (x (t+1)) = pushMean (x t) - (a t / (n : ℝ)) • ∑ i, g t i := by
  have hsum : (∑ i, ∑ j, M t i j • x t j) = ∑ j, x t j := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hc, one_smul]
  simp only [pushMean, hx, Finset.sum_sub_distrib, hsum, ← Finset.smul_sum, smul_sub,
    smul_smul, div_eq_mul_inv, mul_comm (a t)]

noncomputable def pushDev {n d : ℕ} (x : ℕ → Fin n → PV d) (y : ℕ → Fin n → ℝ)
    (t : ℕ) (i : Fin n) : PV d := x t i - y t i • pushMean (x t)

noncomputable def pushNoise {n d : ℕ} (g : ℕ → Fin n → PV d) (y : ℕ → Fin n → ℝ)
    (a : ℕ → ℝ) (t : ℕ) (i : Fin n) : PV d :=
  a t • (y (t+1) i • pushMean (g t) - g t i)

theorem push_dev_zero {n d : ℕ} (x : ℕ → Fin n → PV d) (y : ℕ → Fin n → ℝ)
    (hn : 0 < n) (hs : ∀ t, ∑ i, y t i = (n : ℝ)) (t : ℕ) :
    ∑ i, pushDev x y t i = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [pushDev, Finset.sum_sub_distrib, ← Finset.sum_smul, hs]
  simp only [pushMean,
    smul_smul, mul_inv_cancel₀ hn0, one_smul, sub_self]

theorem push_dev_mix {n d : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → PV d) (y : ℕ → Fin n → ℝ)
    (hy : ∀ t i, y (t+1) i = ∑ j, M t i j * y t j) (t : ℕ) (i : Fin n) :
    (∑ j, M t i j • pushDev x y t j) =
      (∑ j, M t i j • x t j) - y (t+1) i • pushMean (x t) := by
  simp only [pushDev, smul_sub, Finset.sum_sub_distrib, smul_smul, hy t, Finset.sum_smul]

theorem push_dev_step {n d : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → PV d) (y : ℕ → Fin n → ℝ) (g : ℕ → Fin n → PV d)
    (a : ℕ → ℝ) (hc : ∀ t j, ∑ i, M t i j = 1)
    (hy : ∀ t i, y (t+1) i = ∑ j, M t i j * y t j)
    (hx : ∀ t i, x (t+1) i = (∑ j, M t i j • x t j) - a t • g t i) (t : ℕ) (i : Fin n) :
    pushDev x y (t+1) i = (∑ j, M t i j • pushDev x y t j) + pushNoise g y a t i := by
  rw [push_dev_mix M x y hy, pushDev, push_mean_step M x g a hc hx, hx, pushNoise]
  unfold pushMean
  simp only [div_eq_mul_inv]
  module

theorem push_noise_bound {n d : ℕ} (g : ℕ → Fin n → PV d) (y : ℕ → Fin n → ℝ)
    (a : ℕ → ℝ) (L : Fin n → ℝ) (hn : 0 < n) (ha : ∀ t, 0 < a t)
    (hg : ∀ t i, ‖g t i‖ ≤ L i) (hs : ∀ t, ∑ i, y t i = (n : ℝ))
    (hp : ∀ t i, 0 < y t i) (t : ℕ) :
    (∑ i, ‖pushNoise g y a t i‖) ≤ (2 * ∑ i, L i) * a t := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm : (n : ℝ) * ‖pushMean (g t)‖ ≤ ∑ i, L i := by
    rw [pushMean, norm_smul_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ hn0, one_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hg t i)
  calc
    _ ≤ ∑ i, a t * (y (t+1) i * ‖pushMean (g t)‖ + L i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [pushNoise, norm_smul_of_nonneg (ha t).le]
      apply mul_le_mul_of_nonneg_left _ (ha t).le
      apply (norm_sub_le _ _).trans
      rw [norm_smul_of_nonneg (hp (t+1) i).le]
      exact add_le_add le_rfl (hg t i)
    _ = a t * ((n : ℝ) * ‖pushMean (g t)‖ + ∑ i, L i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hs]
    _ ≤ _ := by
      rw [mul_comm (2 * ∑ i, L i), two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (ha t).le

theorem push_z_bound {n d : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → PV d) (y : ℕ → Fin n → ℝ) (z : ℕ → Fin n → PV d)
    (hm : ∀ t i j, 0 ≤ M t i j) (hc : ∀ t j, ∑ i, M t i j = 1)
    (hy : ∀ t i, y (t+1) i = ∑ j, M t i j * y t j)
    (hz : ∀ t i, z t i = (y (t+1) i)⁻¹ • ∑ j, M t i j • x t j)
    (hp : ∀ t i, 0 < y t i) (t : ℕ) (i : Fin n) :
    y (t+1) i * ‖z t i - pushMean (x t)‖ ≤ ∑ j, ‖pushDev x y t j‖ := by
  have hh := push_mix_bound (M t) (pushDev x y t) 1 (hm t) (hc t)
  rw [one_mul] at hh
  rw [← norm_smul_of_nonneg (hp (t+1) i).le, smul_sub, hz,
    smul_inv_smul₀ (hp (t+1) i).ne', ← push_dev_mix M x y hy t i]
  exact (Finset.single_le_sum (f := fun k => ‖∑ j, M t k j • pushDev x y t j‖)
    (fun k _ => norm_nonneg _) (Finset.mem_univ i)).trans hh

theorem push_square_compare (D E b : ℕ → ℝ) (K : ℕ) (m : ℝ) (hm : 0 < m)
    (hD : ∀ t, 0 ≤ D t) (hb : ∀ t, m ≤ b (t+K))
    (he : ∀ t, b t * D t ≤ E t) (hs : Summable fun t => E t ^ 2) :
    Summable fun t => D t ^ 2 := by
  have hss : Summable fun t => E (t+K) ^ 2 := (summable_nat_add_iff K).mpr hs
  apply (summable_nat_add_iff K).mp
  refine Summable.of_nonneg_of_le (fun t => sq_nonneg _) ?_ (hss.mul_left (m⁻¹ ^ 2))
  intro t
  rw [← mul_pow]
  apply pow_le_pow_left₀ (hD _)
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hm).mpr (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (hb t) (hD _)).trans (he _))

theorem push_square_lim {d : ℕ} (z x : ℕ → PV d) (v : PV d)
    (hs : Summable fun t => ‖z t - x t‖ ^ 2) (hx : Tendsto x atTop (𝓝 v)) :
    Tendsto z atTop (𝓝 v) := by
  have h := hs.tendsto_atTop_zero.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h
  have hdiff : Tendsto (fun t => z t - x t) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr h
  simpa using hdiff.add hx

theorem push_agreement {n d : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → PV d) (y : ℕ → Fin n → ℝ)
    (z g : ℕ → Fin n → PV d) (a : ℕ → ℝ) (L : Fin n → ℝ)
    (hn : 0 < n) (ha : ∀ t, 0 < a t) (ham : Antitone a)
    (has : Summable fun t => a t ^ 2)
    (hm : ∀ t i j, 0 ≤ M t i j) (hc : ∀ t j, ∑ i, M t i j = 1)
    (hd : ∀ t i, 0 < M t i i) (K : ℕ) (hK : 0 < K) (δ : ℝ) (hδ : 0 < δ)
    (hP : ∀ t i j, δ ≤ pushProd M t K i j)
    (y0 : ∀ i, y 0 i = 1) (hy : ∀ t i, y (t+1) i = ∑ j, M t i j * y t j)
    (hz : ∀ t i, z t i = (y (t+1) i)⁻¹ • ∑ j, M t i j • x t j)
    (hx : ∀ t i, x (t+1) i = (∑ j, M t i j • x t j) - a t • g t i)
    (hg : ∀ t i, ‖g t i‖ ≤ L i) :
    ∀ i, Summable fun t => ‖z t i - pushMean (x t)‖ ^ 2 := by
  have hs := push_mass M y hc y0 hy
  have hp := push_y_pos M y hm hd y0 hy
  have hC : 0 ≤ 2 * ∑ i, L i :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => (norm_nonneg _).trans (hg 0 i))
  obtain ⟨q, hq, hq1, hmix⟩ := push_mix M (pushDev x y) (pushNoise g y a) a
    (2 * ∑ i, L i) K δ hn hm hc hδ hP hC ham (push_dev_zero x y hn hs)
    (push_dev_step M x y g a hc hy hx) (push_noise_bound g y a L hn ha hg hs hp)
  have hsum := push_block (fun t => ∑ i, ‖pushDev x y t i‖) a K
    ((K : ℝ) * (2 * ∑ i, L i)) q hK (mul_nonneg (Nat.cast_nonneg _) hC)
    hq hq1 (fun t => Finset.sum_nonneg fun i _ => norm_nonneg _) (fun t => (ha t).le)
    ham has hmix
  intro i
  apply push_square_compare (fun t => ‖z t i - pushMean (x t)‖)
    (fun t => ∑ j, ‖pushDev x y t j‖) (fun t => y (t+1) i) K
    (δ * n) (mul_pos hδ (Nat.cast_pos.mpr hn)) (fun t => norm_nonneg _) _
    (fun t => push_z_bound M x y z hm hc hy hz hp t i) hsum
  intro t
  rw [show t + K + 1 = t + 1 + K by omega]
  exact push_y_lower M y hs hp hy K δ hP (t+1) i

theorem prove_claim_1 : claim_1 := by
  intro n d B hn hb G hconn f L hf a ha ham had has x y z g run
  obtain ⟨y0, hy, hz, hx, hg⟩ := run
  obtain ⟨hm, hc, hd, K, hK, δ, hδ, hP⟩ := push_graph G hn hb hconn
  have hmean := push_mean_step (pushMat G) x g a hc hx
  have hsum := push_agreement (pushMat G) x y z g a L hn ha ham has hm hc hd K hK δ hδ hP
    y0 hy hz hx (fun t i => hf.2.2 i _ _ (hg t i))
  obtain ⟨e, he, hdesc⟩ := push_descent f L (fun t => pushMean (x t)) z g a
    hf ha has hg hsum hmean
  have hcont : Continuous (pushF f) := by
    unfold pushF
    exact continuous_finsetSum _ fun i _ =>
      continuousOn_univ.mp ((hf.1 i).continuousOn isOpen_univ)
  have hpos : 0 < (2 : ℝ) / n := by positivity
  obtain ⟨v, hv, hl⟩ := push_fejer (pushF f) (fun t => pushMean (x t))
    (fun t => 2 / (n : ℝ) * a t) e hcont hf.2.1 (fun t => mul_pos hpos (ha t))
    (fun h => had ((summable_mul_left_iff hpos.ne').mp h)) he hdesc
  exact ⟨v, hv, fun i => push_square_lim (fun t => z t i) (fun t => pushMean (x t))
    v (hsum i) hl⟩

def pushCG : PGraph 2 := fun _ _ _ => true

theorem pushCG_conn : pushConn pushCG 1 := by
  intro k S hS hsub
  obtain ⟨j, hj⟩ := hS
  have hex : ∃ i, i ∉ S := by
    by_contra! hin
    exact hsub (Finset.eq_univ_of_forall hin)
  obtain ⟨i, hi⟩ := hex
  exact ⟨k, j, i, by simp, by simp, hj, hi, Or.inr rfl⟩

theorem pushCG_entry (t : ℕ) (i j : Fin 2) : pushMat pushCG t i j = (2 : ℝ)⁻¹ := by
  simp [pushMat, pushOut, pushCG]

theorem pushCG_avg (t : ℕ) (i : Fin 2) (x : PV 1) :
    (∑ j, pushMat pushCG t i j • x) = x := by
  rw [Fin.sum_univ_two, pushCG_entry, pushCG_entry, ← add_smul]
  norm_num

noncomputable def pushCF (_i : Fin 2) (x : PV 1) : ℝ := |x 0 - 100000|

noncomputable def pushCM : PV 1 := EuclideanSpace.single 0 100000

theorem pushCF_min (v : PV 1) : pushF pushCF pushCM ≤ pushF pushCF v := by
  simp only [pushF, Fin.sum_univ_two, pushCF, pushCM, EuclideanSpace.single,
    PiLp.single_eq_same, sub_self, abs_zero, add_zero]
  exact add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem pushCF_data : pushData pushCF (fun _ => 1) := by
  refine ⟨?_, ⟨pushCM, pushCF_min⟩, ?_⟩
  · intro i
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [pushCF, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have he : a * x 0 + b * y 0 - 100000 =
        a * (x 0 - 100000) + b * (y 0 - 100000) := by linarith
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  · intro i x g hg
    have h : pushCF i x + ⟪g, (x + g) - x⟫ ≤ pushCF i (x + g) := hg (x + g)
    rw [add_sub_cancel_left x g, real_inner_self_eq_norm_sq g] at h
    have hnorm : ‖g‖ = |g 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
        Real.norm_eq_abs]
    have hb : pushCF i (x + g) ≤ pushCF i x + ‖g‖ := by
      rw [hnorm]
      simp only [pushCF, PiLp.add_apply]
      rw [add_sub_right_comm]
      exact abs_add_le _ _
    nlinarith [sq_nonneg (‖g‖ - 1)]

noncomputable def pushCgrad (x : PV 1) : PV 1 :=
  EuclideanSpace.single 0 (if x 0 ≤ 100000 then -1 else 1)

theorem pushCgrad_sub (i : Fin 2) (x : PV 1) : pushSub (pushCF i) x (pushCgrad x) := by
  intro v
  unfold pushCgrad pushCF
  rw [EuclideanSpace.inner_single_left, PiLp.sub_apply]
  simp only [conj_trivial]
  split <;> rename_i h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [neg_le_abs (v 0 - 100000)]
  · rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp h).le)]
    linarith [le_abs_self (v 0 - 100000)]

noncomputable def pushCX (a : ℕ → ℝ) : ℕ → PV 1
  | 0 => 0
  | t + 1 => pushCX a t - a t • pushCgrad (pushCX a t)

theorem pushCX_run (a : ℕ → ℝ) :
    pushRun pushCG pushCF a (fun t _ => pushCX a t) (fun _ _ => 1)
      (fun t _ => pushCX a t) (fun t _ => pushCgrad (pushCX a t)) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, fun _ i => pushCgrad_sub i _⟩
  · intro t i
    norm_num [Fin.sum_univ_two, pushCG_entry]
  · intro t i
    rw [pushCG_avg, inv_one, one_smul]
  · intro t i
    rw [pushCG_avg]
    rfl

noncomputable def pushCU : ℕ → PV 1
  | 0 => 0
  | t + 1 => (pushS (t+1))⁻¹ • (pushRate t • pushCX pushRate t + pushS t • pushCU t)

theorem pushCU_weighted : pushWeighted (n := 2)
    (fun t _ => pushCX pushRate t) (fun t _ => pushCU t) := by
  intro t i
  rfl

theorem pushCU_bounds : 0 ≤ pushCU 2 0 ∧ pushCU 2 0 ≤ 1 := by
  have hr : 0 < pushRate 1 := by unfold pushRate; positivity
  have h₀ : pushCU 1 = 0 := by simp [pushCU, pushCX]
  have hs : pushS 2 = 1 + pushRate 1 := by
    rw [pushS, Finset.sum_range_succ, Finset.sum_range_one]
    simp [pushRate]
  have hx : pushCX pushRate 1 0 = 1 := by
    norm_num [pushCX, pushRate, pushCgrad, EuclideanSpace.single]
  have hu : pushCU 2 0 = pushRate 1 / (1 + pushRate 1) := by
    rw [show pushCU 2 = (pushS 2)⁻¹ •
      (pushRate 1 • pushCX pushRate 1 + pushS 1 • pushCU 1) from rfl]
    rw [h₀, smul_zero, add_zero, hs, PiLp.smul_apply, PiLp.smul_apply, hx]
    rw [smul_eq_mul, smul_eq_mul, mul_one, div_eq_inv_mul]
  rw [hu]
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem pushCU_gap :
    199998 ≤ pushF pushCF (pushCU 2) - pushF pushCF pushCM := by
  have hu := pushCU_bounds.2
  simp only [pushF, Fin.sum_univ_two, pushCF, pushCM, EuclideanSpace.single,
    PiLp.single_eq_same, sub_self, abs_zero, add_zero, sub_zero]
  linarith [neg_le_abs (pushCU 2 0 - 100000)]

theorem pushCRhs_upper {δ lam : ℝ} (hc : pushConstants pushCG 1 δ lam) :
    pushRhs (fun _ : Fin 2 => pushCX pushRate 0) pushCM 2 δ lam 1 ≤ 103842 := by
  have hd : 1 / 4 ≤ δ := by
    have hd₀ := hc.1
    norm_num at hd₀
    exact hd₀
  have hl : lam ≤ 9 / 10 := by
    have hl₀ : lam ≤ Real.sqrt (3 / 4) := by
      rw [Real.sqrt_eq_rpow]
      have hl₁ := hc.2.1
      norm_num at hl₁ ⊢
      exact hl₁
    exact hl₀.trans ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
  have hs : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hD : 1 / 40 ≤ δ * (1 - lam) * Real.sqrt 2 := by
    calc
      (1 : ℝ) / 40 = 1 / 4 * (1 / 10) * 1 := by norm_num
      _ ≤ δ * (1 - lam) * Real.sqrt 2 := by
        have hp : 0 ≤ δ := by linarith
        have hq : 1 / 10 ≤ 1 - lam := by linarith
        exact mul_le_mul (mul_le_mul hd hq (by norm_num) hp) hs (by norm_num)
          (mul_nonneg hp (by linarith))
  have h₁ : 100000 / Real.sqrt 2 ≤ 100000 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h₂ : 4 * (1 + Real.log 2) / (4 * Real.sqrt 2) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr
      (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)])
  have h₃ : 96 / (δ * (1 - lam) * Real.sqrt 2) ≤ 3840 :=
    (div_le_iff₀ (by linarith : 0 < δ * (1 - lam) * Real.sqrt 2)).mpr (by linarith)
  norm_num [pushRhs, pushOne, pushMean, pushCX, pushCM, EuclideanSpace.single,
    Fin.sum_univ_two, Fin.sum_univ_one]
  linarith

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  obtain ⟨δ, lam, hc, hr⟩ := h 2 1 (by decide) (by decide) pushCG pushCG_conn
  have ht := hr 1 pushCF (fun _ => 1) pushCF_data (fun t _ => pushCX pushRate t)
    (fun _ _ => 1) (fun t _ => pushCX pushRate t) (fun t _ => pushCgrad (pushCX pushRate t))
    (fun t _ => pushCU t) (pushCX_run pushRate) pushCU_weighted
    1 le_rfl 0 pushCM pushCF_min
  rw [show (∑ _j : Fin 2, (1 : ℝ)) = 2 by simp] at ht
  exact (by norm_num : ¬ (199998 : ℝ) ≤ 103842)
    (pushCU_gap.trans (ht.trans (pushCRhs_upper hc)))

-- Nonemptiness of the region for the graph constants is independent of the rate estimate.
theorem pushCG_constants : pushConstants pushCG 1 1 0 := by
  refine ⟨by norm_num, Real.rpow_nonneg (by norm_num) _, le_rfl, zero_lt_one,
    fun _ => ⟨rfl, le_min (Real.rpow_nonneg (by norm_num) _) ?_⟩⟩
  exact Real.iSup_nonneg fun t =>
    LinearMap.singularValues_nonneg (Matrix.toEuclideanLin (pushMat pushCG t)) 1

-- At this particular test point the squared Euclidean term alone would suffice.
theorem pushCU_squared_check :
    pushF pushCF (pushCU 2) - pushF pushCF pushCM ≤
      (2 : ℝ) / 2 * ‖pushMean (fun _ : Fin 2 => pushCX pushRate 0) - pushCM‖ ^ 2 /
        Real.sqrt 2 := by
  have hu := pushCU_bounds
  have hgap : pushF pushCF (pushCU 2) - pushF pushCF pushCM ≤ 200000 := by
    simp only [pushF, Fin.sum_univ_two, pushCF, pushCM, EuclideanSpace.single,
      PiLp.single_eq_same, sub_self, abs_zero, add_zero, sub_zero]
    rw [abs_of_nonpos (by linarith [hu.2] : pushCU 2 0 - 100000 ≤ 0)]
    linarith [hu.1]
  refine hgap.trans ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [pushMean, pushCX, pushCM, EuclideanSpace.single, Fin.sum_univ_one]
  have hsq : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

end Audit.A11407
