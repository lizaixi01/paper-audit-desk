import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Ultrafilter
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11423

open Filter Topology
open scoped BigOperators RealInnerProductSpace

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Lines 331–349. Edges are exactly the pairs with positive weight.
-- The cut condition is the path condition applied to the set of reachable nodes.
-- [REPAIR] N > 0 is implicit in 1/sqrt(N) and the N agents (lines 302–308, 333).
structure FlGraph (n : ℕ) where
  size : 0 < n
  a : Fin n → Fin n → ℝ
  nn : ∀ i j, 0 ≤ a i j
  symm : ∀ i j, a i j = a j i
  conn : ∀ S : Set (Fin n), S.Nonempty → Sᶜ.Nonempty → ∃ i ∈ S, ∃ j ∉ S, 0 < a i j

noncomputable def FlGraph.lap (G : FlGraph n) (x : Fin n → E) (i : Fin n) : E :=
  ∑ j, G.a i j • (x i - x j)

noncomputable def FlGraph.aug (G : FlGraph n) (x : Fin n → E) (i : Fin n) : E :=
  G.lap x i + ∑ j, x j

noncomputable def flDot (x y : Fin n → E) : ℝ := ∑ i, ⟪x i, y i⟫

-- [REPAIR] Implicit convention, lines 384–399 and 980–987. Feasibility here
-- means the stated optimizer exists. Mere nonemptiness of the domain would
-- not define the target. The gradient specifies the full Fréchet derivative.
structure FlCost (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  f : Fin n → E → ℝ
  g : Fin n → E → E
  z : E
  grad : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x
  cvx : ∀ i, ConvexOn ℝ Set.univ (f i)
  strict : StrictConvexOn ℝ Set.univ (fun u => ∑ i, f i u)
  opt : ∀ u, ∑ i, f i z ≤ ∑ i, f i u

noncomputable def FlCost.gap (P : FlCost n E) (i : Fin n) (u : E) : ℝ :=
  P.f i u - P.f i P.z - ⟪P.g i P.z, u - P.z⟫

-- [REPAIR] Equivalent coordinates, lines 331–349 and 384–387. The nodes
-- are Fin n and E ranges over all finite-dimensional real inner-product
-- spaces, in particular every Euclidean space in the paper.
-- [REPAIR] Solution convention, lines 412–422 and 978–987. Convergence
-- is quantified over every forward solution of (3) on [0,∞), with a right
-- derivative at zero.
-- [REPAIR] Extra conclusion, lines 412–422 and 983–987. For every allowed
-- initial pair there exists a solution defined for all nonnegative times.
-- The initial values are unrestricted except for the displayed sum.
-- Lines 396–399 also give uniqueness of the attained minimum.
def claim_1 : Prop :=
  ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (G : FlGraph n) (P : FlCost n E) (a b : ℝ),
    0 < a → 0 < b →
    (∀ u, (∀ z, ∑ i, P.f i u ≤ ∑ i, P.f i z) → u = P.z) ∧
    (∀ x₀ v₀ : Fin n → E, (∑ i, v₀ i) = 0 →
      ∃ x v : ℝ → Fin n → E, x 0 = x₀ ∧ v 0 = v₀ ∧
      ∀ t, 0 ≤ t → ∀ i,
        HasDerivWithinAt (fun s => v s i)
          ((a * b) • G.lap (x t) i) (Set.Ici 0) t ∧
        HasDerivWithinAt (fun s => x s i)
          ((-a) • P.g i (x t i) - b • G.lap (x t) i - v t i) (Set.Ici 0) t) ∧
    ∀ x v : ℝ → Fin n → E, (∑ i, v 0 i) = 0 →
      (∀ t, 0 ≤ t → ∀ i,
        HasDerivWithinAt (fun s => v s i)
          ((a * b) • G.lap (x t) i) (Set.Ici 0) t ∧
        HasDerivWithinAt (fun s => x s i)
          ((-a) • P.g i (x t i) - b • G.lap (x t) i - v t i) (Set.Ici 0) t) →
      ∀ i, Tendsto (fun t => x t i) atTop (𝓝 P.z)

noncomputable def FlCost.delta (P : FlCost n E) (y : Fin n → E) (i : Fin n) : E :=
  P.g i (y i + P.z) - P.g i P.z

noncomputable def FlCost.loss (P : FlCost n E) (y : Fin n → E) : ℝ :=
  ∑ i, P.gap i (y i + P.z)

noncomputable def FlCost.diss (P : FlCost n E) (G : FlGraph n) (a b : ℝ)
    (y : Fin n → E) : ℝ :=
  2 * (a * P.loss y + b * flDot y (G.lap y))

noncomputable def FlCost.vel (P : FlCost n E) (G : FlGraph n) (a b : ℝ)
    (y w : Fin n → E) : Fin n → E :=
  (-a) • P.delta y - b • G.lap y - w

noncomputable def FlCost.energy (P : FlCost n E) (B : (Fin n → E) →L[ℝ] (Fin n → E))
    (a b : ℝ) (x v : Fin n → E) : ℝ :=
  let y := fun i => x i - P.z
  let w := fun i => v i + a • P.g i P.z
  flDot y y + flDot (B w) w / (a * b)

noncomputable def flEnergy (B : (Fin n → E) →L[ℝ] (Fin n → E)) (a b : ℝ)
    (y w : ℝ → Fin n → E) (t : ℝ) : ℝ :=
  flDot (y t) (y t) + flDot (B (w t)) (w t) / (a * b)

theorem FlGraph.lap_sum (G : FlGraph n) (x : Fin n → E) : ∑ i, G.lap x i = 0 := by
  simp only [FlGraph.lap, smul_sub, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [G.symm]

-- Pair opposite orientations of each edge.
theorem FlGraph.lap_pair (G : FlGraph n) (x y : Fin n → E) :
    2 * flDot x (G.lap y) = ∑ i, ∑ j, G.a i j * ⟪x i - x j, y i - y j⟫ := by
  let f := fun i j => G.a i j * ⟪x i, y i - y j⟫
  have hf : flDot x (G.lap y) = ∑ i, ∑ j, f i j := by
    simp only [flDot, FlGraph.lap, inner_sum, real_inner_smul_right, f]
  have hf' : flDot x (G.lap y) = ∑ i, ∑ j, f j i := hf.trans Finset.sum_comm
  rw [two_mul, congrArg₂ (· + ·) hf hf']
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [f]
  rw [G.symm j i, ← neg_sub (y i) (y j), inner_neg_right, ← mul_add,
    ← sub_eq_add_neg, inner_sub_left]

theorem FlGraph.lap_nn (G : FlGraph n) (x : Fin n → E) : 0 ≤ flDot x (G.lap x) := by
  apply nonneg_of_mul_nonneg_right _ (zero_lt_two : (0 : ℝ) < 2)
  rw [G.lap_pair]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (G.nn i j) real_inner_self_nonneg

theorem FlGraph.lap_zero (G : FlGraph n) (x : Fin n → E)
    (h : flDot x (G.lap x) = 0) : ∃ z, ∀ i, x i = z := by
  let k : Fin n := ⟨0, G.size⟩
  refine ⟨x k, fun l => ?_⟩
  by_contra hl
  obtain ⟨i, hi, j, hj, hij⟩ := G.conn {i | x i = x k} ⟨k, rfl⟩ ⟨l, hl⟩
  have hz := (G.lap_pair x x).symm
  rw [h, mul_zero] at hz
  have hn (u v : Fin n) : 0 ≤ G.a u v * ⟪x u - x v, x u - x v⟫ :=
    mul_nonneg (G.nn u v) real_inner_self_nonneg
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ => Finset.sum_nonneg fun v _ => hn u v)).mp hz i (Finset.mem_univ _)
  have hedge := (Finset.sum_eq_zero_iff_of_nonneg
    (fun v _ => hn i v)).mp hrow j (Finset.mem_univ _)
  have heq : x i = x j :=
    sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp hedge).resolve_left hij.ne'))
  exact hj (heq.symm.trans hi)

theorem FlGraph.aug_pair (G : FlGraph n) (x y : Fin n → E) :
    flDot x (G.aug y) = flDot x (G.lap y) + ⟪∑ i, x i, ∑ i, y i⟫ := by
  simp only [flDot, FlGraph.aug, inner_add_right, Finset.sum_add_distrib, sum_inner]

theorem FlGraph.aug_symm (G : FlGraph n) (x y : Fin n → E) :
    flDot x (G.aug y) = flDot (G.aug x) y := by
  have h : flDot (G.aug x) y = flDot y (G.aug x) :=
    Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  rw [h, G.aug_pair, G.aug_pair, real_inner_comm (∑ i, y i) (∑ i, x i)]
  apply congrArg (· + _)
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [G.lap_pair, G.lap_pair]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm]

theorem FlGraph.aug_pos (G : FlGraph n) (x : Fin n → E) (h : x ≠ 0) :
    0 < flDot x (G.aug x) := by
  rw [G.aug_pair]
  by_contra! hn
  have hl := G.lap_nn x
  obtain ⟨z, hz⟩ := G.lap_zero x (le_antisymm
    ((le_add_of_nonneg_right real_inner_self_nonneg).trans hn) hl)
  have hs : (∑ i, x i) = 0 :=
    real_inner_self_nonpos.mp ((le_add_of_nonneg_left hl).trans hn)
  simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ] at hs
  have hzero : z = 0 := (smul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr G.size.ne')
  exact h (funext fun i => (hz i).trans hzero)

theorem fl_dot_comm (x y : Fin n → E) : flDot x y = flDot y x :=
  Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

theorem fl_dot_add (x y z : Fin n → E) : flDot x (y + z) = flDot x y + flDot x z := by
  simp only [flDot, Pi.add_apply, inner_add_right, Finset.sum_add_distrib]

theorem fl_dot_sub (x y z : Fin n → E) : flDot x (y - z) = flDot x y - flDot x z := by
  simp only [flDot, Pi.sub_apply, inner_sub_right, Finset.sum_sub_distrib]

theorem fl_dot_smul (x y : Fin n → E) (r : ℝ) : flDot x (r • y) = r * flDot x y := by
  simp only [flDot, Pi.smul_apply, real_inner_smul_right, Finset.mul_sum]

theorem fl_dot_nn (x : Fin n → E) : 0 ≤ flDot x x := by
  simp only [flDot, real_inner_self_eq_norm_sq]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem fl_dot_le (x : Fin n → E) (i : Fin n) : ‖x i‖ ^ 2 ≤ flDot x x := by
  simp only [flDot, real_inner_self_eq_norm_sq]
  exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem fl_dot_deriv {x y : ℝ → Fin n → E} {u v : Fin n → E} {t : ℝ}
    (hx : HasDerivWithinAt x u (Set.Ici 0) t) (hy : HasDerivWithinAt y v (Set.Ici 0) t) :
    HasDerivWithinAt (fun s => flDot (x s) (y s))
      (flDot (x t) v + flDot u (y t)) (Set.Ici 0) t := by
  unfold flDot
  rw [← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum (fun i _ =>
    ((hasDerivWithinAt_pi.mp hx) i).inner ℝ ((hasDerivWithinAt_pi.mp hy) i))

theorem FlGraph.lap_add (G : FlGraph n) (x y : Fin n → E) :
    G.lap (x + y) = G.lap x + G.lap y := by
  funext i
  simp only [FlGraph.lap, Pi.add_apply, add_sub_add_comm, smul_add, Finset.sum_add_distrib]

theorem FlGraph.lap_smul (G : FlGraph n) (r : ℝ) (x : Fin n → E) :
    G.lap (r • x) = r • G.lap x := by
  funext i
  simp only [FlGraph.lap, Pi.smul_apply, ← smul_sub, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem FlGraph.lap_shift (G : FlGraph n) (x : Fin n → E) (z : E) :
    G.lap (fun i => x i - z) = G.lap x := by
  funext i
  simp only [FlGraph.lap, sub_sub_sub_cancel_right]

noncomputable def FlGraph.A (G : FlGraph n) : (Fin n → E) →ₗ[ℝ] (Fin n → E) where
  toFun := G.aug
  map_add' x y := by
    funext i
    simp only [FlGraph.aug, G.lap_add, Pi.add_apply, Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' r x := by
    funext i
    simp only [FlGraph.aug, G.lap_smul, Pi.smul_apply, RingHom.id_apply, smul_add,
      Finset.smul_sum]

theorem FlGraph.inverse [FiniteDimensional ℝ E] (G : FlGraph n)
    :
    ∃ B : (Fin n → E) →L[ℝ] (Fin n → E), ∀ w, G.aug (B w) = w := by
  have hi : Function.Injective (G.A (E := E)) := by
    intro x y h
    by_contra hne
    have hc := G.aug_pos (x - y) (sub_ne_zero.mpr hne)
    have he : G.aug (x - y) = 0 := (map_sub G.A x y).trans (sub_eq_zero.mpr h)
    simp [he, flDot] at hc
  let T := LinearEquiv.ofInjectiveEndo (G.A (E := E)) hi
  exact ⟨T.symm.toLinearMap.toContinuousLinearMap, fun w => T.apply_symm_apply w⟩

theorem fl_sum_constant (w : ℝ → Fin n → E)
    (hw : ∀ t, 0 ≤ t → ∃ u, HasDerivWithinAt w u (Set.Ici 0) t ∧ ∑ i, u i = 0)
    (hz : ∑ i, w 0 i = 0) (t : ℝ) (ht : 0 ≤ t) : ∑ i, w t i = 0 := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun r => ∑ i, w r i) 0 (Set.Ici 0) s := by
    intro s hs
    obtain ⟨u,hu,he⟩ := hw s hs
    rw [← he]
    exact HasDerivWithinAt.fun_sum fun i _ => hasDerivWithinAt_pi.mp hu i
  have hcont : ContinuousOn (fun r => ∑ i, w r i) (Set.Icc 0 t) :=
    fun r hr => (hd r hr.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  exact (constant_of_has_deriv_right_zero hcont
    (fun s hs => (hd s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1))
    t ⟨ht,le_rfl⟩).trans hz

-- L + 11ᵀ agrees with L on the zero-sum space and is invertible on all states.
theorem FlGraph.lap_comm (G : FlGraph n) (x y : Fin n → E) :
    flDot x (G.lap y) = flDot y (G.lap x) := by
  have ha := G.aug_symm x y
  rw [fl_dot_comm (G.aug x), G.aug_pair, G.aug_pair,
    real_inner_comm (∑ i, y i) (∑ i, x i)] at ha
  exact add_right_cancel ha

theorem fl_inverse_lap (G : FlGraph n) (B : (Fin n → E) →L[ℝ] (Fin n → E))
    (hb : ∀ w, G.aug (B w) = w)
    (w : Fin n → E) (hw : ∑ i, w i = 0) : G.lap (B w) = w := by
  have h : ∑ i, G.aug (B w) i = 0 := by rw [hb, hw]
  simp only [FlGraph.aug, Finset.sum_add_distrib, G.lap_sum, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at h
  have hz : ∑ i, B w i = 0 :=
    (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr G.size.ne')
  funext i
  simpa only [FlGraph.aug, hz, add_zero] using congrFun (hb w) i

theorem fl_inverse_comm (G : FlGraph n) (B : (Fin n → E) →L[ℝ] (Fin n → E))
    (hb : ∀ w, G.aug (B w) = w)
    (x y : Fin n → E) : flDot (B x) y = flDot (B y) x := by
  have h := G.aug_symm (B x) (B y)
  rw [hb, hb, fl_dot_comm x] at h
  exact h

theorem fl_dual_deriv (G : FlGraph n) (B : (Fin n → E) →L[ℝ] (Fin n → E))
    (hb : ∀ w, G.aug (B w) = w)
    (w : ℝ → Fin n → E) (t k : ℝ) (y : Fin n → E)
    (hw : ∑ i, w t i = 0)
    (hd : HasDerivWithinAt w (k • G.lap y) (Set.Ici 0) t) :
    HasDerivWithinAt (fun s => flDot (B (w s)) (w s)) (2 * k * flDot y (w t)) (Set.Ici 0) t := by
  have hq := fl_dot_deriv (B.hasFDerivAt.comp_hasDerivWithinAt t hd) hd
  simp only [Function.comp_apply] at hq
  rw [fl_inverse_comm G B hb (k • G.lap y), fl_dot_smul, G.lap_comm,
    fl_inverse_lap G B hb _ hw, ← two_mul, ← mul_assoc] at hq
  exact hq

-- Complete the square in the Laplacian form to control upward motion of the
-- squared distance. No estimate on the norm of a gradient is required.
theorem fl_cross (G : FlGraph n) (B : (Fin n → E) →L[ℝ] (Fin n → E))
    (hb : ∀ w, G.aug (B w) = w)
    (w y : Fin n → E) (b : ℝ) (hw : ∑ i, w i = 0) :
    0 ≤ flDot (B w) w + 2 * b * flDot y w + b^2 * flDot y (G.lap y) := by
  have h := G.lap_nn (B w + b • y)
  have hL := fl_inverse_lap G B hb w hw
  rw [G.lap_add, G.lap_smul, hL, fl_dot_add, fl_dot_smul,
    fl_dot_comm _ w, fl_dot_add, fl_dot_smul, fl_dot_comm w,
    fl_dot_comm w y, fl_dot_comm _ (G.lap y), fl_dot_add, fl_dot_smul,
    fl_dot_comm (G.lap y), G.lap_comm, hL, fl_dot_comm (G.lap y)] at h
  linarith only [h]

theorem FlCost.stat (P : FlCost n E) : ∑ i, P.g i P.z = 0 := by
  have hd : HasFDerivAt (fun x => ∑ i, P.f i x) (innerSL ℝ (∑ i, P.g i P.z)) P.z := by
    rw [map_sum]
    exact HasFDerivAt.fun_sum fun i _ => P.grad i P.z
  have hm : IsLocalMin (fun x => ∑ i, P.f i x) P.z := Eventually.of_forall P.opt
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  exact congrArg (fun L : E →L[ℝ] ℝ => L (∑ i, P.g i P.z)) (hm.hasFDerivAt_eq_zero hd)

-- Take the right derivative along the segment from x to y.
theorem FlCost.support (P : FlCost n E) (i : Fin n) (x y : E) :
    ⟪P.g i x, y - x⟫ ≤ P.f i y - P.f i x := by
  refine le_of_tendsto ((P.grad i x).hasLineDerivAt (y - x)).tendsto_slope_zero_right ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hc := (P.cvx i).2 (Set.mem_univ x) (Set.mem_univ y)
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
  have he : (1 - t) • x + t • y = x + t • (y - x) := by
    rw [sub_smul, one_smul, smul_sub, sub_add_eq_add_sub, add_sub_assoc]
  rw [he, smul_eq_mul, smul_eq_mul] at hc
  rw [smul_eq_mul, inv_mul_le_iff₀ ht.1]
  linarith only [hc]

theorem FlCost.gap_nn (P : FlCost n E) (i : Fin n) (u : E) : 0 ≤ P.gap i u :=
  sub_nonneg.mpr (P.support i P.z u)

theorem FlCost.gap_le (P : FlCost n E) (i : Fin n) (u : E) :
    P.gap i u ≤ ⟪u - P.z, P.g i u - P.g i P.z⟫ := by
  rw [FlCost.gap, real_inner_comm (P.g i u - P.g i P.z), inner_sub_left]
  refine sub_le_sub ?_ le_rfl
  rw [← neg_sub P.z u, inner_neg_right]
  simpa only [neg_sub] using neg_le_neg (P.support i u P.z)

theorem FlCost.gap_pos (P : FlCost n E) (u : E) (hu : u ≠ P.z) :
    0 < ∑ i, P.gap i u := by
  simp only [FlCost.gap, Finset.sum_sub_distrib, ← sum_inner, P.stat, inner_zero_left, sub_zero]
  apply sub_pos.mpr
  by_contra! h
  apply hu
  exact P.strict.eq_of_isMinOn (isMinOn_iff.mpr fun x _ => h.trans (P.opt x))
    (isMinOn_iff.mpr fun x _ => P.opt x) (Set.mem_univ u) (Set.mem_univ P.z)

theorem fl_mvt (f g : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ t → ∃ u : ℝ, HasDerivWithinAt f u (Set.Ici 0) t ∧ u ≤ g t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, f b - f a ≤ g x * (b - a) := by
  have hc : ContinuousOn f (Set.Icc a b) := by
    intro x hx
    obtain ⟨_, hu, _⟩ := hf x (ha.trans hx.1)
    exact hu.continuousWithinAt.mono (fun _ hy => ha.trans hy.1)
  have hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (deriv f x) x := by
    intro x hx
    have h := ha.trans_lt hx.1
    obtain ⟨_, hu, _⟩ := hf x h.le
    exact (hu.hasDerivAt (Ici_mem_nhds h)).differentiableAt.hasDerivAt
  obtain ⟨x, hx, hs⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab hc hd
  have h := ha.trans_lt hx.1
  obtain ⟨u, hu, hug⟩ := hf x h.le
  refine ⟨x, hx, (div_le_iff₀ (sub_pos.mpr hab)).mp ?_⟩
  rwa [← hs, (hu.hasDerivAt (Ici_mem_nhds h)).deriv]

theorem fl_limit (r e d : ℝ → ℝ) (C : ℝ)
    (hr : ∀ t, 0 ≤ t → 0 ≤ r t) (he : ∀ t, 0 ≤ t → 0 ≤ e t)
    (hd : ∀ t, 0 ≤ t → 0 ≤ d t)
    (hpos : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ t, 0 ≤ t → ε ≤ r t → c ≤ d t)
    (hrd : ∀ t, 0 ≤ t → ∃ u : ℝ, HasDerivWithinAt r u (Set.Ici 0) t ∧ u ≤ C)
    (hed : ∀ t, 0 ≤ t → ∃ u : ℝ, HasDerivWithinAt e u (Set.Ici 0) t ∧ u ≤ -d t) :
    Tendsto r atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => (eventually_ge_atTop (0 : ℝ)).mono
    (fun t ht => ha.trans_le (hr t ht)), ?_⟩
  intro ε hε
  obtain ⟨c, hc, hcd⟩ := hpos (ε / 2) (half_pos hε)
  let K := max C 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  let δ := (ε / 2) / K
  have hδ : 0 < δ := div_pos (half_pos hε) hK
  -- Choose a time when the energy lies within one window's loss of its infimum.
  let S := e '' Set.Ici 0
  have hS : S.Nonempty := ⟨e 0, 0, Set.self_mem_Ici, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact he t ht
  obtain ⟨_, ⟨s, hs, rfl⟩, hsmall⟩ :=
    exists_lt_of_csInf_lt hS (lt_add_of_pos_right (sInf S) (mul_pos hc hδ))
  change 0 ≤ s at hs
  refine (eventually_gt_atTop (s + δ)).mono ?_
  intro t ht
  have hst : s < t - δ := lt_sub_iff_add_lt.mpr ht
  have hw : 0 ≤ t - δ := hs.trans hst.le
  have hwt : t - δ < t := sub_lt_self t hδ
  have hlow : sInf S ≤ e t := csInf_le hb ⟨t, hw.trans hwt.le, rfl⟩
  obtain ⟨y, hy, hy'⟩ := fl_mvt e (fun z => -d z) hed hs hst
  have hmono : e (t - δ) ≤ e s := sub_nonpos.mp (hy'.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hd y (hs.trans hy.1.le)))
      (sub_nonneg.mpr hst.le)))
  -- A large endpoint forces dissipation at the mean-value point of the window.
  by_contra! hbig
  obtain ⟨x, hx, hdrop⟩ := fl_mvt e (fun z => -d z) hed hw hwt
  have hx0 := hw.trans hx.1.le
  obtain ⟨_, _, hinc⟩ := fl_mvt r (fun _ => C) hrd hx0 hx.2
  have hbound : r t - r x ≤ ε / 2 := calc
    _ ≤ C * (t - x) := hinc
    _ ≤ K * (t - x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hx.2.le)
    _ ≤ K * δ := mul_le_mul_of_nonneg_left (by linarith only [hx.1]) hK.le
    _ = ε / 2 := mul_div_cancel₀ _ hK.ne'
  have hdx := mul_le_mul_of_nonneg_right (hcd x hx0 (by linarith only [hbig, hbound])) hδ.le
  rw [sub_sub_cancel] at hdrop
  linarith only [hlow, hsmall, hmono, hdrop, hdx]

theorem FlCost.unique (P : FlCost n E) (u : E) (h : ∀ z, ∑ i, P.f i u ≤ ∑ i, P.f i z) :
    u = P.z :=
  P.strict.eq_of_isMinOn (fun z _ => h z) (fun z _ => P.opt z)
    (Set.mem_univ u) (Set.mem_univ P.z)

theorem FlCost.cont_diss (P : FlCost n E) (G : FlGraph n) (a b : ℝ) :
    Continuous (P.diss G a b) := by
  have hf (i : Fin n) : Continuous (P.f i) := continuous_iff_continuousAt.mpr
    fun x => (P.grad i x).continuousAt
  unfold FlCost.diss FlCost.loss FlCost.gap flDot FlGraph.lap
  fun_prop

theorem fl_uniform [FiniteDimensional ℝ E] (y : ℝ → Fin n → E) (d : (Fin n → E) → ℝ)
    (hd : Continuous d) (hp : ∀ z, 0 < flDot z z → 0 < d z)
    (M : ℝ) (hM : 0 ≤ M) (hy : ∀ t, 0 ≤ t → flDot (y t) (y t) ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, 0 ≤ t → ε ≤ flDot (y t) (y t) → c ≤ d (y t) := by
  let K := Metric.closedBall (0 : Fin n → E) (M + 1) ∩ {z | ε ≤ flDot z z}
  have hK : IsCompact K := by
    have hc : Continuous (fun z : Fin n → E => flDot z z) := by
      unfold flDot
      fun_prop
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hc)
  obtain ⟨c,hc,hmin⟩ := hK.exists_forall_le' hd.continuousOn
    (fun z hz => hp z (lt_of_lt_of_le hε hz.2))
  refine ⟨c,hc,fun t ht hr => hmin _ ⟨?_,hr⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
  nlinarith only [fl_dot_le (y t) i, hy t ht, sq_nonneg (‖y t i‖ - 1)]

theorem fl_project (x : ℝ → Fin n → E) (z : E)
    (h : Tendsto (fun t => flDot (fun i => x t i - z) (fun i => x t i - z)) atTop (𝓝 0))
    (i : Fin n) : Tendsto (fun t => x t i) atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.eventually (gt_mem_nhds (pow_pos hε 2))] with t ht
  rw [dist_eq_norm]
  have hle := fl_dot_le (fun j => x t j - z) i
  change flDot (fun j => x t j - z) (fun j => x t j - z) < ε^2 at ht
  nlinarith only [hle, ht, hε]

theorem FlCost.loss_nn (P : FlCost n E) (y : Fin n → E) : 0 ≤ P.loss y :=
  Finset.sum_nonneg fun i _ => P.gap_nn i _

theorem FlCost.loss_le (P : FlCost n E) (y : Fin n → E) :
    P.loss y ≤ flDot y (P.delta y) := by
  apply Finset.sum_le_sum
  intro i _
  simpa only [FlCost.delta, add_sub_cancel_right] using P.gap_le i (y i + P.z)

theorem FlCost.diss_nn (P : FlCost n E) (G : FlGraph n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (y : Fin n → E) : 0 ≤ P.diss G a b y :=
  mul_nonneg zero_le_two (add_nonneg (mul_nonneg ha.le (P.loss_nn y))
    (mul_nonneg hb.le (G.lap_nn y)))

-- The lower bound uses only function values and the gradients at the fixed
-- optimizer. Vanishing graph error forces agreement. At agreement the sum
-- of the gaps is the global objective excess, strictly positive off target.
theorem FlCost.diss_pos (P : FlCost n E) (G : FlGraph n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (y : Fin n → E) (hy : 0 < flDot y y) :
    0 < P.diss G a b y := by
  apply mul_pos zero_lt_two
  rcases (G.lap_nn y).eq_or_lt with h | h
  · obtain ⟨z,hz⟩ := G.lap_zero y h.symm
    have hn : z + P.z ≠ P.z := by
      intro he
      have hz0 : z = 0 := add_right_cancel (he.trans (zero_add _).symm)
      simp [flDot, hz, hz0] at hy
    have hp : 0 < P.loss y := by
      simpa only [FlCost.loss, hz] using P.gap_pos (z + P.z) hn
    exact add_pos_of_pos_of_nonneg (mul_pos ha hp) (mul_nonneg hb.le (G.lap_nn y))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (P.loss_nn y)) (mul_pos hb h)

theorem fl_energy_ge (G : FlGraph n)
    (B : (Fin n → E) →L[ℝ] (Fin n → E)) (hi : ∀ w, G.aug (B w) = w)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y w : ℝ → Fin n → E) (t : ℝ) :
    flDot (y t) (y t) ≤ flEnergy B a b y w t := by
  apply le_add_of_nonneg_right
  apply div_nonneg _ (mul_pos ha hb).le
  have h : 0 ≤ flDot (B (w t)) (G.aug (B (w t))) := by
    rw [G.aug_pair]
    exact add_nonneg (G.lap_nn _) real_inner_self_nonneg
  rwa [hi] at h

theorem fl_rate_estimate {a b m l c q r : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (h : 0 ≤ q + 2 * b * c + b ^ 2 * l) :
    2 * (-a * m - b * l - c) ≤ a * (r + q / (a * b)) := by
  calc
    _ ≤ q / b := by
      apply (le_div_iff₀ hb).mpr
      linarith only [h, mul_nonneg (mul_nonneg ha.le hm) hb.le, mul_nonneg (sq_nonneg b) hl]
    _ = a * (q / (a * b)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr) ha.le

theorem fl_rate_cancel {a b m l c g k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k) (h : g ≤ m) :
    2 * (k * (-a * m - b * l - c)) + 2 * (k * (a*b)) * c / (a*b) ≤
      -(k * (2 * (a * g + b * l))) := by
  have he : 2 * (k * (a * b)) * c / (a * b) = 2 * k * c := by field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hk ha.le)]

theorem fl_energy_mono (e d : ℝ → ℝ) (hd : ∀ t, 0 ≤ t → 0 ≤ d t)
    (he : ∀ t, 0 ≤ t → ∃ u : ℝ, HasDerivWithinAt e u (Set.Ici 0) t ∧ u ≤ -d t)
    (t : ℝ) (ht : 0 ≤ t) : e t ≤ e 0 := by
  rcases ht.eq_or_lt with h | h
  · rw [h]
  obtain ⟨x,hx,hle⟩ := fl_mvt e (fun z => -d z) he le_rfl h
  exact sub_nonpos.mp (hle.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hd x hx.1.le))
    (sub_nonneg.mpr ht)))

theorem fl_rates (G : FlGraph n) (P : FlCost n E)
    (B : (Fin n → E) →L[ℝ] (Fin n → E)) (hi : ∀ w, G.aug (B w) = w)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (y w : ℝ → Fin n → E) (t k : ℝ) (hk : 0 ≤ k)
    (hz : ∑ i, w t i = 0)
    (hy : HasDerivWithinAt y (k • P.vel G a b (y t) (w t)) (Set.Ici 0) t)
    (hw : HasDerivWithinAt w (k • ((a * b) • G.lap (y t))) (Set.Ici 0) t)
    (hlo : 0 ≤ P.loss (y t)) (hle : P.loss (y t) ≤ flDot (y t) (P.delta (y t))) :
    (∃ u, HasDerivWithinAt (fun s => flDot (y s) (y s)) u (Set.Ici 0) t ∧
      u ≤ k * (a * flEnergy B a b y w t)) ∧
    (∃ u, HasDerivWithinAt (flEnergy B a b y w) u (Set.Ici 0) t ∧
      u ≤ -(k * P.diss G a b (y t))) := by
  have hr := fl_dot_deriv hy hy
  rw [fl_dot_comm (k • P.vel G a b (y t) (w t)), ← two_mul, fl_dot_smul, FlCost.vel,
    fl_dot_sub, fl_dot_sub, fl_dot_smul, fl_dot_smul] at hr
  rw [smul_smul] at hw
  have hq := fl_dual_deriv G B hi w t (k*(a*b)) (y t) hz hw
  refine ⟨⟨_,hr,?_⟩,⟨_,hr.add (hq.div_const (a*b)),fl_rate_cancel ha hb hk hle⟩⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (fl_rate_estimate ha hb (hlo.trans hle) (G.lap_nn _)
    (fl_dot_nn _) (fl_cross G B hi (w t) (y t) b hz)) hk

-- Common nonnegative time factors will also be useful for estimates on
-- modified trajectories. The original algorithm corresponds to c(t)=1.
def FlCost.run (P : FlCost n E) (G : FlGraph n) (a b : ℝ)
    (x v : ℝ → Fin n → E) (c : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ i,
    HasDerivWithinAt (fun s => v s i) (c t • ((a * b) • G.lap (x t) i)) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s => x s i)
      (c t • ((-a) • P.g i (x t i) - b • G.lap (x t) i - v t i)) (Set.Ici 0) t

theorem fl_velocity (G : FlGraph n) (P : FlCost n E) (a b : ℝ)
    (x v : Fin n → E) (i : Fin n) :
    P.vel G a b (fun j => x j - P.z) (fun j => v j + a • P.g j P.z) i =
      (-a) • P.g i (x i) - b • G.lap x i - v i := by
  simp only [FlCost.vel, Pi.sub_apply, Pi.smul_apply, G.lap_shift, FlCost.delta, sub_add_cancel]
  simp only [smul_sub, neg_smul]
  abel

theorem fl_shift (G : FlGraph n) (P : FlCost n E) (a b : ℝ)
    (x v : ℝ → Fin n → E) (hz : ∑ i, v 0 i = 0) (c : ℝ → ℝ)
    (hd : P.run G a b x v c) :
    let y := fun t i => x t i - P.z
    let w := fun t i => v t i + a • P.g i P.z
    ∀ t, 0 ≤ t →
      (∑ i, w t i) = 0 ∧
      HasDerivWithinAt y (c t • P.vel G a b (y t) (w t)) (Set.Ici 0) t ∧
      HasDerivWithinAt w (c t • ((a*b) • G.lap (y t))) (Set.Ici 0) t := by
  intro y w
  have hw (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt w (c t • ((a*b) • G.lap (y t))) (Set.Ici 0) t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    dsimp only [y]
    rw [G.lap_shift]
    exact (hd t ht i).1.add_const (a • P.g i P.z)
  have hi : ∑ i, w 0 i = 0 := by
    simp only [w, Finset.sum_add_distrib, hz, ← Finset.smul_sum, P.stat, smul_zero, add_zero]
  have hsum := fl_sum_constant w (fun t ht => ⟨_,hw t ht,by
    simp only [Pi.smul_apply, ← Finset.smul_sum, G.lap_sum, smul_zero]⟩) hi
  intro t ht
  refine ⟨hsum t ht, hasDerivWithinAt_pi.mpr ?_,hw t ht⟩
  intro i
  dsimp only [y, w, Pi.smul_apply]
  rw [fl_velocity]
  exact (hd t ht i).2.sub_const P.z

theorem fl_initial_bound (G : FlGraph n) (P : FlCost n E)
    (B : (Fin n → E) →L[ℝ] (Fin n → E)) (hi : ∀ w, G.aug (B w) = w)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x v : ℝ → Fin n → E) (hz : ∑ i, v 0 i = 0)
    (c : ℝ → ℝ) (hc : ∀ t, 0 ≤ t → 0 ≤ c t)
    (hd : ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun s => v s i) (c t • ((a * b) • G.lap (x t) i)) (Set.Ici 0) t ∧
      HasDerivWithinAt (fun s => x s i)
        (c t • ((-a) • P.g i (x t i) - b • G.lap (x t) i - v t i)) (Set.Ici 0) t)
    (t : ℝ) (ht : 0 ≤ t) :
    P.energy B a b (x t) (v t) ≤ P.energy B a b (x 0) (v 0) := by
  let y := fun s i => x s i - P.z
  let w := fun s i => v s i + a • P.g i P.z
  refine fl_energy_mono (flEnergy B a b y w) (fun s => c s * P.diss G a b (y s))
    (fun s hs => mul_nonneg (hc s hs) (P.diss_nn G ha hb _)) ?_ t ht
  intro s hs
  obtain ⟨hsum,hy,hw⟩ := fl_shift G P a b x v hz c hd s hs
  exact (fl_rates G P B hi a b ha hb y w s (c s) (hc s hs) hsum hy hw
    (P.loss_nn _) (P.loss_le _)).2

theorem fl_convergence [FiniteDimensional ℝ E] (G : FlGraph n) (P : FlCost n E)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x v : ℝ → Fin n → E) (hz : ∑ i, v 0 i = 0)
    (hd : P.run G a b x v (fun _ => 1)) :
    ∀ i, Tendsto (fun t => x t i) atTop (𝓝 P.z) := by
  obtain ⟨B,hi⟩ := G.inverse (E := E)
  let y := fun t i => x t i - P.z
  let w := fun t i => v t i + a • P.g i P.z
  let r := fun t => flDot (y t) (y t)
  let e := flEnergy B a b y w
  let d := fun t => P.diss G a b (y t)
  have hre : ∀ t, r t ≤ e t := fl_energy_ge G B hi ha hb y w
  have he (t : ℝ) : 0 ≤ e t := (fl_dot_nn _).trans (hre t)
  have hde (t : ℝ) : 0 ≤ d t := P.diss_nn G ha hb _
  have hrates (t : ℝ) (ht : 0 ≤ t) :
      (∃ u, HasDerivWithinAt r u (Set.Ici 0) t ∧ u ≤ a * e t) ∧
      (∃ u, HasDerivWithinAt e u (Set.Ici 0) t ∧ u ≤ -d t) := by
    obtain ⟨hsum,hy,hw⟩ := fl_shift G P a b x v hz _ hd t ht
    simpa only [one_mul] using fl_rates G P B hi a b ha hb y w t 1 zero_le_one
      hsum hy hw (P.loss_nn _) (P.loss_le _)
  have hdec := fl_energy_mono e d (fun t _ => hde t) (fun t ht => (hrates t ht).2)
  refine fl_project x P.z (fl_limit r e d (a * e 0) (fun _ _ => fl_dot_nn _)
    (fun t _ => he t) (fun t _ => hde t) ?_ ?_ (fun t ht => (hrates t ht).2))
  · exact fl_uniform y (P.diss G a b) (P.cont_diss G a b) (P.diss_pos G ha hb)
      (e 0) (he 0) (fun t ht => (hre t).trans (hdec t ht))
  · intro t ht
    obtain ⟨u,hu,hle⟩ := (hrates t ht).1
    exact ⟨u,hu,hle.trans (mul_le_mul_of_nonneg_left (hdec t ht) ha.le)⟩

-- Uniform positivity on the sphere also covers a trivial state space.
theorem fl_quad_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (q : F → ℝ) (hq : Continuous q)
    (hp : ∀ z, z ≠ 0 → 0 < q z) (hs : ∀ (r : ℝ) z, q (r • z) = r^2 * q z)
    (C : ℝ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ z, q z ≤ C → ‖z‖ ≤ R := by
  obtain ⟨c,hc,hmin⟩ := (isCompact_sphere (0 : F) 1).exists_forall_le'
    hq.continuousOn (fun z hz => hp z (by rintro rfl; simp at hz))
  have hr : 0 ≤ |C| / c + 1 := by positivity
  refine ⟨_,hr,fun z hz => ?_⟩
  by_cases h : z = 0
  · simpa [h] using hr
  have hn := (norm_pos_iff.mpr h).ne'
  have hu : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : F) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  have ht : ‖z‖^2 ≤ |C| / c := by
    apply (le_div_iff₀ hc).mpr
    calc
      _ ≤ ‖z‖^2 * q (‖z‖⁻¹ • z) := mul_le_mul_of_nonneg_left (hmin _ hu) (sq_nonneg _)
      _ = q z := by rw [← hs, smul_inv_smul₀ hn]
      _ ≤ |C| := hz.trans (le_abs_self _)
  nlinarith only [ht, sq_nonneg (‖z‖ - 1)]

theorem fl_coercive [FiniteDimensional ℝ E] (G : FlGraph n) (P : FlCost n E)
    (B : (Fin n → E) →L[ℝ] (Fin n → E)) (hi : ∀ w, G.aug (B w) = w)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (C : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x v, P.energy B a b x v ≤ C → ‖(x,v)‖ ≤ R := by
  let q := fun z : (Fin n → E) × (Fin n → E) =>
    flDot z.1 z.1 + flDot (B z.2) z.2 / (a * b)
  have hq : Continuous q := by
    unfold q flDot
    fun_prop
  have hp : ∀ z, z ≠ 0 → 0 < q z := by
    rintro ⟨y,w⟩ h
    change 0 < flDot y y + flDot (B w) w / (a * b)
    by_cases hw : w = 0
    · subst w
      have hy : y ≠ 0 := fun he => h (Prod.ext he rfl)
      have ht : 0 < flDot y y := by
        by_contra! hn
        apply hy
        funext i
        apply real_inner_self_nonpos.mp
        exact (Finset.single_le_sum (f := fun j => ⟪y j,y j⟫)
          (fun _ _ => real_inner_self_nonneg) (Finset.mem_univ i)).trans hn
      simpa [flDot] using ht
    · have hbw : B w ≠ 0 := by
        intro he
        apply hw
        rw [← hi w, he]
        funext i
        simp [FlGraph.aug, FlGraph.lap]
      have ht := G.aug_pos (B w) hbw
      rw [hi] at ht
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)
        (div_pos ht (mul_pos ha hb))
  have hs : ∀ (r : ℝ) z, q (r • z) = r^2 * q z := by
    intro r z
    have hd (u v : Fin n → E) : flDot (r • u) (r • v) = r^2 * flDot u v := by
      simp only [flDot, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
        sq, mul_assoc, Finset.mul_sum]
    change flDot (r • z.1) (r • z.1) + flDot (B (r • z.2)) (r • z.2) / (a*b) =
      r^2 * (flDot z.1 z.1 + flDot (B z.2) z.2 / (a*b))
    rw [map_smul, hd, hd, mul_div_assoc, ← mul_add]
  obtain ⟨R,hR,hbound⟩ := fl_quad_bound q hq hp hs C
  let u : (Fin n → E) × (Fin n → E) := (fun _ => P.z, -(fun i => a • P.g i P.z))
  refine ⟨R + ‖u‖,add_nonneg hR (norm_nonneg _),fun x v h => ?_⟩
  apply sub_le_iff_le_add.mp
  refine (norm_sub_norm_le _ _).trans (hbound _ ?_)
  change flDot (x - fun _ => P.z) (x - fun _ => P.z) +
    flDot (B (v - -(fun i => a • P.g i P.z))) (v - -(fun i => a • P.g i P.z)) / (a*b) ≤ C
  rw [sub_neg_eq_add]
  exact h

open Filter Topology in
theorem fl_grad_cont {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (g : E → E) (hf : ConvexOn ℝ Set.univ f)
    (hg : ∀ u, HasFDerivAt f (innerSL ℝ (g u)) u) : Continuous g := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  -- A fixed positive step gives a continuous upper bound in any direction.
  have upper (v x : E) (b : ℝ) (hb : innerSL ℝ (g x) v < b) :
      ∀ᶠ y in 𝓝 x, innerSL ℝ (g y) v < b := by
    have hlim := ((hg x).hasLineDerivAt v).tendsto_slope_zero_right
    obtain ⟨t, ht, hlt⟩ :=
      (eventually_mem_nhdsWithin.and (hlim.eventually_lt_const hb)).exists
    have hsec : Continuous (fun y => t⁻¹ • (f (y + t • v) - f y)) :=
      ((hc.comp (continuous_id.add (continuous_const (y := t • v)))).sub hc).const_smul t⁻¹
    filter_upwards [(hsec.tendsto x).eventually_lt_const hlt] with y hy
    have hline : ConvexOn ℝ Set.univ (fun s : ℝ => f (y + s • v)) := by
      have hpath : (fun s : ℝ => f (y + s • v)) =
          f ∘ (AffineMap.lineMap y (y + v) : ℝ →ᵃ[ℝ] E) := by
        funext s
        rw [Function.comp_apply, AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm y]
      rw [hpath]
      exact hf.comp_affineMap (AffineMap.lineMap y (y + v))
    refine lt_of_le_of_lt ?_ hy
    simpa only [slope_def_module, sub_zero, zero_smul, add_zero] using
      hline.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) (show 0 < t from ht)
        ((hg y).hasLineDerivAt v)
  have coord (v : E) : Continuous (fun x => innerSL ℝ (g x) v) := by
    refine continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨?_, upper v x⟩
    intro a ha
    simpa only [map_neg, neg_lt_neg_iff] using
      upper (-v) x (-a) (by rw [map_neg]; exact neg_lt_neg ha)
  let e := stdOrthonormalBasis ℝ E
  have hexp : g = fun x => ∑ i, innerSL ℝ (g x) (e i) • e i := by
    funext x
    have hv (v : E) : innerSL ℝ (g x) v = inner ℝ v (g x) := real_inner_comm _ _
    simp_rw [hv]
    exact (e.sum_repr' (g x)).symm
  rw [hexp]
  exact continuous_finsetSum _ fun i _ => (coord (e i)).smul (continuous_const (y := e i))

theorem fl_delayed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (hF : Continuous F) (x : E) (n : ℕ) :
    ∃ (u : ℝ → E) (g : ℝ → ℝ) (d : ℝ → E), u 0 = x ∧
      (∀ t, |g t - t| ≤ 1 / ((n : ℝ) + 1)) ∧ (∀ t, HasDerivAt u (F (d t)) t) ∧
      (∀ t, |t| ≤ (n : ℝ) → d t = u (g t)) := by
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hh : 0 < h := by
    unfold h
    positivity
  let g : ℝ → ℝ := fun t => max (t - h) (min 0 (t + h))
  have hg : Continuous g :=
    (continuous_id.sub continuous_const).max (continuous_const.min (continuous_id.add continuous_const))
  have hclose (t : ℝ) : |g t - t| ≤ h := by
    have hlo : t - h ≤ g t := le_max_left _ _
    have hhi : g t ≤ t + h := max_le (by linarith) (min_le_right _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlag (r t : ℝ) (hr : 0 ≤ r) (ht : |t| ≤ r + h) : |g t| ≤ r := by
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    exact abs_le.mpr ⟨le_max_of_le_right (le_min (neg_nonpos.mpr hr) (by linarith)),
      max_le (by linarith) ((min_le_left _ _).trans hr)⟩
  let T : (ℝ → E) → ℝ → E := fun v t => x + ∫ s in (0 : ℝ)..t, F (v (g s))
  have hT (v : ℝ → E) (hv : Continuous v) (t : ℝ) : HasDerivAt (T v) (F (v (g t))) t := by
    have hc : Continuous (fun s => F (v (g s))) := hF.comp (hv.comp hg)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add x
  -- Each application of T extends agreement by one step on both sides of zero.
  have hstep (k : ℕ) : ∃ v : ℝ → E, Continuous v ∧
      ∀ t, |t| ≤ (k : ℝ) * h → v t = T v t := by
    induction k with
    | zero =>
      refine ⟨fun _ => x, continuous_const, ?_⟩
      intro t ht
      have ht0 : t = 0 := by simpa using ht
      simp [ht0, T]
    | succ k ih =>
      obtain ⟨v, hv, heq⟩ := ih
      refine ⟨T v, continuous_iff_continuousAt.mpr (fun t => (hT v hv t).continuousAt), ?_⟩
      intro t ht
      rw [Nat.cast_succ, add_mul, one_mul] at ht
      apply congrArg (x + ·)
      apply intervalIntegral.integral_congr
      intro s hs
      have h0 : |(0 : ℝ)| ≤ (k : ℝ) * h + h := by
        rw [abs_zero]
        positivity
      have hs' : |s| ≤ (k : ℝ) * h + h :=
        abs_le.mpr (Set.uIcc_subset_Icc (abs_le.mp h0) (abs_le.mp ht) hs)
      exact congrArg F (heq (g s) (hlag (k * h) s (by positivity) hs'))
  obtain ⟨v, hv, heq⟩ := hstep (n * (n + 1))
  have hrad : ((n * (n + 1) : ℕ) : ℝ) * h = n := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    unfold h
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc, mul_one_div_cancel hn, mul_one]
  rw [hrad] at heq
  refine ⟨T v, g, fun t => v (g t), by simp [T], hclose, hT v hv, ?_⟩
  intro t ht
  exact heq (g t) (hlag n t (Nat.cast_nonneg _) (ht.trans (le_add_of_nonneg_right hh.le)))

open Filter Metric Set
open scoped Topology

theorem fl_cluster {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) (u : ℕ → ℝ → E) (M : ℝ)
    (hz : ∀ n, u n 0 = x)
    (hb : ∀ n s t, ‖u n s - u n t‖ ≤ M * |s - t|) :
    ∃ (l : Filter ℕ) (_ : l.NeBot) (v : ℝ → E),
      l ≤ atTop ∧ v 0 = x ∧ ∀ t, Tendsto (fun n => u n t) l (𝓝 (v t)) := by
  let K : ℝ → Set E := fun t => closedBall x (M * |t|)
  have hcompact : IsCompact (Set.pi univ K) :=
    isCompact_univ_pi fun t => isCompact_closedBall x (M * |t|)
  have hmem (n : ℕ) : u n ∈ Set.pi univ K := by
    intro t _
    change dist (u n t) x ≤ M * |t|
    simpa only [dist_eq_norm, hz n, sub_zero] using hb n t 0
  have hmap : map u atTop ≤ 𝓟 (Set.pi univ K) :=
    le_principal_iff.mpr (show ∀ᶠ n in atTop, u n ∈ Set.pi univ K from
      Eventually.of_forall hmem)
  obtain ⟨v, hv, hcluster⟩ := hcompact.exists_mapClusterPt hmap
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  refine ⟨U.toFilter, inferInstance, v, hU, ?_, tendsto_pi_nhds.mp hlim⟩
  have hv0 : v 0 ∈ closedBall x (M * |(0 : ℝ)|) := hv 0 (mem_univ _)
  simpa using hv0

open Filter Topology in
theorem fl_limit_ode {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E → E) (hF : Continuous F)
    (u : ℕ → ℝ → E) (g : ℕ → ℝ → ℝ) (d : ℕ → ℝ → E) (M : ℝ) (hm : 0 ≤ M)
    (hg : ∀ (n : ℕ) (t : ℝ), |g n t - t| ≤ 1 / ((n : ℝ) + 1))
    (hu : ∀ n t, HasDerivAt (u n) (F (d n t)) t)
    (hd : ∀ (n : ℕ) (t : ℝ), |t| ≤ (n : ℝ) → d n t = u n (g n t))
    (hb : ∀ n s t, ‖u n s - u n t‖ ≤ M * |s - t|)
    (l : Filter ℕ) [l.NeBot] (v : ℝ → E) (hl : l ≤ atTop)
    (hv : ∀ t, Tendsto (fun n => u n t) l (𝓝 (v t))) (t : ℝ) :
    HasDerivAt v (F (v t)) t := by
  -- The delayed arguments tend to v t jointly as n grows and the time tends to t.
  have hn : Tendsto (fun p : ℕ × ℝ => (p.1 : ℝ)) (l ×ˢ 𝓝 t) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_fst.mono_right hl)
  have hs : Tendsto (fun p : ℕ × ℝ => p.2) (l ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
  have hr : Tendsto (fun p : ℕ × ℝ => 1 / ((p.1 : ℝ) + 1)) (l ×ˢ 𝓝 t) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_fst.mono_right hl)
  have hdist : Tendsto (fun p : ℕ × ℝ => M * (1 / ((p.1 : ℝ) + 1) + dist p.2 t))
      (l ×ˢ 𝓝 t) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      (hr.add (tendsto_iff_dist_tendsto_zero.mp hs)).const_mul M
  have hlim : Tendsto (fun p : ℕ × ℝ => d p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (v t)) := by
    refine ((hv t).comp tendsto_fst).congr_dist
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hdist)
    filter_upwards [hn.eventually_ge_atTop (|t| + 1),
      hs.abs.eventually_lt_const (lt_add_one |t|)] with p hp hpt
    rw [hd p.1 p.2 (hpt.le.trans hp), dist_comm, dist_eq_norm]
    refine (hb p.1 (g p.1 p.2) t).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [← Real.dist_eq]
    exact (dist_triangle _ p.2 _).trans (add_le_add_left (by
      rw [Real.dist_eq]
      exact hg p.1 p.2) _)
  -- A product neighborhood gives a single ball on which all late derivatives are close.
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp ((hF.tendsto _).comp hlim) ε hε)
  obtain ⟨r, hrpos, hrB⟩ := Metric.mem_nhds_iff.mp hB
  filter_upwards [Metric.ball_mem_nhds t hrpos] with s hsr
  refine le_of_tendsto (((hv s).sub (hv t)).sub
    (tendsto_const_nhds (x := (s - t) • F (v t)))).norm ?_
  filter_upwards [hA] with n hnA
  have hder (y : ℝ) (_ : y ∈ Metric.ball t r) :
      HasDerivWithinAt (fun z => u n z - z • F (v t)) (F (d n y) - F (v t))
        (Metric.ball t r) y := by
    have hlin := (hasDerivAt_id' y).smul_const (F (v t))
    rw [one_smul] at hlin
    exact ((hu n y).sub hlin).hasDerivWithinAt
  have hbound (y : ℝ) (hy : y ∈ Metric.ball t r) : ‖F (d n y) - F (v t)‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hAB hnA (hrB hy)).le
  rw [sub_smul, sub_sub_sub_comm]
  exact (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hbound (Metric.mem_ball_self hrpos) hsr

-- Peano existence via delayed curves on expanding compact time intervals.
theorem fl_peano {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (F : X → X) (hF : Continuous F) (M : ℝ)
    (hb : ∀ z, ‖F z‖ ≤ M) (x : X) :
    ∃ u : ℝ → X, u 0 = x ∧ ∀ t : ℝ, HasDerivAt u (F (u t)) t := by
  choose u g d hz hg hu hd using fl_delayed F hF x
  have hLip : ∀ (n : ℕ) (s t : ℝ), ‖u n s - u n t‖ ≤ M * |s - t| := by
    intro n s t
    have hd' : ∀ r ∈ (Set.univ : Set ℝ),
        HasDerivWithinAt (u n) (F (d n r)) Set.univ r :=
      fun r _ => (hu n r).hasDerivWithinAt
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hd' (fun r _ => hb (d n r)) (Set.mem_univ t) (Set.mem_univ s)
  obtain ⟨l, hl, v, hlt, hz', hv⟩ := fl_cluster x u M hz hLip
  exact ⟨v, hz', fl_limit_ode F hF u g d M ((norm_nonneg _).trans (hb x))
    hg hu hd hLip l v hlt hv⟩

-- A cutoff agrees with the field on its bounded forward trajectory.
theorem fl_peano_bounded_orbit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (F : X → X) (hF : Continuous F) (x : X)
    (R : ℝ)
    (stay : ∀ (u : ℝ → X) (c : ℝ → ℝ), u 0 = x → (∀ t, 0 ≤ c t) →
      (∀ t, HasDerivAt u (c t • F (u t)) t) → ∀ t, 0 ≤ t → ‖u t‖ ≤ R) :
    ∃ u : ℝ → X, u 0 = x ∧ ∀ t, 0 ≤ t → HasDerivAt u (F (u t)) t := by
  let q : X → ℝ := fun z => max 0 (min 1 (R+1 - ‖z‖))
  let H : X → X := fun z => q z • F z
  have hq : Continuous q := continuous_const.max
    (continuous_const.min (continuous_const.sub continuous_norm))
  have hH : Continuous H := hq.smul hF
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : X) (R+1)).exists_bound_of_continuousOn
    hH.continuousOn
  have hb : ∀ z, ‖H z‖ ≤ max M 0 := by
    intro z
    rcases le_or_gt ‖z‖ (R+1) with hz|hz
    · exact (hM z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)).trans
        (le_max_left _ _)
    · have hzero : q z = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hz.le))
      simpa only [H,hzero,zero_smul,norm_zero] using (le_max_right M (0 : ℝ))
  obtain ⟨u,hu,hder⟩ := fl_peano H hH (max M 0) hb x
  have hstay := stay u (fun t => q (u t)) hu (fun _ => le_max_left _ _) hder
  refine ⟨u,hu, fun t ht => ?_⟩
  have hh : 1 ≤ R + 1 - ‖u t‖ := by linarith [hstay t ht]
  have hunit : q (u t) = 1 := by
    dsimp only [q]
    rw [min_eq_left hh, max_eq_right zero_le_one]
  simpa only [H,hunit,one_smul] using hder t

-- Project a continuous autonomous product field onto equations (3a) and (3b).
noncomputable def FlCost.field (P : FlCost n E) (G : FlGraph n) (a b : ℝ)
    (z : (Fin n → E) × (Fin n → E)) : (Fin n → E) × (Fin n → E) :=
  (fun i => (-a) • P.g i (z.1 i) - b • G.lap z.1 i - z.2 i,
   fun i => (a * b) • G.lap z.1 i)

theorem fl_field_cont [FiniteDimensional ℝ E] (G : FlGraph n) (P : FlCost n E)
    (a b : ℝ) : Continuous (P.field G a b) := by
  have hl : ∀ i, Continuous (fun z : (Fin n → E) × (Fin n → E) => G.lap z.1 i) := by
    intro i
    unfold FlGraph.lap
    fun_prop
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · have hg := fl_grad_cont (P.f i) (P.g i) (P.cvx i) (P.grad i)
    exact ((continuous_const.smul (hg.comp ((continuous_apply i).comp continuous_fst))).sub
      (continuous_const.smul (hl i))).sub ((continuous_apply i).comp continuous_snd)
  · exact continuous_const.smul (hl i)

theorem fl_run_of_product (G : FlGraph n) (P : FlCost n E) (a b : ℝ)
    (u : ℝ → (Fin n → E) × (Fin n → E)) (c : ℝ → ℝ)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (c t • P.field G a b (u t)) t) :
    P.run G a b (fun t => (u t).1) (fun t => (u t).2) c := by
  intro t ht i
  let fst := ContinuousLinearMap.fst ℝ (Fin n → E) (Fin n → E)
  let snd := ContinuousLinearMap.snd ℝ (Fin n → E) (Fin n → E)
  have hx := fst.hasFDerivAt.comp_hasDerivAt t (hu t ht)
  have hv := snd.hasFDerivAt.comp_hasDerivAt t (hu t ht)
  exact ⟨(hasDerivAt_pi.mp hv i).hasDerivWithinAt, (hasDerivAt_pi.mp hx i).hasDerivWithinAt⟩

theorem fl_global [FiniteDimensional ℝ E] (G : FlGraph n) (P : FlCost n E)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x₀ v₀ : Fin n → E) (hz : ∑ i, v₀ i = 0) :
    ∃ x v : ℝ → Fin n → E, x 0 = x₀ ∧ v 0 = v₀ ∧ P.run G a b x v (fun _ => 1) := by
  obtain ⟨B,hi⟩ := G.inverse (E := E)
  obtain ⟨R,_,hR⟩ := fl_coercive G P B hi a b ha hb (P.energy B a b x₀ v₀)
  have stay : ∀ (u : ℝ → (Fin n → E) × (Fin n → E)) (c : ℝ → ℝ),
      u 0 = (x₀,v₀) → (∀ t, 0 ≤ c t) →
      (∀ t, HasDerivAt u (c t • P.field G a b (u t)) t) → ∀ t, 0 ≤ t → ‖u t‖ ≤ R := by
    intro u c hu hc hdu t ht
    have hz' : ∑ i, (u 0).2 i = 0 := by rw [hu]; exact hz
    have horb := fl_run_of_product G P a b u c (fun s _ => hdu s)
    have he := fl_initial_bound G P B hi a b ha hb (fun s => (u s).1) (fun s => (u s).2)
      hz' c (fun s _ => hc s) horb t ht
    rw [hu] at he
    exact hR (u t).1 (u t).2 he
  obtain ⟨u,hu,hdu⟩ := fl_peano_bounded_orbit _ (fl_field_cont G P a b) (x₀,v₀) R stay
  refine ⟨fun t => (u t).1, fun t => (u t).2, congrArg Prod.fst hu, congrArg Prod.snd hu, ?_⟩
  exact fl_run_of_product G P a b u (fun _ => 1) (fun t ht => by
    rw [one_smul]
    exact hdu t ht)

theorem prove_claim_1 : claim_1 := by
  intro n E _ _ _ G P a b ha hb
  refine ⟨P.unique, ?_, ?_⟩
  · intro x₀ v₀ hz
    obtain ⟨x,v,hx,hv,hr⟩ := fl_global G P a b ha hb x₀ v₀ hz
    refine ⟨x,v,hx,hv,?_⟩
    simpa only [FlCost.run, one_smul] using hr
  · intro x v hz hd
    apply fl_convergence G P a b ha hb x v hz
    simpa only [FlCost.run, one_smul] using hd

end Audit.A11423
