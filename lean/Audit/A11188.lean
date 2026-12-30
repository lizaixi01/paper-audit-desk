import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11188

open scoped RealInnerProductSpace
open Finset

-- The finite domain C represents a proper extended-real h, with value +∞ outside.
structure PGData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] where
  g : E → ℝ
  G : E → E
  h : E → ℝ
  C : Set E
  L : ℝ
  u : E
  -- [REPAIR] IMPLICIT_GUARD. The reciprocal step size and the displayed error terms require L > 0.
  pos : 0 < L
  grad : ∀ x, HasGradientAt g (G x) x
  lip : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖
  support : ∀ x y, g x + ⟪G x, y - x⟫ ≤ g y
  convex : ConvexOn ℝ C h
  lsc : ∀ r : ℝ, IsClosed {x | x ∈ C ∧ h x ≤ r}
  feasible : u ∈ C
  minimum : ∀ x ∈ C, g u + h u ≤ g x + h x

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def PGData.gap (P : PGData E) (z : E) :=
  P.g z + P.h z - (P.g P.u + P.h P.u)

noncomputable def PGData.q (P : PGData E) (c z : E) :=
  P.L / 2 * ‖z - c‖ ^ 2 + P.h z

def PGData.step (P : PGData E) (y e x : E) (ε : ℝ) : Prop :=
  let c := y - (1 / P.L) • (P.G y + e)
  x ∈ P.C ∧ ∃ p ∈ P.C, (∀ z ∈ P.C, P.q c p ≤ P.q c z) ∧ P.q c x ≤ ε + P.q c p

noncomputable def PGData.err (P : PGData E) (e : E) (ε : ℝ) :=
  ‖e‖ / P.L + Real.sqrt (2 * ε / P.L)

theorem PGData.nonneg (P : PGData E) {z : E} (hz : z ∈ P.C) : 0 ≤ P.gap z :=
  sub_nonneg.mpr (P.minimum z hz)

theorem PGData.gap_convex (P : PGData E) : ConvexOn ℝ P.C P.gap := by
  refine ⟨P.convex.1, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have id : a * ⟪P.G z, x - z⟫ + b * ⟪P.G z, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    simp [z]
  have hh := P.convex.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hh
  change P.gap z ≤ a * P.gap x + b * P.gap y
  unfold PGData.gap
  change P.h z ≤ _ at hh
  linarith only [hh, id, mul_le_mul_of_nonneg_left (P.support z x) ha,
    mul_le_mul_of_nonneg_left (P.support z y) hb,
    congrArg (fun t => t * (P.g z - (P.g P.u + P.h P.u))) hab]

-- Apply the mean value theorem to g along the segment minus its quadratic upper model.
theorem PGData.smooth (P : PGData E) (y x : E) :
    P.g x ≤ P.g y + ⟪P.G y, x - y⟫ + P.L / 2 * ‖x - y‖ ^ 2 := by
  let v := x - y
  let w (t : ℝ) := y + t • v
  let B := P.L / 2 * ‖v‖ ^ 2
  let F (t : ℝ) := P.g (w t) - t * t * B
  let D (t : ℝ) := ⟪P.G (w t), v⟫ - (1 * t + t * 1) * B
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    have hw : HasDerivAt w v t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add y)
    exact ((P.grad (w t)).hasFDerivAt.comp_hasDerivAt t hw).sub
      (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul_const B)
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have h := (real_inner_le_norm (P.G (w t) - P.G y) v).trans
    (mul_le_mul_of_nonneg_right (P.lip (w t) y) (norm_nonneg v))
  have wt : w t - y = t • v := add_sub_cancel_left _ _
  rw [inner_sub_left, wt, norm_smul, Real.norm_of_nonneg ht.1.le] at h
  have w1 : w 1 = x := by simp [w, v]
  have w0 : w 0 = y := by simp [w]
  simp only [D, F, w1, w0, sub_zero, div_one, B] at eq
  change P.g x ≤ P.g y + ⟪P.G y, v⟫ + P.L / 2 * ‖v‖ ^ 2
  linarith only [eq, h]

theorem pg_limit {r d : ℝ} (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → (1 - t) * r ≤ d) : r ≤ d := by
  by_contra! lt
  have hr : 0 < r := hd.trans_lt lt
  have ht : 0 < (r - d) / (2 * r) := div_pos (by linarith) (by positivity)
  have hu : (r - d) / (2 * r) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * r)).2
    (by linarith)
  linarith only [h _ ht hu, div_mul_cancel₀ (r - d) (by positivity : 2 * r ≠ 0), lt]

noncomputable def pg_q (L : ℝ) (h : E → ℝ) (c z : E) :=
  L / 2 * ‖z - c‖ ^ 2 + h z

omit [CompleteSpace E] in theorem pg_growth {L : ℝ} {h : E → ℝ} {C : Set E} {c p z : E}
    (hc : ConvexOn ℝ C h) (hp : p ∈ C) (hm : ∀ w ∈ C, pg_q L h c p ≤ pg_q L h c w)
    (hz : z ∈ C) : L / 2 * ‖p - z‖ ^ 2 ≤ pg_q L h c z - pg_q L h c p := by
  apply pg_limit (sub_nonneg.mpr (hm z hz))
  intro t ht ht1
  have ha := sub_nonneg.mpr ht1
  have hab : 1 - t + t = 1 := sub_add_cancel _ _
  have hh := hc.2 hp hz ha ht.le hab
  simp only [smul_eq_mul] at hh
  have hmin := hm _ (hc.1 hp hz ha ht.le hab)
  have hn : ‖(1 - t) • p + t • z - c‖ ^ 2 =
      (1 - t) * ‖p - c‖ ^ 2 + t * ‖z - c‖ ^ 2 - (1 - t) * t * ‖p - z‖ ^ 2 := by
    rw [show (1 - t) • p + t • z - c = (1 - t) • (p - c) + t • (z - c) by module,
      show p - z = (p - c) - (z - c) by module, norm_add_sq_real, norm_sub_sq_real (p - c) (z - c),
      norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg ht.le]
    ring
  apply le_of_mul_le_mul_left _ ht
  unfold pg_q at hmin ⊢
  rw [hn] at hmin
  linarith only [hmin, hh]

theorem PGData.growth (P : PGData E) {c p z : E} (hp : p ∈ P.C)
    (hm : ∀ w ∈ P.C, P.q c p ≤ P.q c w) (hz : z ∈ P.C) :
    P.L / 2 * ‖p - z‖ ^ 2 ≤ P.q c z - P.q c p := by
  exact pg_growth (L := P.L) (c := c) P.convex hp hm hz

theorem PGData.prox_bound (P : PGData E) {c x p z : E} {ε : ℝ}
    (hx : x ∈ P.C) (hp : p ∈ P.C) (hm : ∀ w ∈ P.C, P.q c p ≤ P.q c w)
    (he : P.q c x ≤ ε + P.q c p) (hz : z ∈ P.C) :
    P.q c x - P.q c z + P.L / 2 * ‖x - z‖ ^ 2 ≤
      ε + P.L * Real.sqrt (2 * ε / P.L) * ‖x - z‖ := by
  have hL := P.pos
  have hr : ‖x - p‖ ≤ Real.sqrt (2 * ε / P.L) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hL, norm_sub_rev x p]
    linarith only [P.growth hp hm hx, he]
  have hd := norm_sub_norm_le (x - z) (p - z)
  rw [sub_sub_sub_cancel_right] at hd
  have hdist : ‖x - z‖ ^ 2 - ‖p - z‖ ^ 2 ≤ 2 * Real.sqrt (2 * ε / P.L) * ‖x - z‖ := by
    linarith only [sq_nonneg (‖x - z‖ - ‖p - z‖),
      mul_le_mul_of_nonneg_right (hd.trans hr) (norm_nonneg (x - z))]
  linarith only [he, P.growth hp hm hz, mul_le_mul_of_nonneg_left hdist hL.le]

theorem PGData.expand_q (P : PGData E) (y e z : E) :
    P.q (y - (1 / P.L) • (P.G y + e)) z =
      P.L / 2 * ‖z - y‖ ^ 2 + ⟪P.G y, z - y⟫ + ⟪e, z - y⟫ +
      P.L / 2 * ‖(1 / P.L) • (P.G y + e)‖ ^ 2 + P.h z := by
  have hL := P.pos
  unfold PGData.q
  rw [show z - (y - (1 / P.L) • (P.G y + e)) = z - y + (1 / P.L) • (P.G y + e) by module, norm_add_sq_real, real_inner_comm ((1 / P.L) • (P.G y + e)),
    real_inner_smul_left, inner_add_left]
  field_simp
  ring

theorem PGData.descent (P : PGData E) {x y e z : E} {ε : ℝ}
    (hs : P.step y e x ε) (hz : z ∈ P.C) :
    2 * (P.gap x - P.gap z) / P.L + ‖x - z‖ ^ 2 ≤
    ‖y - z‖ ^ 2 + 2 * (ε / P.L) + 2 * P.err e ε * ‖x - z‖ := by
  have hL := P.pos
  obtain ⟨hx,p,hp,hm,he⟩ := hs
  have h := P.prox_bound hx hp hm he hz
  rw [P.expand_q, P.expand_q, norm_sub_rev z y] at h
  have hi := real_inner_le_norm e (z - x)
  rw [norm_sub_rev z x, show z - x = (z - y) - (x - y) by module, inner_sub_right] at hi
  unfold PGData.gap PGData.err
  field_simp
  linarith only [h, hi, P.smooth y x, P.support y z]

theorem PGData.eps_nonneg (P : PGData E) {x y e : E} {ε : ℝ} (hs : P.step y e x ε) :
    0 ≤ ε := by
  obtain ⟨hx,p,_,hm,he⟩ := hs
  linarith only [he, hm x hx]


theorem pg_energy_step {D A B a b r U : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r ^ 2 ≤ U)
    (hU : U ≤ (D + 2 * A + Real.sqrt (2 * B)) ^ 2 + 2 * b + 2 * a * r) :
    U ≤ (D + 2 * (A + a) + Real.sqrt (2 * (B + b))) ^ 2 := by
  let M := D + 2 * A + Real.sqrt (2 * (B + b))
  have hM : 0 ≤ M := by unfold M; positivity
  have haux : U ≤ M ^ 2 + 2 * a * r := by
    have hsm : Real.sqrt (2 * B) ≤ Real.sqrt (2 * (B + b)) :=
      Real.sqrt_le_sqrt (by linarith)
    unfold M
    linarith only [hU, Real.sq_sqrt (by positivity : 0 ≤ 2 * B),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * (B + b)),
      mul_le_mul_of_nonneg_left hsm (by positivity : 0 ≤ D + 2 * A)]
  have hbnd : r ≤ M + 2 * a := by
    by_contra! hgt
    have hprod := mul_pos (sub_pos.mpr hgt) (show 0 < r + M by linarith)
    linarith only [hprod, haux, hr, mul_nonneg ha hM]
  rw [show D + 2 * (A + a) + Real.sqrt (2 * (B + b)) = M + 2 * a by unfold M; ring]
  linarith only [haux, mul_le_mul_of_nonneg_left hbnd ha, mul_nonneg ha hM]

theorem pg_energy (D : ℝ) (a b r U : ℕ → ℝ) (hD : 0 ≤ D)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (h0 : U 0 ≤ D ^ 2)
    (hr : ∀ i, r i ^ 2 ≤ U (i + 1))
    (hs : ∀ i, U (i + 1) ≤ U i + 2 * b i + 2 * a i * r i) (k : ℕ) :
    U k ≤ (D + 2 * (∑ i ∈ range k, a i) + Real.sqrt (2 * ∑ i ∈ range k, b i)) ^ 2 := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ]
    exact pg_energy_step hD (sum_nonneg fun i _ => ha i) (sum_nonneg fun i _ => hb i)
      (ha k) (hb k) (hr k) (by linarith only [hs k, ih])

noncomputable def pg_mean (x : ℕ → E) (k : ℕ) :=
  (k : ℝ)⁻¹ • ∑ i ∈ range k, x (i + 1)

-- [REPAIR] SAFE_GENERALIZATION. Also prove feasibility of the mean, so the gap is finite.
def claim_1 : Prop :=
  ∀ (d : ℕ) (P : PGData (EuclideanSpace ℝ (Fin d)))
    (x e : ℕ → EuclideanSpace ℝ (Fin d)) (ε : ℕ → ℝ),
    (∀ i, P.step (x i) (e (i + 1)) (x (i + 1)) (ε (i + 1))) →
    ∀ k : ℕ, 1 ≤ k →
      pg_mean x k ∈ P.C ∧
      P.gap (pg_mean x k) ≤ P.L / (2 * (k : ℝ)) *
        (‖x 0 - P.u‖ + 2 * (∑ i ∈ range k, P.err (e (i + 1)) (ε (i + 1))) +
          Real.sqrt (2 * ∑ i ∈ range k, ε (i + 1) / P.L)) ^ 2

theorem prove_claim_1 : claim_1 := by
  intro d P x e ε hs k hk
  have hL := P.pos
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hmem (i : ℕ) : x (i + 1) ∈ P.C := (hs i).1
  have hsum : ∑ _i ∈ range k, (k : ℝ)⁻¹ = 1 := by
    simp [hk'.ne']
  have hw (i : ℕ) (_ : i ∈ range k) : 0 ≤ (k : ℝ)⁻¹ := by positivity
  have hm := P.convex.1.sum_mem hw hsum (fun i _ => hmem i)
  have hj := P.gap_convex.map_sum_le hw hsum (fun i _ => hmem i)
  rw [← Finset.smul_sum] at hm
  rw [← Finset.smul_sum, ← Finset.smul_sum, smul_eq_mul] at hj
  refine ⟨hm, hj.trans ?_⟩
  let a (i : ℕ) := P.err (e (i + 1)) (ε (i + 1))
  let b (i : ℕ) := ε (i + 1) / P.L
  let S (n : ℕ) := ∑ i ∈ range n, P.gap (x (i + 1))
  let U (n : ℕ) := 2 * S n / P.L + ‖x n - P.u‖ ^ 2
  have ha (i : ℕ) : 0 ≤ a i := by unfold a PGData.err; positivity
  have hb (i : ℕ) : 0 ≤ b i := div_nonneg (P.eps_nonneg (hs i)) hL.le
  have hr (i : ℕ) : ‖x (i + 1) - P.u‖ ^ 2 ≤ U (i + 1) := by
    have hS : 0 ≤ S (i + 1) := sum_nonneg fun j _ => P.nonneg (hmem j)
    unfold U
    exact le_add_of_nonneg_left (by positivity)
  have ht (i : ℕ) : U (i + 1) ≤ U i + 2 * b i + 2 * a i * ‖x (i + 1) - P.u‖ := by
    have h := P.descent (hs i) P.feasible
    rw [show P.gap P.u = 0 by simp [PGData.gap], sub_zero] at h
    unfold U S a b
    rw [sum_range_succ, mul_add, add_div]
    linarith only [h]
  have hU := pg_energy ‖x 0 - P.u‖ a b (fun i => ‖x (i + 1) - P.u‖) U
    (norm_nonneg _) ha hb (by simp [U, S]) hr ht k
  have hz := (le_add_of_nonneg_right (sq_nonneg ‖x k - P.u‖) :
    2 * S k / P.L ≤ U k).trans hU
  rw [div_le_iff₀ hL] at hz
  change (k : ℝ)⁻¹ * S k ≤ P.L / (2 * (k : ℝ)) *
    (‖x 0 - P.u‖ + 2 * (∑ i ∈ range k, a i) + Real.sqrt (2 * ∑ i ∈ range k, b i)) ^ 2
  field_simp
  linarith only [hz]


-- [REPAIR] IMPLICIT_GUARD. At i = 0 the predecessor is x 0 (natural subtraction).
-- Thus y 0 = x 0, matching v 0 = x 0 in the appendix.
noncomputable def pg_y (x : ℕ → E) (i : ℕ) :=
  x i + (((i : ℝ) - 1) / (i + 2)) • (x i - x (i - 1))

noncomputable def pg_w (x : ℕ → E) (u : E) (i : ℕ) :=
  x i - u + (((i : ℝ) - 1) / 2) • (x i - x (i - 1))

noncomputable def pg_z (x : ℕ → E) (u : E) (i : ℕ) :=
  (2 / ((i : ℝ) + 2)) • u + (1 - 2 / ((i : ℝ) + 2)) • x i

noncomputable def PGData.weighted (P : PGData E) (x : ℕ → E) (i : ℕ) :=
  if i = 0 then (0 : ℝ) else (((i : ℝ) + 1) / 2) ^ 2 * (2 * P.gap (x i) / P.L)

theorem PGData.compare_gap (P : PGData E) (x : ℕ → E)
    (hx : ∀ j, x (j + 1) ∈ P.C) (i : ℕ) :
    pg_z x P.u i ∈ P.C ∧ (((i : ℝ) + 2) / 2) ^ 2 * (2 * P.gap (pg_z x P.u i) / P.L)
      ≤ P.weighted x i := by
  have hu : P.gap P.u = 0 := by simp [PGData.gap]
  by_cases hi : i = 0
  · subst i
    simpa [pg_z, PGData.weighted, hu] using P.feasible
  have hi' : x i ∈ P.C := by
    cases i with
    | zero => contradiction
    | succ j => exact hx j
  have hL := P.pos
  let t := ((i : ℝ) + 2) / 2
  let s := 2 / ((i : ℝ) + 2)
  have ht : 0 < t := by unfold t; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : 0 ≤ 1 - s := by
    apply sub_nonneg.mpr
    unfold s
    rw [div_le_iff₀ (by positivity : 0 < (i : ℝ) + 2)]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hsum : s + (1 - s) = 1 := by ring
  refine ⟨P.convex.1 P.feasible hi' hs hs' hsum, ?_⟩
  have hg := P.gap_convex.2 P.feasible hi' hs hs' hsum
  rw [hu, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hg
  change P.gap (pg_z x P.u i) ≤ (1 - s) * P.gap (x i) at hg
  have hw : t ^ 2 * (1 - s) ≤ (((i : ℝ) + 1) / 2) ^ 2 := by
    have hts : t * s = 1 := by unfold t s; field_simp
    have he : t ^ 2 * (1 - s) = t ^ 2 - t := by
      linarith only [congrArg (fun r => t * r) hts]
    rw [he]
    unfold t
    linarith
  unfold PGData.weighted
  rw [ite_eq_right hi]
  change t ^ 2 * (2 * P.gap (pg_z x P.u i) / P.L) ≤ _
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hL.le
  linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg t),
    mul_le_mul_of_nonneg_right hw (P.nonneg hi')]

theorem pg_scale {t n a b X Y gx gz V L : ℝ} (ht : 0 ≤ t) (hn : t ≤ n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 ≤ X) (hw : t ^ 2 * (2 * gz / L) ≤ V)
    (h : 2 * (gx - gz) / L + X ^ 2 ≤ Y ^ 2 + 2 * b + 2 * a * X) :
    t ^ 2 * (2 * gx / L) + (t * X) ^ 2 ≤
      V + (t * Y) ^ 2 + 2 * (n ^ 2 * b) + 2 * (n * a) * (t * X) := by
  rw [mul_sub, sub_div] at h
  have hn' : t ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ ht hn 2
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t), hw,
    mul_le_mul_of_nonneg_right hn' hb, mul_le_mul_of_nonneg_right hn
      (by positivity : 0 ≤ a * t * X)]

omit [CompleteSpace E] in theorem pg_norm_scale (x : ℕ → E) (u : E) (i : ℕ) :
    ‖pg_w x u i‖ = (((i : ℝ) + 2) / 2) * ‖pg_y x i - pg_z x u i‖ ∧
    ‖pg_w x u (i + 1)‖ = (((i : ℝ) + 2) / 2) * ‖x (i + 1) - pg_z x u i‖ := by
  let t := ((i : ℝ) + 2) / 2
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 : pg_w x u i = t • (pg_y x i - pg_z x u i) := by
    unfold pg_w pg_y pg_z t
    match_scalars <;> field_simp; ring
  have h2 : pg_w x u (i + 1) = t • (x (i + 1) - pg_z x u i) := by
    unfold pg_w pg_z t
    rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    match_scalars <;> field_simp <;> ring
  rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg ht]
  exact ⟨rfl, rfl⟩


def claim_2 : Prop :=
  ∀ (d : ℕ) (P : PGData (EuclideanSpace ℝ (Fin d)))
    (x e : ℕ → EuclideanSpace ℝ (Fin d)) (ε : ℕ → ℝ),
    (∀ i, P.step (pg_y x i) (e (i + 1)) (x (i + 1)) (ε (i + 1))) →
    ∀ k : ℕ, 1 ≤ k →
      P.gap (x k) ≤ 2 * P.L / ((k : ℝ) + 1) ^ 2 *
        (‖x 0 - P.u‖ + 2 * (∑ i ∈ range k, ((i : ℝ) + 1) * P.err (e (i + 1)) (ε (i + 1))) +
          Real.sqrt (2 * ∑ i ∈ range k, ((i : ℝ) + 1) ^ 2 * (ε (i + 1) / P.L))) ^ 2

theorem prove_claim_2 : claim_2 := by
  intro d P x e ε hs k hk
  have hL := P.pos
  have hx (i : ℕ) : x (i + 1) ∈ P.C := (hs i).1
  let a (i : ℕ) := ((i : ℝ) + 1) * P.err (e (i + 1)) (ε (i + 1))
  let b (i : ℕ) := ((i : ℝ) + 1) ^ 2 * (ε (i + 1) / P.L)
  let U (i : ℕ) := P.weighted x i + ‖pg_w x P.u i‖ ^ 2
  have he (i : ℕ) : 0 ≤ P.err (e (i + 1)) (ε (i + 1)) := by unfold PGData.err; positivity
  have hb0 (i : ℕ) : 0 ≤ ε (i + 1) / P.L := div_nonneg (P.eps_nonneg (hs i)) hL.le
  have ha (i : ℕ) : 0 ≤ a i := mul_nonneg (by positivity) (he i)
  have hb (i : ℕ) : 0 ≤ b i := mul_nonneg (by positivity) (hb0 i)
  have hr (i : ℕ) : ‖pg_w x P.u (i + 1)‖ ^ 2 ≤ U (i + 1) := by
    apply le_add_of_nonneg_left
    unfold PGData.weighted
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    have hm := P.nonneg (hx i)
    positivity
  have ht (i : ℕ) :
      U (i + 1) ≤ U i + 2 * b i + 2 * a i * ‖pg_w x P.u (i + 1)‖ := by
    obtain ⟨hz, hw⟩ := P.compare_gap x hx i
    have h := pg_scale (n := (i : ℝ) + 1) (by positivity : 0 ≤ ((i : ℝ) + 2) / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) i]) (he i) (hb0 i) (norm_nonneg _) hw
      (P.descent (hs i) hz)
    obtain ⟨h1,h2⟩ := pg_norm_scale x P.u i
    have hw' : P.weighted x (i + 1) =
        (((i : ℝ) + 2) / 2) ^ 2 * (2 * P.gap (x (i + 1)) / P.L) := by
      unfold PGData.weighted
      rw [ite_eq_right (Nat.succ_ne_zero i), Nat.cast_add, Nat.cast_one]
      ring
    unfold U
    rw [hw', h1, h2]
    exact h
  have hU := pg_energy ‖x 0 - P.u‖ a b (fun i => ‖pg_w x P.u (i + 1)‖) U
    (norm_nonneg _) ha hb (by simp [U, PGData.weighted, pg_w]) hr ht k
  have hz := (le_add_of_nonneg_right (sq_nonneg ‖pg_w x P.u k‖) :
    P.weighted x k ≤ U k).trans hU
  unfold PGData.weighted at hz
  rw [ite_eq_right (Nat.ne_of_gt (show 0 < k from hk))] at hz
  change P.gap (x k) ≤ 2 * P.L / ((k : ℝ) + 1) ^ 2 *
    (‖x 0 - P.u‖ + 2 * (∑ i ∈ range k, a i) + Real.sqrt (2 * ∑ i ∈ range k, b i)) ^ 2
  field_simp at hz ⊢
  linarith only [hz]


def PGData.strong (P : PGData E) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ x y, P.g x + ⟪P.G x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ P.g y

theorem pg_factor (r : ℝ) (a : ℕ → ℝ) (hr : 0 < r) (k : ℕ) :
    ∑ i ∈ range k, r ^ (k - (i + 1)) * a i =
      r ^ k * ∑ i ∈ range k, (r ^ (i + 1))⁻¹ * a i := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mul_assoc, pow_sub₀ _ hr.ne' (mem_range.mp hi)]

-- A convex combination of the minimizer and the preceding iterate.
noncomputable def PGData.mix (P : PGData E) (a : ℝ) (x : E) :=
  a • P.u + (1 - a) • x

theorem PGData.mix_bound (P : PGData E) {μ a : ℝ} (hs : P.strong μ) (ha : 0 ≤ a)
    (ha' : a ≤ 1) {x : E} (hx : x ∈ P.C) :
    P.mix a x ∈ P.C ∧ P.gap (P.mix a x) + μ / 2 * a * (1 - a) * ‖x - P.u‖ ^ 2 ≤
      (1 - a) * P.gap x := by
  have hb := sub_nonneg.mpr ha'
  have hab : a + (1 - a) = 1 := by ring
  refine ⟨P.convex.1 P.feasible hx ha hb hab, ?_⟩
  have hh := P.convex.2 P.feasible hx ha hb hab
  simp only [smul_eq_mul] at hh
  change P.h (P.mix a x) ≤ _ at hh
  have h1 := hs.2 (P.mix a x) P.u
  have h2 := hs.2 (P.mix a x) x
  rw [show P.u - P.mix a x = -((1 - a) • (x - P.u)) by unfold PGData.mix; module,
    inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_of_nonneg hb] at h1
  rw [show x - P.mix a x = a • (x - P.u) by unfold PGData.mix; module,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ha] at h2
  unfold PGData.gap
  linarith only [hh, mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem PGData.gap_growth (P : PGData E) {μ : ℝ} (hs : P.strong μ) {x : E} (hx : x ∈ P.C) :
    μ / 2 * ‖x - P.u‖ ^ 2 ≤ P.gap x := by
  apply pg_limit (P.nonneg hx)
  intro t ht ht'
  obtain ⟨hz, hb⟩ := P.mix_bound hs (sub_nonneg.mpr ht') (by linarith : 1 - t ≤ 1) hx
  apply le_of_mul_le_mul_left _ ht
  linarith only [hb, P.nonneg hz]

noncomputable def pg_mag (L : ℝ) (e : E) (ε : ℝ) := ‖e‖ + Real.sqrt (2 * L * ε)

theorem PGData.sc_descent (P : PGData E) {μ : ℝ} (hg : P.strong μ) {x y e z : E} {ε : ℝ}
    (hs : P.step y e x ε) (hz : z ∈ P.C) :
    P.gap x + P.L / 2 * ‖x - z‖ ^ 2 ≤
      P.gap z + (P.L - μ) / 2 * ‖y - z‖ ^ 2 + ε + pg_mag P.L e ε * ‖x - z‖ := by
  have hL := P.pos
  have hsqrt : P.L * Real.sqrt (2 * ε / P.L) = Real.sqrt (2 * P.L * ε) := by
    have hrev : 2 * P.L * ε = P.L ^ 2 * (2 * ε / P.L) := by field_simp
    rw [hrev, Real.sqrt_mul (sq_nonneg P.L), Real.sqrt_sq hL.le]
  obtain ⟨hx,p,hp,hm,he⟩ := hs
  have h := P.prox_bound hx hp hm he hz
  rw [P.expand_q, P.expand_q, norm_sub_rev z y, hsqrt] at h
  have hi := real_inner_le_norm e (z - x)
  rw [norm_sub_rev z x, show z - x = (z - y) - (x - y) by module, inner_sub_right] at hi
  have ht := hg.2 y z
  rw [norm_sub_rev z y] at ht
  unfold PGData.gap pg_mag
  linarith only [h, hi, P.smooth y x, ht]

-- [REPAIR] IMPLICIT_GUARD. Use x 0 for the missing predecessor, consistently with v 0 = x 0.
noncomputable def pg_sy (x : ℕ → E) (a : ℝ) (i : ℕ) :=
  x i + ((1 - a) / (1 + a)) • (x i - x (i - 1))

noncomputable def PGData.sw (P : PGData E) (x : ℕ → E) (a : ℝ) (i : ℕ) :=
  x i - P.mix a (x (i - 1))

theorem PGData.geometry (P : PGData E) {μ a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : μ = P.L * a ^ 2) (x : ℕ → E) (i : ℕ) :
    (P.L - μ) / 2 * ‖pg_sy x a i - P.mix a (x i)‖ ^ 2 ≤
    (1 - a) * (P.L / 2 * ‖P.sw x a i‖ ^ 2) + μ / 2 * a * (1 - a) * ‖x i - P.u‖ ^ 2 := by
  let w := P.sw x a i
  let v := x i - P.u
  let y := pg_sy x a i - P.mix a (x i)
  have h1 : 0 < 1 + a := by positivity
  have hid : (1 + a) • y = w + a ^ 2 • v := by
    unfold y w v pg_sy PGData.sw PGData.mix
    match_scalars <;> field_simp <;> ring
  have hs := congrArg (fun z : E => ‖z‖ ^ 2) hid
  simp only [norm_smul, Real.norm_of_nonneg h1.le, norm_add_sq_real, real_inner_smul_right,
    Real.norm_of_nonneg (sq_nonneg a)] at hs
  have hw := sq_nonneg ‖w - a • v‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ha] at hw
  have hi : (1 + a) * ‖y‖ ^ 2 ≤ ‖w‖ ^ 2 + a ^ 3 * ‖v‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ h1
    linarith only [hs, mul_nonneg ha hw]
  rw [he]
  change (P.L - P.L * a ^ 2) / 2 * ‖y‖ ^ 2 ≤
    (1 - a) * (P.L / 2 * ‖w‖ ^ 2) + P.L * a ^ 2 / 2 * a * (1 - a) * ‖v‖ ^ 2
  linarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg P.pos.le (sub_nonneg.mpr ha'))]

noncomputable def pg_conv (r : ℝ) (a : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, r ^ (n - (i + 1)) * a i

theorem pg_conv_step (r : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    pg_conv r a (n + 1) = r * pg_conv r a n + a n := by
  unfold pg_conv
  rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show n + 1 - (i + 1) = n - (i + 1) + 1 by omega, pow_succ]
  ring

theorem pg_conv_pos {r : ℝ} {a : ℕ → ℝ} (hr : 0 ≤ r) (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    0 ≤ pg_conv r a n := sum_nonneg fun i _ => mul_nonneg (pow_nonneg hr _) (ha i)

theorem pg_sc_energy (D C q : ℝ) (A B R U : ℕ → ℝ)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) (h0 : U 0 ≤ D ^ 2)
    (hr : ∀ i, R i ^ 2 ≤ U (i + 1))
    (hs : ∀ i, U (i + 1) ≤ q * U i + B i + C * A i * R i) (k : ℕ) :
    U k ≤ ((Real.sqrt q) ^ k * D + pg_conv (Real.sqrt q) A k * C +
      Real.sqrt (pg_conv q B k)) ^ 2 := by
  induction k with
  | zero => simpa [pg_conv] using h0
  | succ k ih =>
    let r := Real.sqrt q
    let M := r ^ k * D + pg_conv r A k * C
    let N := pg_conv q B k
    have hN : 0 ≤ N := pg_conv_pos hq hb k
    have hM : 0 ≤ M := add_nonneg (by unfold r; positivity)
      (mul_nonneg (pg_conv_pos (Real.sqrt_nonneg q) ha k) hC)
    have hA := ha k
    have hB := hb k
    have hk : U (k + 1) ≤
        (r * M + 2 * 0 + Real.sqrt (2 * (q * N / 2))) ^ 2 +
          2 * (B k / 2) + 2 * (C * A k / 2) * R k := by
      rw [show 2 * (q * N / 2) = q * N by ring, Real.sqrt_mul hq N]
      change U k ≤ (M + Real.sqrt N) ^ 2 at ih
      unfold r
      rw [mul_zero, add_zero, ← mul_add, mul_pow, Real.sq_sqrt hq]
      linarith only [hs k, mul_le_mul_of_nonneg_left ih hq]
    have ht := pg_energy_step (mul_nonneg (Real.sqrt_nonneg q) hM) le_rfl
      (by positivity : 0 ≤ q * N / 2) (by positivity : 0 ≤ C * A k / 2)
      (by positivity : 0 ≤ B k / 2) (hr k) hk
    rw [show 2 * (q * N / 2 + B k / 2) = q * N + B k by ring] at ht
    rw [pg_conv_step, pg_conv_step, pow_succ (Real.sqrt q) k]
    unfold M N r at ht
    linarith only [ht]


theorem PGData.sc_iterate (P : PGData E) {μ a : ℝ} (hg : P.strong μ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (he : μ = P.L * a ^ 2) (x e : ℕ → E) (ε : ℕ → ℝ)
    (hs : ∀ i, P.step (pg_sy x a i) (e (i + 1)) (x (i + 1)) (ε (i + 1)))
    (hx0 : x 0 ∈ P.C) (k : ℕ) :
    P.gap (x k) ≤
      (Real.sqrt (1 - a) ^ k * Real.sqrt (2 * P.gap (x 0)) +
        pg_conv (Real.sqrt (1 - a)) (fun i => pg_mag P.L (e (i + 1)) (ε (i + 1))) k *
          Real.sqrt (2 / μ) + Real.sqrt (pg_conv (1 - a) (fun i => ε (i + 1)) k)) ^ 2 := by
  have hL := P.pos
  have hμ := hg.1
  have hx (i : ℕ) : x i ∈ P.C := by
    cases i with
    | zero => exact hx0
    | succ j => exact (hs j).1
  let A (i : ℕ) := pg_mag P.L (e (i + 1)) (ε (i + 1))
  let B (i : ℕ) := ε (i + 1)
  let W (i : ℕ) := ‖P.sw x a i‖
  let U (i : ℕ) := P.gap (x i) + P.L / 2 * W i ^ 2
  let R (i : ℕ) := Real.sqrt (μ / 2) * W (i + 1)
  have hA (i : ℕ) : 0 ≤ A i := by unfold A pg_mag; positivity
  have hB (i : ℕ) : 0 ≤ B i := P.eps_nonneg (hs i)
  have hm : μ ≤ P.L := by
    rw [he]
    exact mul_le_of_le_one_right hL.le (by nlinarith)
  have h0 : U 0 ≤ Real.sqrt (2 * P.gap (x 0)) ^ 2 := by
    have hW : P.sw x a 0 = a • (x 0 - P.u) := by
      unfold PGData.sw PGData.mix
      rw [Nat.zero_sub]
      module
    unfold U W
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (P.nonneg hx0)), hW,
      norm_smul, Real.norm_of_nonneg ha]
    have hu := P.gap_growth hg hx0
    rw [he] at hu
    linarith only [hu]
  have hr (i : ℕ) : R i ^ 2 ≤ U (i + 1) := by
    unfold R U
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ μ / 2)]
    linarith only [P.nonneg (hx (i + 1)), mul_le_mul_of_nonneg_right hm (sq_nonneg (W (i + 1)))]
  have hstep (i : ℕ) : U (i + 1) ≤ (1 - a) * U i + B i + Real.sqrt (2 / μ) * A i * R i := by
    obtain ⟨hz, hmix⟩ := P.mix_bound hg ha ha' (hx i)
    have hd := P.sc_descent hg (hs i) hz
    have hc : Real.sqrt (2 / μ) * A i * R i = A i * W (i + 1) := by
      have hprod : Real.sqrt (2 / μ) * Real.sqrt (μ / 2) = 1 := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 / μ), show 2 / μ * (μ / 2) = 1 by field_simp,
          Real.sqrt_one]
      unfold R
      rw [show Real.sqrt (2 / μ) * A i * (Real.sqrt (μ / 2) * W (i + 1)) =
        Real.sqrt (2 / μ) * Real.sqrt (μ / 2) * (A i * W (i + 1)) by ring, hprod, one_mul]
    rw [hc]
    have hw : P.sw x a (i + 1) = x (i + 1) - P.mix a (x i) := by
      unfold PGData.sw
      rw [Nat.add_sub_cancel]
    unfold U W A B
    rw [hw]
    linarith only [hd, hmix, P.geometry ha ha' he x i]
  exact (le_add_of_nonneg_right (show 0 ≤ P.L / 2 * W k ^ 2 by positivity)).trans
    (pg_sc_energy (Real.sqrt (2 * P.gap (x 0))) (Real.sqrt (2 / μ)) (1 - a) A B R U
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (sub_nonneg.mpr ha') hA hB h0 hr hstep k)

theorem PGData.sc_last (P : PGData E) (hg : P.strong P.L) {x y e : E} {ε : ℝ}
    (hs : P.step y e x ε) : P.gap x ≤ ε + pg_mag P.L e ε ^ 2 / (2 * P.L) := by
  have hd := P.sc_descent hg hs P.feasible
  rw [show P.gap P.u = 0 by simp [PGData.gap], sub_self, zero_div, zero_mul] at hd
  have hL := P.pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hd hL.le,
    sq_nonneg (P.L * ‖x - P.u‖ - pg_mag P.L e ε)]

-- [REPAIR] IMPLICIT_GUARD. With positive contraction factor, an infinite initial objective gives RHS +∞.
noncomputable def PGData.with_initial (P : PGData E) (x : E) (b : ℝ) : WithTop ℝ := by
  classical
  exact if x ∈ P.C then (b : WithTop ℝ) else ⊤

-- [REPAIR] IMPLICIT_GUARD. At step one TeX L594 uses (1 - √(μ/L))^(-1/2). This is not real for μ > L and is undefined for μ = L, so only the factored bound requires μ < L.
-- [REPAIR] SAFE_GENERALIZATION. At μ = L give a direct last-step estimate independent of the initial value.
def claim_3 : Prop :=
  ∀ (d : ℕ) (P : PGData (EuclideanSpace ℝ (Fin d)))
    (x e : ℕ → EuclideanSpace ℝ (Fin d)) (ε : ℕ → ℝ) (μ : ℝ),
    P.strong μ → μ ≤ P.L →
    let a := Real.sqrt (μ / P.L)
    let q := 1 - a
    (∀ i, P.step (pg_sy x a i) (e (i + 1)) (x (i + 1)) (ε (i + 1))) →
    ∀ k : ℕ, 1 ≤ k →
      (μ < P.L → (P.gap (x k) : WithTop ℝ) ≤ P.with_initial (x 0)
        (q ^ k * (Real.sqrt (2 * P.gap (x 0)) +
          (∑ i ∈ range k, (Real.sqrt q ^ (i + 1))⁻¹ * pg_mag P.L (e (i + 1)) (ε (i + 1))) *
            Real.sqrt (2 / μ) +
          Real.sqrt (∑ i ∈ range k, (q ^ (i + 1))⁻¹ * ε (i + 1))) ^ 2)) ∧
      (μ = P.L → P.gap (x k) ≤ ε k + pg_mag P.L (e k) (ε k) ^ 2 / (2 * P.L))

theorem prove_claim_3 : claim_3 := by
  intro d P x e ε μ hg hμ a q hs k hk
  have hL := P.pos
  have hm := hg.1
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha' : a ≤ 1 := (Real.sqrt_le_left zero_le_one).2 (by
    rw [one_pow, div_le_iff₀ hL, one_mul]
    exact hμ)
  have he : μ = P.L * a ^ 2 := by
    unfold a
    rw [Real.sq_sqrt (by positivity : 0 ≤ μ / P.L), mul_div_cancel₀ _ hL.ne']
  constructor
  · intro hlt
    by_cases hx : x 0 ∈ P.C
    · simp only [PGData.with_initial, ite_eq_left hx, WithTop.coe_le_coe]
      have hq : 0 < q := by
        apply sub_pos.mpr
        unfold a
        rw [Real.sqrt_lt (by positivity : 0 ≤ μ / P.L) zero_le_one, one_pow, div_lt_iff₀ hL, one_mul]
        exact hlt
      have h := P.sc_iterate hg ha ha' he x e ε hs hx k
      unfold pg_conv at h
      have hr := Real.sqrt_pos.mpr hq
      have eq : q ^ k = (Real.sqrt q ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt hq.le]
      have hroot : Real.sqrt (q ^ k) = Real.sqrt q ^ k := by
        rw [eq, Real.sqrt_sq (pow_nonneg hr.le k)]
      rw [pg_factor (Real.sqrt q) _ hr k, pg_factor q _ hq k, Real.sqrt_mul (pow_nonneg hq.le k),
        hroot] at h
      refine h.trans (le_of_eq ?_)
      conv_rhs => lhs; rw [eq]
      unfold q
      ring
    · simp [PGData.with_initial, hx]
  · intro hEq
    rw [hEq] at hg
    cases k with
    | zero => omega
    | succ j => exact P.sc_last hg (hs j)


def claim_4 : Prop :=
  ∀ (u S w : ℕ → ℝ), (∀ i, 0 ≤ u i) → Monotone S → u 0 ^ 2 ≤ S 0 →
    (∀ i, 0 ≤ w i) →
    (∀ k : ℕ, 1 ≤ k → u k ^ 2 ≤ S k + ∑ i ∈ range k, w (i + 1) * u (i + 1)) →
    ∀ k : ℕ, 1 ≤ k →
      let A := (∑ i ∈ range k, w (i + 1)) / 2
      u k ≤ A + Real.sqrt (S k + A ^ 2)

theorem prove_claim_4 : claim_4 := by
  intro u S w hu hS h0 hw hs k _ A
  obtain ⟨j, hj, hmax⟩ := (range (k + 1)).exists_max_image u
    ⟨k, mem_range.mpr (Nat.lt_succ_self k)⟩
  have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  have bound : u j ^ 2 ≤ S j + ∑ i ∈ range j, w (i + 1) * u (i + 1) := by
    cases j with
    | zero => simpa using h0
    | succ n => exact hs _ (Nat.succ_pos n)
  have hsum : (∑ i ∈ range j, w (i + 1) * u (i + 1)) ≤
      (∑ i ∈ range k, w (i + 1)) * u j := by
    rw [Finset.sum_mul]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (range_mono hjk)
      (fun i _ _ => mul_nonneg (hw (i + 1)) (hu j)))
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact mul_le_mul_of_nonneg_left (hmax _ (mem_range.mpr (by omega))) (hw _)
  refine (hmax k (mem_range.mpr (Nat.lt_succ_self k))).trans ?_
  rw [add_comm A, ← sub_le_iff_le_add]
  apply Real.le_sqrt_of_sq_le
  unfold A
  linarith only [bound, hS hjk, hsum]

-- [REPAIR] IMPLICIT_GUARD. As for the iterative bounds, the proximal scale L is positive.
-- [REPAIR] SAFE_GENERALIZATION. An arbitrary center c includes every shifted gradient step.
-- Only the proximal minimum must be attained. We drop attainment of the minimum of g+h (TeX L495), closed sublevels of h and all smooth summand assumptions.
def claim_5 : Prop :=
  ∀ (d : ℕ) (L ε : ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (c x : EuclideanSpace ℝ (Fin d)),
    0 < L → ConvexOn ℝ C h → x ∈ C →
    (∃ p ∈ C, (∀ z ∈ C, pg_q L h c p ≤ pg_q L h c z) ∧ pg_q L h c x ≤ ε + pg_q L h c p) →
    ∃ f : EuclideanSpace ℝ (Fin d), ‖f‖ ≤ Real.sqrt (2 * ε / L) ∧
      ∀ z ∈ C, ⟪L • (c - x - f), z - x⟫ - ε ≤ h z - h x

theorem prove_claim_5 : claim_5 := by
  intro d L ε C h c x hL hc hx hm
  obtain ⟨p,hp,hmin,he⟩ := hm
  refine ⟨p - x, ?_, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hL]
    linarith only [pg_growth hc hp hmin hx, he]
  intro z hz
  have hb := pg_growth hc hp hmin hz
  unfold pg_q at he hb
  rw [show c - x - (p - x) = c - p by module, real_inner_smul_left]
  have h1 : ‖z - c‖ ^ 2 = ‖p - z‖ ^ 2 + 2 * ⟪c - p, p - z⟫ + ‖c - p‖ ^ 2 := by
    rw [norm_sub_rev z c, show c - z = (c - p) + (p - z) by module, norm_add_sq_real]
    ring
  have h2 : ‖x - c‖ ^ 2 = ‖p - x‖ ^ 2 + 2 * ⟪c - p, p - x⟫ + ‖c - p‖ ^ 2 := by
    rw [norm_sub_rev x c, show c - x = (c - p) + (p - x) by module, norm_add_sq_real]
    ring
  rw [h1] at hb
  rw [h2] at he
  rw [show z - x = (p - x) - (p - z) by module, inner_sub_right (c - p) (p - x) (p - z)]
  linarith only [he, hb, mul_nonneg hL.le (sq_nonneg ‖p - x‖)]

end Audit.A11188
