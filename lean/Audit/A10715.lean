import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10715

open Finset

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- The paper defines convexity by the supporting-plane inequality.
def supports58 (f : E → ℝ) : Prop :=
  ∀ x y : E, f y + inner ℝ (gradient f y) (x - y) ≤ f x

def smooth58 (β : ℝ) (f : E → ℝ) : Prop :=
  ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ β * ‖x - y‖

noncomputable def update58 (f : E → ℝ) (a : ℝ) (x : E) : E :=
  x - a • gradient f x


-- Derive the quadratic upper estimate from Lipschitz continuity of the
-- actual gradient, by differentiating on the line through x in direction d.
theorem descent58 {f : E → ℝ} {β : ℝ} (hf : Differentiable ℝ f)
    (hs : smooth58 β f) (x d : E) :
    f (x + d) ≤ f x + inner ℝ (gradient f x) d + β / 2 * ‖d‖ ^ 2 := by
  let c := β / 2 * ‖d‖ ^ 2
  let q := fun t : ℝ => f (x + t • d) - t * inner ℝ (gradient f x) d - t * t * c
  have hd (t : ℝ) : HasDerivAt q
      (inner ℝ (gradient f (x + t • d)) d - 1 * inner ℝ (gradient f x) d -
        (1 * t + t * 1) * c) t := by
    have ht := hasDerivAt_id' t
    have hp : HasDerivAt (fun s : ℝ => x + s • d) d t := by
      simpa only [one_smul] using (ht.smul_const d).const_add x
    have hl : HasDerivAt (fun s : ℝ => f (x + s • d))
        (inner ℝ (gradient f (x + t • d)) d) t := by
      rw [inner_gradient_left]
      exact (hf (x + t • d)).hasFDerivAt.comp_hasDerivAt t hp
    exact (hl.sub (ht.mul_const _)).sub ((ht.mul ht).mul_const c)
  have hq : Differentiable ℝ q := fun t => (hd t).differentiableAt
  have hm : AntitoneOn q (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hq.continuous.continuousOn
      hq.differentiableOn
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have hb := (real_inner_le_norm (gradient f (x + t • d) - gradient f x) d).trans
      (mul_le_mul_of_nonneg_right (hs (x + t • d) x) (norm_nonneg d))
    rw [inner_sub_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht0] at hb
    rw [(hd t).deriv]
    dsimp [c]
    linarith only [hb]
  have hz : q 1 ≤ q 0 := hm (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp only [q, zero_smul, one_smul, add_zero, zero_mul, sub_zero, one_mul, c] at hz
  linarith only [hz]


-- Test the supporting plane at y against the quadratic upper bound at x.
theorem gap58 {f : E → ℝ} {β : ℝ} (hb : 0 < β) (hf : Differentiable ℝ f)
    (hc : supports58 f) (hs : smooth58 β f) (x y : E) :
    β⁻¹ / 2 * ‖gradient f x - gradient f y‖ ^ 2 ≤
      f x - f y - inner ℝ (gradient f y) (x - y) := by
  let g := gradient f x - gradient f y
  have h := (hc (x + (-β⁻¹) • g) y).trans (descent58 hf hs x ((-β⁻¹) • g))
  rw [← sub_add_eq_add_sub, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.mpr hb)] at h
  have hi : inner ℝ (gradient f x) g - inner ℝ (gradient f y) g = ‖g‖ ^ 2 := by
    rw [← inner_sub_left]
    exact real_inner_self_eq_norm_sq g
  have he : β * β⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
  change β⁻¹ / 2 * ‖g‖ ^ 2 ≤ _
  linarith only [h, congrArg (fun r : ℝ => β⁻¹ * r) hi,
    congrArg (fun r : ℝ => r * β⁻¹ * ‖g‖ ^ 2) he]

theorem cocoercive58 {f : E → ℝ} {β : ℝ} (hb : 0 < β) (hf : Differentiable ℝ f)
    (hc : supports58 f) (hs : smooth58 β f) (x y : E) :
    β⁻¹ * ‖gradient f x - gradient f y‖ ^ 2 ≤
      inner ℝ (x - y) (gradient f x - gradient f y) := by
  have hy := gap58 hb hf hc hs y x
  rw [norm_sub_rev, ← neg_sub x y, inner_neg_right] at hy
  rw [real_inner_comm, inner_sub_left]
  linarith only [gap58 hb hf hc hs x y, hy]

theorem contraction58 {f : E → ℝ} {β a : ℝ} (hb : 0 < β) (hf : Differentiable ℝ f)
    (hc : supports58 f) (hs : smooth58 β f) (ha : 0 ≤ a) (hu : a ≤ 2 / β)
    (x y : E) : ‖update58 f a x - update58 f a y‖ ≤ ‖x - y‖ := by
  rw [div_eq_mul_inv] at hu
  have h := mul_le_mul_of_nonneg_right hu (sq_nonneg ‖gradient f x - gradient f y‖)
  have he : a * ‖gradient f x - gradient f y‖ ^ 2 ≤
      2 * inner ℝ (x - y) (gradient f x - gradient f y) := by
    linarith only [h, cocoercive58 hb hf hc hs x y]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold update58
  rw [sub_sub_sub_comm, ← smul_sub, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  linarith only [mul_le_mul_of_nonneg_left he ha]

theorem loss58 {f : E → ℝ} {L : ℝ} (hc : supports58 f)
    (hl : ∀ x, ‖gradient f x‖ ≤ L) (x y : E) :
    |f x - f y| ≤ L * ‖x - y‖ := by
  have oneSide (u v : E) : f u - f v ≤ L * ‖u - v‖ := by
    have h := hc v u
    rw [← neg_sub u v, inner_neg_right] at h
    have he := (real_inner_le_norm (gradient f u) (u - v)).trans
      (mul_le_mul_of_nonneg_right (hl u) (norm_nonneg _))
    linarith only [h, he]
  have h := oneSide y x
  rw [norm_sub_rev] at h
  exact abs_le.mpr ⟨by linarith only [h], oneSide x y⟩



variable {Z : Type} {n T : ℕ}

-- A common path selects the training indices in temporal order, starting
-- with the first update at index zero. No independence is used.
noncomputable def sgm58 (f : Z → E → ℝ) (w : E) (S : Fin n → Z) :
    {T : ℕ} → (Fin T → ℝ) → (Fin T → Fin n) → E
  | 0, _, _ => w
  | t+1, a, p => update58 (f (S (p (Fin.last t)))) (a (Fin.last t))
      (sgm58 f w S (fun i : Fin t => a i.castSucc) (fun i => p i.castSucc))

def adjacent58 (S S' : Fin n → Z) : Prop :=
  ∃ k : Fin n, ∀ i : Fin n, i ≠ k → S i = S' i

theorem step58 {β L a : ℝ} {f : Z → E → ℝ} (hb : 0 < β)
    (hf : ∀ z, Differentiable ℝ (f z)) (hc : ∀ z, supports58 (f z))
    (hs : ∀ z, smooth58 β (f z)) (hl : ∀ z x, ‖gradient (f z) x‖ ≤ L)
    {S S' : Fin n → Z} {k : Fin n} (hk : ∀ i, i ≠ k → S i = S' i)
    (ha : 0 ≤ a ∧ a ≤ 2 / β) (x y : E) (i : Fin n) :
    ‖update58 (f (S i)) a x - update58 (f (S' i)) a y‖ ≤
      ‖x - y‖ + if i = k then 2 * L * a else 0 := by
  by_cases h : i = k
  · rw [ite_eq_left h]
    unfold update58
    rw [sub_sub_sub_comm]
    apply (norm_sub_le _ _).trans
    refine add_le_add le_rfl ((norm_sub_le _ _).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
    linarith only [mul_le_mul_of_nonneg_left (hl (S i) x) ha.1,
      mul_le_mul_of_nonneg_left (hl (S' i) y) ha.1]
  · rw [ite_eq_right h, add_zero, hk i h]
    exact contraction58 hb (hf _) (hc _) (hs _) ha.1 ha.2 x y

theorem path58 {β L : ℝ} {f : Z → E → ℝ} (hb : 0 < β)
    (hf : ∀ z, Differentiable ℝ (f z)) (hc : ∀ z, supports58 (f z))
    (hs : ∀ z, smooth58 β (f z)) (hl : ∀ z x, ‖gradient (f z) x‖ ≤ L)
    {S S' : Fin n → Z} {k : Fin n} (hk : ∀ i, i ≠ k → S i = S' i)
    (w : E) (a : Fin T → ℝ) (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 2 / β) (p : Fin T → Fin n) :
    ‖sgm58 f w S a p - sgm58 f w S' a p‖ ≤
      ∑ t : Fin T, if p t = k then 2 * L * a t else 0 := by
  induction T with
  | zero => simp [sgm58]
  | succ t ih =>
    rw [sgm58, sgm58, Fin.sum_univ_castSucc]
    apply (step58 hb hf hc hs hl hk (ha (Fin.last t)) _ _ (p (Fin.last t))).trans
    exact add_le_add (ih (fun i => a i.castSucc) (fun i => ha i.castSucc)
      (fun i => p i.castSucc)) le_rfl


-- The law is arbitrary on the entire path space. With replacement the
-- uniform product law has these marginals. Cycling through a uniformly
-- chosen permutation also has them, since a fixed position is uniform.
def sampling58 (μ : (Fin T → Fin n) → ℝ) : Prop :=
  (∀ p, 0 ≤ μ p) ∧ (∑ p, μ p) = 1 ∧
    ∀ (t : Fin T) (i : Fin n), (∑ p, if p t = i then μ p else 0) = 1 / (n : ℝ)

noncomputable def mean58 (μ : (Fin T → Fin n) → ℝ) (u : (Fin T → Fin n) → ℝ) : ℝ :=
  ∑ p, μ p * u p

theorem meanMono58 {μ : (Fin T → Fin n) → ℝ} (hp : sampling58 μ)
    {u v : (Fin T → Fin n) → ℝ} (h : ∀ p, u p ≤ v p) : mean58 μ u ≤ mean58 μ v :=
  Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p) (hp.1 p)

theorem meanPath58 {μ : (Fin T → Fin n) → ℝ} (hp : sampling58 μ)
    {β L : ℝ} {f : Z → E → ℝ} (hb : 0 < β)
    (hf : ∀ z, Differentiable ℝ (f z)) (hc : ∀ z, supports58 (f z))
    (hs : ∀ z, smooth58 β (f z)) (hl : ∀ z x, ‖gradient (f z) x‖ ≤ L)
    {S S' : Fin n → Z} (hS : adjacent58 S S') (w : E)
    (a : Fin T → ℝ) (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 2 / β) :
    mean58 μ (fun p => ‖sgm58 f w S a p - sgm58 f w S' a p‖) ≤
      2 * L / (n : ℝ) * ∑ t, a t := by
  obtain ⟨k, hk⟩ := hS
  refine (meanMono58 hp (path58 hb hf hc hs hl hk w a ha)).trans_eq ?_
  unfold mean58
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro t _
  have h : (∑ p, μ p * (if p t = k then 2 * L * a t else 0)) =
      (∑ p, if p t = k then μ p else 0) * (2 * L * a t) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro p _
    by_cases e : p t = k <;> simp [e]
  rw [h, hp.2.2 t k]
  ring

noncomputable def diff58 (f : Z → E → ℝ) (w : E) (a : Fin T → ℝ)
    (S S' : Fin n → Z) (z : Z) (p : Fin T → Fin n) : ℝ :=
  f z (sgm58 f w S a p) - f z (sgm58 f w S' a p)

theorem meanLoss58 {μ : (Fin T → Fin n) → ℝ} (hp : sampling58 μ)
    {β L : ℝ} {f : Z → E → ℝ} (hb : 0 < β)
    (hf : ∀ z, Differentiable ℝ (f z)) (hc : ∀ z, supports58 (f z))
    (hs : ∀ z, smooth58 β (f z)) (hl : ∀ z x, ‖gradient (f z) x‖ ≤ L)
    {S S' : Fin n → Z} (hS : adjacent58 S S') (w : E)
    (a : Fin T → ℝ) (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 2 / β) (z : Z) :
    mean58 μ (fun p => |diff58 f w a S S' z p|) ≤
      2 * L ^ 2 / (n : ℝ) * ∑ t, a t := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (hl z w)
  calc
    _ ≤ mean58 μ (fun p => L * ‖sgm58 f w S a p - sgm58 f w S' a p‖) :=
      meanMono58 hp (fun _ => loss58 (hc z) (hl z) _ _)
    _ = L * mean58 μ (fun p => ‖sgm58 f w S a p - sgm58 f w S' a p‖) := by
      unfold mean58
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    _ ≤ L * (2 * L / (n : ℝ) * ∑ t, a t) :=
      mul_le_mul_of_nonneg_left (meanPath58 hp hb hf hc hs hl hS w a ha) hL
    _ = _ := by ring


-- Boundedness is part of the meaning of a finite real upper bound on
-- a supremum. This avoids using a default value for an unbounded set.
def uniform58 (f : Z → E → ℝ) (w : E) (a : Fin T → ℝ)
    (μ : (Fin T → Fin n) → ℝ) (ε : ℝ) : Prop :=
  ∀ S S' : Fin n → Z, adjacent58 S S' →
    BddAbove (Set.range fun z => mean58 μ (diff58 f w a S S' z)) ∧
    (⨆ z, mean58 μ (diff58 f w a S S' z)) ≤ ε

noncomputable def epsilon58 (f : Z → E → ℝ) (w : E) (a : Fin T → ℝ)
    (μ : (Fin T → Fin n) → ℝ) : ℝ :=
  sInf {ε : ℝ | uniform58 f w a μ ε}

-- Theorem 3.8, convex SGM. Loss arguments are example first, parameter last.
-- [REPAIR] IMPLICIT_GUARD Take n > 0 for uniform sampling and 1/n, and a nonempty example space for samples and the supremum in the definition.
-- [REPAIR] IMPLICIT_GUARD Take β > 0 as required for 2/β, and require differentiability since the printed gradients must exist at every point.
-- [REPAIR] TYPO_FIX In the Lipschitz definition the point named u in the quantifier and x in the gradient are one and the same point.
-- [REPAIR] SAFE_GENERALIZATION Use a full real Hilbert parameter space, including the Euclidean case of the unprojected updates in this theorem.
-- [REPAIR] SAFE_GENERALIZATION Allow zero steps as in the update definition.
-- [REPAIR] SAFE_GENERALIZATION Allow any path law with uniform marginals, including uniform independent draws and cycling one uniform permutation.
-- [REPAIR] SAFE_GENERALIZATION Also retain the absolute-loss estimate proved in the paper, in addition to the signed supremum and infimum.
def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Z : Type) [Nonempty Z] (n T : ℕ) (f : Z → E → ℝ) (w : E) (β L : ℝ)
    (a : Fin T → ℝ) (μ : (Fin T → Fin n) → ℝ),
    0 < n → 0 < β → (∀ z, Differentiable ℝ (f z)) →
    (∀ z, supports58 (f z)) → (∀ z, smooth58 β (f z)) →
    (∀ z x, ‖gradient (f z) x‖ ≤ L) →
    (∀ t, 0 ≤ a t ∧ a t ≤ 2 / β) → sampling58 μ →
    let B := 2 * L ^ 2 / (n : ℝ) * ∑ t, a t
    (∀ S S' : Fin n → Z, adjacent58 S S' → ∀ z : Z,
      mean58 μ (fun p => |diff58 f w a S S' z p|) ≤ B) ∧
    uniform58 f w a μ B ∧ epsilon58 f w a μ ≤ B

theorem prove_claim_1 : claim_1 := by
  intro E inst ip comp Z nz n T f w β L a μ hn hb hf hc hs hl ha hp
  let B := 2 * L ^ 2 / (n : ℝ) * ∑ t, a t
  have hAbs (S S' : Fin n → Z) (h : adjacent58 S S') (z : Z) :
      mean58 μ (fun p => |diff58 f w a S S' z p|) ≤ B :=
    meanLoss58 hp hb hf hc hs hl h w a ha z
  have hBound : uniform58 f w a μ B := by
    intro S S' h
    have hSigned (z : Z) : mean58 μ (diff58 f w a S S' z) ≤ B :=
      (meanMono58 hp (fun p => le_abs_self (diff58 f w a S S' z p))).trans (hAbs S S' h z)
    exact ⟨⟨B, Set.forall_mem_range.mpr hSigned⟩, ciSup_le hSigned⟩
  refine ⟨hAbs, hBound, csInf_le ?_ hBound⟩
  refine ⟨0, ?_⟩
  intro ε hε
  obtain ⟨z⟩ := nz
  let S : Fin n → Z := fun _ => z
  have he := hε S S ⟨⟨0, hn⟩, fun _ _ => rfl⟩
  have h : mean58 μ (diff58 f w a S S z) ≤ ε := (le_ciSup he.1 z).trans he.2
  simpa [diff58, mean58] using h

end Audit.A10715
