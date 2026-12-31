import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11365

open Finset
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n m : ℕ}

noncomputable def svAvg (u : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, u i

noncomputable def svObj (F : Fin n → E → ℝ) (x : E) : ℝ :=
  svAvg (fun i => F i x)

noncomputable def svFull (G : Fin n → E → E) (x : E) : E :=
  (n : ℝ)⁻¹ • ∑ i, G i x

noncomputable def svV (G : Fin n → E → E) (z x : E) (i : Fin n) : E :=
  G i x - G i z + svFull G z

noncomputable def svNext (G : Fin n → E → E) (η : ℝ) (z x : E) (i : Fin n) : E :=
  x - η • svV G z x i

noncomputable def svCoeff (η β L b : ℝ) : ℝ :=
  b * (1 + η * β + 2 * η^2 * L^2) + η^2 * L^3

noncomputable def svGain (η β L b : ℝ) : ℝ :=
  η - b * η / β - η^2 * L - 2 * b * η^2

noncomputable def svMinimum (hm : 0 < m) (η β L : ℝ) (c : ℕ → ℝ) : ℝ :=
  (range m).inf' ⟨0, mem_range.mpr hm⟩ (fun t => svGain η β L (c (t + 1)))

-- For k further updates in this epoch, count the current iterate before each draw.
-- The continuation K is evaluated at the final iterate of the epoch.
noncomputable def svInner (G : Fin n → E → E) (η : ℝ) (z : E)
    (φ K : E → ℝ) : ℕ → E → ℝ
  | 0, x => K x
  | k + 1, x => φ x + svAvg (fun i => svInner G η z φ K k (svNext G η z x i))

-- The weights of Theorem 2 put mass one at m. Thus the new snapshot and
-- the new starting point both equal the argument passed to the continuation.
noncomputable def svEpochs (G : Fin n → E → E) (η : ℝ) (m : ℕ)
    (φ : E → ℝ) : ℕ → E → ℝ
  | 0, _ => 0
  | s + 1, z => svInner G η z φ (svEpochs G η m φ s) m z

-- T is a positive multiple of m. Uniform sampling of the T positions gives
-- each pre-update observation weight 1/T, including repeated values.
noncomputable def svOutput (G : Fin n → E → E) (η : ℝ) (m T : ℕ) (x₀ : E)
    (φ : E → ℝ) : ℝ :=
  svEpochs G η m φ (T / m) x₀ / (((T / m) * m : ℕ) : ℝ)

variable {F : Fin n → E → ℝ} {G : Fin n → E → E} {L η β : ℝ}

noncomputable def svPot (F : Fin n → E → ℝ) (b : ℝ) (z x : E) : ℝ :=
  svObj F x + b * ‖x - z‖^2

theorem svAvg_const (hn : 0 < n) (c : ℝ) : svAvg (fun _ : Fin n => c) = c := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [svAvg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]

theorem svAvg_add (f g : Fin n → ℝ) :
    svAvg (fun i => f i + g i) = svAvg f + svAvg g := by
  rw [svAvg, sum_add_distrib, mul_add]
  rfl

theorem svAvg_sub (f g : Fin n → ℝ) :
    svAvg (fun i => f i - g i) = svAvg f - svAvg g := by
  rw [svAvg, sum_sub_distrib, mul_sub]
  rfl

theorem svAvg_mul (a : ℝ) (f : Fin n → ℝ) :
    svAvg (fun i => a * f i) = a * svAvg f := by
  simp only [svAvg, ← Finset.mul_sum]
  ring

theorem svAvg_mono {f g : Fin n → ℝ} (h : ∀ i, f i ≤ g i) : svAvg f ≤ svAvg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

-- Theorem 2. In a finite-dimensional real inner product space the derivative
-- acting by inner product with G i x identifies the component gradient.
-- The component average svFull is the gradient of svObj, proved in svDerivative.
-- [REPAIR] n, m, T are positive for the finite mean, the nonempty epoch and the output distribution (T/m, min, 1/T).
-- [REPAIR] L is a Lipschitz constant, so L ≥ 0 by convention. This includes L = 0.
def claim_1 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (n m T : ℕ) (_ : 0 < n) (hm : 0 < m) (_ : 0 < T) (_ : m ∣ T)
    (F : Fin n → V → ℝ) (G : Fin n → V → V) (L η β : ℝ) (c : ℕ → ℝ) (x₀ xStar : V),
    (∀ i x, HasFDerivAt (F i) (innerSL ℝ (G i x)) x) →
    (∀ i x y, ‖G i x - G i y‖ ≤ L * ‖x - y‖) →
    0 ≤ L → 0 < η → 0 < β → c m = 0 →
    (∀ t < m, c t = svCoeff η β L (c (t + 1))) →
    (∀ t < m, 0 < svGain η β L (c (t + 1))) →
    (∀ x, svObj F xStar ≤ svObj F x) →
    svOutput G η m T x₀ (fun x => ‖svFull G x‖^2) ≤
      (svObj F x₀ - svObj F xStar) / ((T : ℝ) * svMinimum hm η β L c)

theorem svDerivative (hd : ∀ i x, HasFDerivAt (F i) (innerSL ℝ (G i x)) x) (x : E) :
    HasFDerivAt (svObj F) (innerSL ℝ (svFull G x)) x := by
  have he : svObj F = (n : ℝ)⁻¹ • ∑ i, F i := by
    funext z
    simp only [svObj, svAvg, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [he, svFull, map_smulₛₗ, map_sum]
  exact (HasFDerivAt.sum (u := univ) (A := F) (A' := fun i => innerSL ℝ (G i x))
    (fun i _ => hd i x)).const_smul (n : ℝ)⁻¹

theorem svFullLip (hn : 0 < n) (hl : ∀ i x y, ‖G i x - G i y‖ ≤ L * ‖x - y‖)
    (x y : E) : ‖svFull G x - svFull G y‖ ≤ L * ‖x - y‖ := by
  unfold svFull
  rw [← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ svAvg (fun i => ‖G i x - G i y‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ svAvg (fun _ : Fin n => L * ‖x - y‖) := svAvg_mono (fun i => hl i x y)
    _ = _ := svAvg_const hn _

theorem svDescent (hn : 0 < n)
    (hd : ∀ i x, HasFDerivAt (F i) (innerSL ℝ (G i x)) x)
    (hl : ∀ i x y, ‖G i x - G i y‖ ≤ L * ‖x - y‖) (x y : E) :
    svObj F y ≤ svObj F x + inner ℝ (svFull G x) (y - x) + L / 2 * ‖y - x‖^2 := by
  let d := y - x
  let a := inner ℝ (svFull G x) d
  let c := L / 2 * ‖d‖^2
  let p : ℝ → E := fun t => x + t • d
  let φ : ℝ → ℝ := fun t => svObj F (p t) - t * a - t^2 * c
  have hφ (t : ℝ) : HasDerivAt φ (inner ℝ (svFull G (p t)) d - a - 2 * t * c) t := by
    have hp : HasDerivAt p d t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
    have hf : HasDerivAt (fun u => svObj F (p u)) (inner ℝ (svFull G (p t)) d) t :=
      (svDerivative hd (p t)).comp_hasDerivAt t hp
    have hc : HasDerivAt (fun u : ℝ => u^2 * c) (2 * t * c) t := by
      simpa using (hasDerivAt_pow 2 t).mul_const c
    exact (hf.sub (hasDerivAt_mul_const a)).sub hc
  have hanti : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (hφ t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(hφ t).deriv, sub_nonpos]
    change inner ℝ (svFull G (p t)) d - inner ℝ (svFull G x) d ≤ _
    rw [← inner_sub_left]
    have hp : ‖p t - x‖ = t * ‖d‖ := by
      rw [show p t - x = t • d from add_sub_cancel_left x _, norm_smul,
        Real.norm_of_nonneg ht']
    calc
      _ ≤ ‖svFull G (p t) - svFull G x‖ * ‖d‖ := real_inner_le_norm _ _
      _ ≤ L * ‖p t - x‖ * ‖d‖ :=
        mul_le_mul_of_nonneg_right (svFullLip hn hl _ _) (norm_nonneg _)
      _ = 2 * t * c := by
        rw [hp]
        dsimp [c]
        ring
  have hend : φ 1 ≤ φ 0 := hanti Set.self_mem_Ici (Set.mem_Ici.mpr zero_le_one) zero_le_one
  have h1 : p 1 = y := by simp [p, d]
  have h0 : p 0 = x := by simp [p]
  simp [φ, h1, h0] at hend
  change svObj F y ≤ svObj F x + a + c
  rw [add_right_comm]
  exact hend

theorem svUnbiased (hn : 0 < n) (G : Fin n → E → E) (z x d : E) :
    svAvg (fun i => ⟪d, svV G z x i⟫_ℝ) = ⟪d, svFull G x⟫_ℝ := by
  have h (y : E) : svAvg (fun i => ⟪d, G i y⟫_ℝ) = ⟪d, svFull G y⟫_ℝ := by
    unfold svAvg svFull
    rw [real_inner_smul_right, inner_sum]
  simp only [svV, inner_add_right, inner_sub_right]
  rw [svAvg_add, svAvg_sub, svAvg_const hn, h, h, sub_add_cancel]

theorem svMoment (hn : 0 < n) (hl : ∀ i x y, ‖G i x - G i y‖ ≤ L * ‖x - y‖) (z x : E) :
    svAvg (fun i => ‖svV G z x i‖ ^ 2) ≤
      2 * ‖svFull G x‖ ^ 2 + 2 * L ^ 2 * ‖x - z‖ ^ 2 := by
  -- Expand the squared distance to the snapshot gradient before averaging.
  have hpoint (i : Fin n) : ‖svV G z x i‖ ^ 2 ≤
      L ^ 2 * ‖x - z‖ ^ 2 + 2 * ⟪svFull G z, svV G z x i⟫_ℝ - ‖svFull G z‖ ^ 2 := by
    have hd : svV G z x i - svFull G z = G i x - G i z := by
      rw [svV, add_sub_cancel_right]
    have hb := pow_le_pow_left₀ (norm_nonneg _) (hl i x z) 2
    rw [mul_pow, ← hd, norm_sub_sq_real, real_inner_comm] at hb
    linarith only [hb]
  calc
    _ ≤ svAvg (fun i => L ^ 2 * ‖x - z‖ ^ 2 +
          2 * ⟪svFull G z, svV G z x i⟫_ℝ - ‖svFull G z‖ ^ 2) := svAvg_mono hpoint
    _ = L ^ 2 * ‖x - z‖ ^ 2 + 2 * ⟪svFull G z, svFull G x⟫_ℝ - ‖svFull G z‖ ^ 2 := by
      rw [svAvg_sub, svAvg_add, svAvg_const hn, svAvg_const hn, svAvg_mul, svUnbiased hn]
    _ ≤ _ := by
      have hp := sq_nonneg ‖svFull G z - svFull G x‖
      rw [norm_sub_sq_real] at hp
      linarith only [hp, sq_nonneg ‖svFull G x‖, mul_nonneg (sq_nonneg L) (sq_nonneg ‖x - z‖)]

-- The estimate also applies at the last update, where b = c_m = 0.
theorem svStep (hn : 0 < n)
    (hd : ∀ i x, HasFDerivAt (F i) (innerSL ℝ (G i x)) x)
    (hl : ∀ i x y, ‖G i x - G i y‖ ≤ L * ‖x - y‖)
    (hL : 0 ≤ L) (hη : 0 < η) (hβ : 0 < β) {b : ℝ} (hb : 0 ≤ b) (z x : E) :
    svGain η β L b * ‖svFull G x‖^2 + svAvg (fun i => svPot F b z (svNext G η z x i)) ≤
      svPot F (svCoeff η β L b) z x := by
  -- Expand the displacement from the snapshot before averaging over the draw.
  have hpt (i : Fin n) :
      svPot F b z (svNext G η z x i) ≤
        svPot F b z x - η * ⟪svFull G x, svV G z x i⟫_ℝ -
          (2 * b * η) * ⟪x - z, svV G z x i⟫_ℝ +
          ((L / 2 + b) * η^2) * ‖svV G z x i‖^2 := by
    have hf := svDescent hn hd hl x (svNext G η z x i)
    have hmove : svNext G η z x i - x = -(η • svV G z x i) := sub_sub_cancel_left x _
    rw [hmove, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hη.le] at hf
    rw [svPot, svPot]
    refine (add_le_add hf (le_refl _)).trans_eq ?_
    rw [svNext, sub_right_comm x _ z, norm_sub_sq_real (x - z) (η • svV G z x i),
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le]
    ring
  have havg := svAvg_mono hpt
  rw [svAvg_add, svAvg_sub, svAvg_sub, svAvg_const hn, svAvg_mul η,
    svAvg_mul (2 * b * η), svAvg_mul ((L / 2 + b) * η^2),
    svUnbiased hn G z x (svFull G x), real_inner_self_eq_norm_sq,
    svUnbiased hn G z x (x - z)] at havg
  -- Young's inequality follows by completing the square with the full gradient.
  have hy : -(2 * ⟪x - z, svFull G x⟫_ℝ) - β * ‖x - z‖^2 ≤ ‖svFull G x‖^2 / β := by
    apply (le_div_iff₀ hβ).mpr
    have hs := sq_nonneg ‖β • (x - z) + svFull G x‖
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hβ.le, real_inner_smul_left] at hs
    linarith only [hs]
  have hcross := mul_le_mul_of_nonneg_left hy (mul_nonneg hb hη.le)
  rw [← mul_div_assoc, mul_div_right_comm] at hcross
  have hmom := mul_le_mul_of_nonneg_left (svMoment hn hl z x)
    (show 0 ≤ (L / 2 + b) * η^2 by positivity)
  unfold svPot at havg ⊢
  unfold svGain svCoeff
  linarith only [havg, hcross, hmom]

-- Keep a terminal cost K to account for every later epoch, conditional on
-- the iterate reached at the last draw of the present epoch.
theorem svInnerBound (hn : 0 < n) {c : ℕ → ℝ} {γ r : ℝ}
    (hs : ∀ t < m, ∀ z x : E,
      γ * ‖svFull G x‖^2 + svAvg (fun i => svPot F (c (t + 1)) z (svNext G η z x i)) ≤
        svPot F (c t) z x)
    (hzero : c m = 0) (K : E → ℝ) (hK : ∀ y, γ * K y + r ≤ svObj F y)
    (z : E) (k t : ℕ) (ht : t + k = m) (x : E) :
    γ * svInner G η z (fun y => ‖svFull G y‖^2) K k x + r ≤ svPot F (c t) z x := by
  induction k generalizing t x with
  | zero =>
    rw [Nat.add_zero] at ht
    simpa only [svInner, svPot, ht, hzero, zero_mul, add_zero] using hK x
  | succ k ih =>
    have ha := svAvg_mono (fun i => ih (t + 1) (by omega) (svNext G η z x i))
    rw [svAvg_add, svAvg_mul γ, svAvg_const hn] at ha
    rw [svInner, mul_add, add_assoc]
    exact (add_le_add le_rfl ha).trans (hs t (by omega) z x)

theorem svEpochsBound (hn : 0 < n) {c : ℕ → ℝ} {γ r : ℝ}
    (hs : ∀ t < m, ∀ z x : E,
      γ * ‖svFull G x‖^2 + svAvg (fun i => svPot F (c (t + 1)) z (svNext G η z x i)) ≤
        svPot F (c t) z x)
    (hzero : c m = 0) (hmin : ∀ x, r ≤ svObj F x) (s : ℕ) (z : E) :
    γ * svEpochs G η m (fun y => ‖svFull G y‖^2) s z + r ≤ svObj F z := by
  induction s generalizing z with
  | zero => simpa only [svEpochs, mul_zero, zero_add] using hmin z
  | succ s ih =>
    rw [svEpochs]
    have h := svInnerBound hn hs hzero _ ih z m 0 (Nat.zero_add m) z
    simpa [svPot] using h

theorem svCoeffNonneg {c : ℕ → ℝ} (hL : 0 ≤ L) (hη : 0 < η) (hβ : 0 < β)
    (hzero : c m = 0) (hc : ∀ t < m, c t = svCoeff η β L (c (t + 1)))
    (t : ℕ) (ht : t ≤ m) : 0 ≤ c t := by
  refine Nat.decreasingInduction (n := m) (motive := fun j _ => 0 ≤ c j) ?_ hzero.ge ht
  intro k hk ih
  rw [hc k hk, svCoeff]
  positivity

-- A check on the finite law. Counting all pre-update positions with value one
-- gives k plus any fixed number of positions in later epochs.
theorem svInnerCount (hn : 0 < n) (G : Fin n → E → E) (η : ℝ)
    (z : E) (K : E → ℝ) (a : ℝ) (hK : ∀ x, K x = a) (k : ℕ) (x : E) :
    svInner G η z (fun _ => 1) K k x = (k : ℝ) + a := by
  induction k generalizing x with
  | zero => simp [svInner, hK]
  | succ k ih =>
    simp only [svInner, ih, svAvg_const hn, Nat.cast_succ]
    ring

theorem svOutputOne (hn : 0 < n) (G : Fin n → E → E) (η : ℝ)
    (m T : ℕ) (hT : 0 < T) (hdiv : m ∣ T) (x₀ : E) :
    svOutput G η m T x₀ (fun _ => 1) = 1 := by
  have eh (s : ℕ) (z : E) : svEpochs G η m (fun _ => 1) s z = ((s * m : ℕ) : ℝ) := by
    induction s generalizing z with
    | zero => simp [svEpochs]
    | succ s ih =>
      rw [svEpochs, svInnerCount hn G η z _ _ ih, Nat.succ_mul, Nat.cast_add, add_comm]
  rw [svOutput, eh, Nat.div_mul_cancel hdiv, div_self (by positivity)]

theorem prove_claim_1 : claim_1 := by
  intro V _ _ _ n m T hn hm hT hdiv F G L η β c x₀ xStar hd hl hL hη hβ hzero hc hg hmin
  let γ := svMinimum hm η β L c
  have hγ : 0 < γ := by
    unfold γ svMinimum
    exact (Finset.lt_inf'_iff _).mpr (fun t ht => hg t (mem_range.mp ht))
  have hs (t : ℕ) (ht : t < m) (z x : V) :
      γ * ‖svFull G x‖^2 + svAvg (fun i => svPot F (c (t + 1)) z (svNext G η z x i)) ≤
        svPot F (c t) z x := by
    have hle : γ ≤ svGain η β L (c (t + 1)) :=
      Finset.inf'_le (fun j => svGain η β L (c (j + 1))) (mem_range.mpr ht)
    have hb := svCoeffNonneg hL hη hβ hzero hc (t + 1) ht
    rw [hc t ht]
    exact (add_le_add (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) le_rfl).trans
      (svStep hn hd hl hL hη hβ hb z x)
  have h := svEpochsBound hn hs hzero hmin (T / m) x₀
  rw [svOutput, Nat.div_mul_cancel hdiv, div_mul_eq_div_div_swap,
    div_le_div_iff_of_pos_right (show 0 < (T : ℝ) by positivity), le_div_iff₀ hγ, mul_comm]
  exact le_sub_iff_add_le.mpr h

end Audit.A11365
