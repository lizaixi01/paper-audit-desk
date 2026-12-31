import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11388

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- [REPAIR] Use the positive square root for b to preserve Algorithm 1's positive stepsize.
noncomputable def adaRun (G : E → E) (x₀ : E) (b₀ η : ℝ) : ℕ → E × ℝ
  | 0 => (x₀, b₀)
  | j + 1 =>
    let z := adaRun G x₀ b₀ η j
    let b := Real.sqrt (z.2^2 + ‖G z.1‖^2)
    (z.1 - (η / b) • G z.1, b)

noncomputable def adaBudget (D b₀ η L : ℝ) : ℝ :=
  if η * L ≤ b₀ then
    4 * D^2 / η^2 + 2 * b₀ * D / η
  else
    let C := 1 + 2 * Real.log (η * L / b₀)
    2 * L * D + (2 * D / η + η * L * C)^2 + (η * L)^2 * (1 + C) - b₀^2

noncomputable def adaSteps (B ε : ℝ) : ℕ := 1 + ⌈1 / ε * B⌉₊

-- Theorem 2.2. G represents the derivative by the Euclidean inner product.
-- The index set [N] is {0,...,N} as defined in the paper.
-- [REPAIR] Use the arbitrary x₀ and positive b₀, η of Algorithm 1.
-- [REPAIR] Any positive Lipschitz bound suffices, including the least one defining C¹_L.
-- [REPAIR] The proof covers every ε > 0, extending the range (0,1] used in Lemma 4.1.
def claim_1 : Prop :=
  ∀ (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (b₀ η L ε : ℝ),
    (∀ x, HasFDerivAt F (innerSL ℝ (G x)) x) →
    (∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) →
    BddBelow (Set.range F) → 0 < b₀ → 0 < η → 0 < L → 0 < ε →
    let D := F x₀ - sInf (Set.range F)
    let N := adaSteps (adaBudget D b₀ η L) ε
    ∃ j ≤ N, ‖G (adaRun G x₀ b₀ η j).1‖^2 ≤ ε

variable {F : E → ℝ} {G : E → E} {L η : ℝ}

-- Integrate the smoothness bound along the segment via a monotone remainder.
theorem adaDescent (hd : ∀ x, HasFDerivAt F (innerSL ℝ (G x)) x)
    (hl : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) (x y : E) :
    F y ≤ F x + inner ℝ (G x) (y - x) + L / 2 * ‖y - x‖^2 := by
  let d := y - x
  let a := inner ℝ (G x) d
  let c := L / 2 * ‖d‖^2
  let p : ℝ → E := fun t => x + t • d
  let φ : ℝ → ℝ := fun t => F (p t) - t * a - t^2 * c
  have hφ (t : ℝ) : HasDerivAt φ (inner ℝ (G (p t)) d - a - 2 * t * c) t := by
    have hp : HasDerivAt p d t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
    have hf : HasDerivAt (fun u => F (p u)) (inner ℝ (G (p t)) d) t :=
      (hd (p t)).comp_hasDerivAt t hp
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
    change inner ℝ (G (p t)) d - inner ℝ (G x) d ≤ _
    rw [← inner_sub_left]
    have hp : ‖p t - x‖ = t * ‖d‖ := by
      rw [show p t - x = t • d from add_sub_cancel_left x _, norm_smul,
        Real.norm_of_nonneg ht']
    calc
      _ ≤ ‖G (p t) - G x‖ * ‖d‖ := real_inner_le_norm _ _
      _ ≤ L * ‖p t - x‖ * ‖d‖ :=
        mul_le_mul_of_nonneg_right (hl _ _) (norm_nonneg _)
      _ = 2 * t * c := by
        rw [hp]
        dsimp [c]
        ring
  have hend : φ 1 ≤ φ 0 := hanti Set.self_mem_Ici (Set.mem_Ici.mpr zero_le_one) zero_le_one
  have h1 : p 1 = y := by simp [p, d]
  have h0 : p 0 = x := by simp [p]
  simp [φ, h1, h0] at hend
  change F y ≤ F x + a + c
  rw [add_right_comm]
  exact hend

theorem adaOneStep (hd : ∀ x, HasFDerivAt F (innerSL ℝ (G x)) x)
    (hl : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    F (x - t • G x) ≤ F x - t * ‖G x‖^2 + L / 2 * t^2 * ‖G x‖^2 := by
  have h := adaDescent hd hl x (x - t • G x)
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg ht,
    mul_pow] at h
  exact h.trans_eq (by ring)

-- b records the scale, g the squared gradient norm and f the objective gap.
variable {b g f : ℕ → ℝ}

theorem adaLogIncrement {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v^2 - u^2) / v^2 ≤ 2 * (Real.log v - Real.log u) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < u^2 / v^2 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_ofNat] at h
  rw [sub_div, div_self (by positivity)]
  linarith only [h]

theorem adaPrefix (hη : 0 < η) (hL : 0 < L)
    (hb : ∀ j, 0 < b j) (hg : ∀ j, 0 ≤ g j)
    (hs : ∀ j, b (j+1)^2 = b j^2 + g j)
    (hf : ∀ j, f (j+1) ≤ f j - η / b (j+1) * g j + L / 2 * (η / b (j+1))^2 * g j)
    (p : ℕ) :
    f p ≤ f 0 + η^2 * L / 2 * (2 * (Real.log (b p) - Real.log (b 0))) := by
  induction p with
  | zero => simp
  | succ j ih =>
    have hlog := adaLogIncrement (hb j) (hb (j+1))
    rw [show b (j+1)^2 - b j^2 = g j by rw [hs j, add_sub_cancel_left]] at hlog
    have hc : L / 2 * (η / b (j+1))^2 * g j ≤
        η^2 * L / 2 * (2 * (Real.log (b (j+1)) - Real.log (b j))) := by
      calc
        _ = η^2 * L / 2 * (g j / b (j+1)^2) := by rw [div_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
    have hdec := mul_nonneg (div_nonneg hη.le (hb (j+1)).le) (hg j)
    linarith only [ih, hf j, hc, hdec]

-- Once b reaches ηL all remaining one-step decreases can be charged
-- using the common terminal denominator z, even on the crossing step.
theorem adaStableStep {u v a z q : ℝ} (hη : 0 < η) (ha : 0 < a)
    (hq : 0 ≤ q) (hs : η * L ≤ a) (hz : a ≤ z)
    (hd : v ≤ u - η / a * q + L / 2 * (η / a)^2 * q) :
    v + η / z * q / 2 ≤ u := by
  have hsm : L * (η / a) ≤ 1 := by
    rw [← mul_div_assoc, mul_comm L, div_le_iff₀ ha, one_mul]
    exact hs
  have h1 := mul_le_mul_of_nonneg_right hsm (mul_nonneg (div_nonneg hη.le ha.le) hq)
  have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hη.le ha hz) hq
  linarith only [hd, h1, h2]

theorem adaTail (hη : 0 < η)
    (hb : ∀ j, 0 < b j) (hg : ∀ j, 0 ≤ g j)
    (hs : ∀ j, b (j+1)^2 = b j^2 + g j)
    (hf : ∀ j, f (j+1) ≤ f j - η / b (j+1) * g j + L / 2 * (η / b (j+1))^2 * g j)
    (hmin : ∀ j, 0 ≤ f j) (hm : Monotone b) {p n : ℕ} (hpn : p ≤ n)
    (hc : ∀ j, p < j → j ≤ n → η * L ≤ b j) {A : ℝ} (hA : 2 * f p / η ≤ A) :
    b n^2 - b p^2 ≤ A^2 + A * b p := by
  have hsum (k : ℕ) (hpk : p ≤ k) (hkn : k ≤ n) :
      f k + η / b n * (b k^2 - b p^2) / 2 ≤ f p := by
    induction k, hpk using Nat.le_induction with
    | base => simp
    | succ k hpk ih =>
      have hstep := adaStableStep hη (hb (k+1)) (hg k) (hc (k+1) (by omega) hkn)
        (hm hkn) (hf k)
      rw [hs k]
      linarith only [ih (by omega), hstep]
  have hn := hb n
  have hAp : 0 ≤ A := (div_nonneg (mul_nonneg (by norm_num) (hmin p)) hη.le).trans hA
  have hd : η / b n * (b n^2 - b p^2) / 2 ≤ f p := by
    linarith only [hsum n hpn le_rfl, hmin n]
  have hquad : b n^2 - b p^2 ≤ A * b n := by
    calc
      _ = η / b n * (b n^2 - b p^2) / 2 * (2 * b n / η) := by field_simp
      _ ≤ f p * (2 * b n / η) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = 2 * f p / η * b n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA hn.le
  have hlin : b n ≤ b p + A := by
    apply (mul_le_mul_iff_left₀ hn).mp
    linarith only [hquad, mul_le_mul_of_nonneg_left (hm hpn) (hb p).le]
  calc
    _ ≤ A * b n := hquad
    _ ≤ A * (b p + A) := mul_le_mul_of_nonneg_left hlin hAp
    _ = _ := by ring

-- A uniform bound on the full squared-gradient sum up to any finite time n.
theorem adaEnergy (hη : 0 < η) (hL : 0 < L)
    (hb : ∀ j, 0 < b j) (hg : ∀ j, 0 ≤ g j)
    (hs : ∀ j, b (j+1)^2 = b j^2 + g j)
    (hf : ∀ j, f (j+1) ≤ f j - η / b (j+1) * g j + L / 2 * (η / b (j+1))^2 * g j)
    (hmin : ∀ j, 0 ≤ f j) (n : ℕ) :
    b n^2 - b 0^2 ≤ adaBudget (f 0) (b 0) η L := by
  have hm : Monotone b := by
    apply monotone_nat_of_le_succ
    intro j
    exact le_of_sq_le_sq (by rw [hs j]; exact le_add_of_nonneg_right (hg j)) (hb (j+1)).le
  rw [adaBudget]
  split_ifs with h
  · have hc (j : ℕ) (_ : 0 < j) (_ : j ≤ n) : η * L ≤ b j :=
      h.trans (hm (Nat.zero_le j))
    have ht := adaTail hη hb hg hs hf hmin hm (Nat.zero_le n) hc le_rfl
    exact ht.trans_eq (by rw [div_pow]; ring)
  · -- Last index at or below the threshold. This includes p = n.
    have hsmall : b 0 < η * L := lt_of_not_ge h
    let P := fun j => b j ≤ η * L
    let p := Nat.findGreatest P n
    have hpn : p ≤ n := Nat.findGreatest_le n
    have hp : b p ≤ η * L :=
      Nat.findGreatest_spec (P := P) (Nat.zero_le n) hsmall.le
    have hc (j : ℕ) (hj : p < j) (hn : j ≤ n) : η * L ≤ b j :=
      le_of_not_ge (Nat.findGreatest_is_greatest (P := P) hj hn)
    let C := 1 + 2 * Real.log (η * L / b 0)
    let A := 2 * f 0 / η + η * L * C
    have hlog : 2 * (Real.log (b p) - Real.log (b 0)) ≤ C := by
      dsimp [C]
      rw [Real.log_div (by positivity) (hb 0).ne']
      linarith only [Real.log_le_log (hb p) hp]
    have hA : 2 * f p / η ≤ A := by
      have h1 := adaPrefix hη hL hb hg hs hf p
      have h2 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ η^2 * L / 2 by positivity)
      apply (div_le_iff₀ hη).mpr
      calc
        _ ≤ 2 * (f 0 + η^2 * L / 2 * C) := by linarith only [h1, h2]
        _ = A * η := by dsimp [A]; field_simp
    have hAp : 0 ≤ A := (div_nonneg (mul_nonneg (by norm_num) (hmin p)) hη.le).trans hA
    have ht := adaTail hη hb hg hs hf hmin hm hpn hc hA
    have hp2 := pow_le_pow_left₀ (hb p).le hp 2
    have hprod : A * (η * L) = 2 * L * f 0 + (η * L)^2 * C := by
      dsimp [A]
      field_simp
    change _ ≤ 2 * L * f 0 + A^2 + (η * L)^2 * (1 + C) - b 0^2
    linarith only [ht, hp2, mul_le_mul_of_nonneg_left hp hAp, hprod]

-- The extra 1 in N also handles a zero initial gap.
theorem adaAccuracy {B ε : ℝ} (hε : 0 < ε)
    (hs : ∀ j, b (j+1)^2 = b j^2 + g j)
    (he : ∀ n, b n^2 - b 0^2 ≤ B) :
    ∃ j ≤ adaSteps B ε, g j ≤ ε := by
  let N := adaSteps B ε
  have hN : B < (N : ℝ) * ε := by
    apply (div_lt_iff₀ hε).mp
    rw [show B / ε = 1 / ε * B by ring]
    dsimp [N, adaSteps]
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans_lt (lt_one_add _)
  by_contra h
  have hbig (j : ℕ) (hj : j ≤ N) : ε ≤ g j :=
    le_of_not_ge fun hj' => h ⟨j, hj, hj'⟩
  have hsum (k : ℕ) (hk : k ≤ N) : (k : ℝ) * ε ≤ b k^2 - b 0^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, hs k]
      linarith only [ih (by omega), hbig k (by omega)]
  exact (not_le_of_gt hN) ((hsum N le_rfl).trans (he N))

-- For the stated accuracy range this gives an explicit O(1/ε) constant.
theorem adaRate {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (h1 : ε ≤ 1) :
    (adaSteps B ε : ℝ) ≤ (B + 2) / ε := by
  rw [adaSteps, Nat.cast_add, Nat.cast_one]
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 1 / ε * B by positivity)
  calc
    _ ≤ 1 / ε * B + 2 := by linarith only [hc]
    _ = (B + 2 * ε) / ε := by field_simp
    _ ≤ _ := (div_le_div_iff_of_pos_right hε).mpr (by linarith only [h1])

theorem adaConvergence (x₀ : E) {b₀ ε : ℝ}
    (hd : ∀ x, HasFDerivAt F (innerSL ℝ (G x)) x)
    (hl : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hlow : BddBelow (Set.range F)) (hb₀ : 0 < b₀)
    (hη : 0 < η) (hL : 0 < L) (hε : 0 < ε) :
    ∃ j ≤ adaSteps (adaBudget (F x₀ - sInf (Set.range F)) b₀ η L) ε,
      ‖G (adaRun G x₀ b₀ η j).1‖^2 ≤ ε := by
  let x := fun j => (adaRun G x₀ b₀ η j).1
  let b := fun j => (adaRun G x₀ b₀ η j).2
  let g := fun j => ‖G (x j)‖^2
  let f := fun j => F (x j) - sInf (Set.range F)
  have hg (j : ℕ) : 0 ≤ g j := sq_nonneg _
  have hs (j : ℕ) : b (j+1)^2 = b j^2 + g j := by
    change (Real.sqrt (b j^2 + g j))^2 = _
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (hg j))
  have hb (j : ℕ) : 0 < b j := by
    induction j with
    | zero => exact hb₀
    | succ j ih =>
      change 0 < Real.sqrt (b j^2 + g j)
      exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos ih) (hg j))
  have hmin (j : ℕ) : 0 ≤ f j :=
    sub_nonneg.mpr (csInf_le hlow (Set.mem_range_self (x j)))
  have hf (j : ℕ) :
      f (j+1) ≤ f j - η / b (j+1) * g j + L / 2 * (η / b (j+1))^2 * g j := by
    have hx : x (j+1) = x j - (η / b (j+1)) • G (x j) := rfl
    have hstep := adaOneStep hd hl (x j) (div_nonneg hη.le (hb (j+1)).le)
    dsimp only [f, g]
    rw [hx]
    linarith only [hstep]
  have he := adaEnergy hη hL hb hg hs hf hmin
  have hinit : f 0 = F x₀ - sInf (Set.range F) := rfl
  have hscale : b 0 = b₀ := rfl
  have h := adaAccuracy hε hs he
  rw [hinit, hscale] at h
  exact h

theorem prove_claim_1 : claim_1 := by
  intro d F G x₀ b₀ η L ε hd hl hlow hb₀ hη hL hε
  exact adaConvergence x₀ hd hl hlow hb₀ hη hL hε

end Audit.A11388
