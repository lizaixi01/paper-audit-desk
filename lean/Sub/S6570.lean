import Audit.A4301

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6570

open Audit.A4301

abbrev MPFun := ℝ → ℝ → ℝ

noncomputable def mpW {α : Type} (S : Finset α) (i j : α → ℕ) (c : α → ℝ) : MPFun :=
  fun x y => ∑ e ∈ S, c e * x ^ i e * y ^ j e

theorem mpDX_W {α : Type} (S : Finset α) (i j : α → ℕ) (c : α → ℝ) :
    mPolyDx (mpW S i j c) = mpW S i j (fun e => c e * (i e : ℝ)) := by
  funext x y
  have h := HasDerivAt.fun_sum (u := S)
    (fun e _ => ((hasDerivAt_pow (i e) x).const_mul (c e)).mul_const (y ^ j e))
  dsimp only [mPolyDx, mpW]
  rw [h.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  cases i e with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ x n]; ring

theorem mpDY_W {α : Type} (S : Finset α) (i j : α → ℕ) (c : α → ℝ) :
    mPolyDy (mpW S i j c) = mpW S i j (fun e => c e * (j e : ℝ)) := by
  funext x y
  have h := HasDerivAt.fun_sum (u := S)
    (fun e _ => (hasDerivAt_pow (j e) y).const_mul (c e * x ^ i e))
  dsimp only [mPolyDy, mpW]
  rw [h.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  cases j e with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ y n]; ring

open MeasureTheory in
theorem mpS_monomial (x a : ℝ) (n : ℕ) (hn : 0 < n) :
    IntervalIntegrable (fun t => a * t ^ n / t) volume 0 x ∧
    (∫ t in (0:ℝ)..x, a * t ^ n / t) = a / (n : ℝ) * x ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  -- When x is negative the interval includes zero, so cancel only almost everywhere.
  have he : (fun t : ℝ => a * t ^ (m + 1) / t)
      =ᵐ[volume.restrict (Set.uIoc 0 x)] (fun t => a * t ^ m) := by
    apply ae_restrict_of_ae
    filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ ht]
  constructor
  · exact (intervalIntegrable_congr_ae he).mpr
      ((continuous_const.mul (continuous_id.pow m)).intervalIntegrable 0 x)
  · rw [intervalIntegral.integral_congr_ae_restrict he, intervalIntegral.integral_const_mul,
      integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.cast_succ]
    rw [Nat.succ_eq_add_one]
    ring

theorem mpS_sum_pow {α : Type} (S : Finset α) (i : α → ℕ) (a : α → ℝ)
    (hi : ∀ e ∈ S, 0 < i e) (x : ℝ) :
    (∫ t in (0:ℝ)..x, (∑ e ∈ S, a e * t ^ i e) / t) =
      ∑ e ∈ S, a e / (i e : ℝ) * x ^ i e := by
  simp only [Finset.sum_div]
  rw [intervalIntegral.integral_finsetSum (f := fun e t => a e * t ^ i e / t)
    (fun e he => (mpS_monomial x (a e) (i e) (hi e he)).1)]
  exact Finset.sum_congr rfl fun e he => (mpS_monomial x (a e) (i e) (hi e he)).2

theorem mpSX_W {α : Type} (S : Finset α) (i j : α → ℕ) (c : α → ℝ)
    (hi : ∀ e ∈ S, 0 < i e) :
    mPolySx (mpW S i j c) = mpW S i j (fun e => c e / (i e : ℝ)) := by
  funext x y
  simpa only [mPolySx, mpW, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    mpS_sum_pow S i (fun e => c e * y ^ j e) hi x

theorem mpSY_W {α : Type} (S : Finset α) (i j : α → ℕ) (c : α → ℝ)
    (hj : ∀ e ∈ S, 0 < j e) :
    mPolySy (mpW S i j c) = mpW S i j (fun e => c e / (j e : ℝ)) := by
  funext x y
  simpa only [mPolySy, mpW, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    mpS_sum_pow S j (fun e => c e * x ^ i e) hj y

theorem mpIter {α : Type} (S : Finset α) (i j : α → ℕ)
    (D : MPFun → MPFun) (b : α → ℝ)
    (h : ∀ c, D (mpW S i j c) = mpW S i j (fun e => c e * b e))
    (c : α → ℝ) (r : ℕ) :
    D^[r] (mpW S i j c) = mpW S i j (fun e => c e * b e ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, h]
    simp only [pow_succ, mul_assoc]

theorem mpSigned {α : Type} (S : Finset α) (i j : α → ℕ)
    (D T : MPFun → MPFun) (b : α → ℝ)
    (hd : ∀ c, D (mpW S i j c) = mpW S i j (fun e => c e * b e))
    (ht : ∀ c, T (mpW S i j c) = mpW S i j (fun e => c e / b e))
    (c : α → ℝ) (r : ℤ) :
    (if 0 ≤ r then D^[r.toNat] (mpW S i j c) else T^[(-r).toNat] (mpW S i j c)) =
      mpW S i j (fun e => c e * b e ^ r) := by
  by_cases hr : 0 ≤ r
  · rw [ite_eq_left hr, mpIter S i j D b hd]
    simp only [← zpow_natCast, Int.toNat_of_nonneg hr]
  · have hn : 0 ≤ -r := neg_nonneg.mpr (le_of_lt (lt_of_not_ge hr))
    have ht' : ∀ c, T (mpW S i j c) = mpW S i j (fun e => c e * (b e)⁻¹) :=
      fun c => by simpa only [div_eq_mul_inv] using ht c
    rw [ite_eq_right hr, mpIter S i j T (fun e => (b e)⁻¹) ht']
    simp only [inv_pow]
    simp only [← zpow_natCast, Int.toNat_of_nonneg hn, zpow_neg, inv_inv]

theorem mpEval {α : Type} (S : Finset α) (i j : α → ℕ)
    (hi : ∀ e ∈ S, 0 < i e) (hj : ∀ e ∈ S, 0 < j e) (r s : ℤ) :
    mPolyDxInt r (mPolyDyInt s (mpW S i j (fun _ => 1))) 1 1 =
      ∑ e ∈ S, (i e : ℝ) ^ r * (j e : ℝ) ^ s := by
  unfold mPolyDxInt mPolyDyInt
  rw [mpSigned S i j mPolyDy mPolySy (fun e => (j e : ℝ)) (mpDY_W S i j)
    (fun c => mpSY_W S i j c hj)]
  rw [mpSigned S i j mPolyDx mPolySx (fun e => (i e : ℝ)) (mpDX_W S i j)
    (fun c => mpSX_W S i j c hi)]
  simp [mpW, mul_comm]

theorem solution : Audit.A4301.claim_2 := by
  classical
  intro V instV instEq G a
  let i := fun e : Sym2 V => (mPolyEdgeDegrees G e).1
  let j := fun e : Sym2 V => (mPolyEdgeDegrees G e).2
  have hpos : ∀ e ∈ G.edgeFinset, 0 < i e ∧ 0 < j e := by
    intro e he
    have ha : G.Adj (Quot.out e).1 (Quot.out e).2 := by
      apply G.mem_edgeSet.mp
      rw [Sym2.mk_fst_out_snd_out]
      exact SimpleGraph.mem_edgeFinset.mp he
    exact ⟨lt_min ha.degree_pos_left ha.degree_pos_right, lt_max_of_lt_left ha.degree_pos_left⟩
  have hw : mPolyFun G = mpW G.edgeFinset i j (fun _ => 1) := by
    funext x y
    simp only [mPolyFun, mpW, i, j, one_mul]
  unfold degreeIndexFun evalIntFinsupp applyIntOps
  rw [Finset.sum_comm, hw]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [mpEval G.edgeFinset i j (fun e he => (hpos e he).1)
    (fun e he => (hpos e he).2) p.1 p.2, Finset.mul_sum]
  simp only [i, j, mul_assoc]

end Sub.S6570
