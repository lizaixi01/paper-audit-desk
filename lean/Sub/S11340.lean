import Mathlib
import Audit.A2580

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11340

open Audit.A2580

/- Pascal's rule in the complex coefficient ring avoids a truncated
   subtraction even when the degree is larger than the parameter. -/
lemma lagOChoose (m j : ℕ) :
    ((m : ℂ) - j) * (m.choose j : ℂ) =
      ((j : ℂ)+1) * (m.choose (j+1) : ℂ) := by
  have h := Nat.add_one_mul_choose_eq m j
  rw [Nat.choose_succ_succ] at h
  have e := congrArg (fun a : ℕ => (a : ℂ)) h
  push_cast at e
  linear_combination e

noncomputable def lagOC (d m k : ℕ) : ℂ :=
  (m.choose (d-k) : ℂ) * (-(m : ℂ))^k / (k.factorial : ℂ)

lemma lagOCoef {d m k : ℕ} (hk : k < d) :
    ((m:ℂ) - d + (k+1)) * (lagOC d m (k+1) * (k+1)) +
      (m:ℂ) * (d-k) * lagOC d m k = 0 := by
  let j := d - (k+1)
  have eq : d - k = j + 1 := by unfold j; omega
  have ec : (d:ℂ) - k = j + 1 := by
    rw [← Nat.cast_sub hk.le, eq, Nat.cast_add, Nat.cast_one]
  have step : ((m:ℂ) - d + (k+1)) * (m.choose j : ℂ) =
      ((d:ℂ)-k) * (m.choose (j+1) : ℂ) := by
    rw [show (m:ℂ) - d + (k+1) = m - j by linear_combination -ec, ec, lagOChoose]
  have hn : ((k:ℂ)+1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  unfold lagOC
  rw [eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  change ((m:ℂ) - d + (k+1)) * ((m.choose j : ℂ) * _ / _ * _) + _ = _
  field_simp
  linear_combination -((-(m:ℂ))^k * m) * step

noncomputable def lagOT (d m k : ℕ) (x : ℂ) := lagOC d m k * x^k

noncomputable def lagOD (d m k : ℕ) (x : ℂ) :=
  lagOC d m k * (k:ℂ) * x^(k-1)

noncomputable def lagOE (d m k : ℕ) (x : ℂ) :=
  lagOC d m k * (k:ℂ) * ((k-1:ℕ):ℂ) * x^(k-1-1)

lemma lagOExpand (d m : ℕ) (x : ℂ) :
    lag (d := d) m x = ∑ k ∈ Finset.range (d+1), lagOT d m k x := by
  unfold lag
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lagOT, lagOC, mul_pow]
  ring

lemma lagOFirst (d m : ℕ) (x : ℂ) :
    HasDerivAt (lag (d := d) m)
      (∑ k ∈ Finset.range (d+1), lagOD d m k x) x := by
  rw [show lag (d := d) m = (fun y => ∑ k ∈ Finset.range (d+1), lagOT d m k y)
        from funext (lagOExpand d m)]
  apply HasDerivAt.fun_sum
  intro k _
  unfold lagOT lagOD
  simpa only [mul_assoc] using!
    (hasDerivAt_pow k x).const_mul (lagOC d m k)

lemma lagOSecond (d m : ℕ) (x : ℂ) :
    HasDerivAt (deriv (lag (d := d) m))
      (∑ k ∈ Finset.range (d+1), lagOE d m k x) x := by
  have e : deriv (lag (d := d) m) =
      (fun y => ∑ k ∈ Finset.range (d+1), lagOD d m k y) :=
    funext (fun y => (lagOFirst d m y).deriv)
  rw [e]
  apply HasDerivAt.fun_sum
  intro k _
  unfold lagOD lagOE
  simpa only [mul_assoc] using!
    (hasDerivAt_pow (k-1) x).const_mul (lagOC d m k * (k:ℂ))

lemma lagOMonomial (d m k : ℕ) (x : ℂ) :
    x * lagOE d m k x + ((m : ℂ) - d + 1 - m * x) * lagOD d m k x +
      (d : ℂ) * m * lagOT d m k x =
    ((m : ℂ) - d + k) * lagOD d m k x + (m:ℂ)*(d-k) * lagOT d m k x := by
  have first : x * lagOD d m k x = k * lagOT d m k x := by
    cases k with
    | zero => simp [lagOD]
    | succ k =>
      rw [lagOD, lagOT, Nat.succ_sub_one, pow_succ]
      ring
  have second : x * lagOE d m k x = ((k:ℂ)-1) * lagOD d m k x := by
    cases k with
    | zero => simp [lagOE, lagOD]
    | succ k =>
      cases k with
      | zero => simp [lagOE, lagOD]
      | succ k =>
        simp only [lagOE,lagOD,Nat.succ_sub_one,Nat.cast_succ]
        rw [pow_succ x k]
        ring
  linear_combination second - (m:ℂ) * first

/- Shift the derivative sum by one. The derivative of the original constant
   term vanishes, as does the degree-d term of the other sum. -/
lemma lagODE (d m : ℕ) (x : ℂ) :
    x * deriv (deriv (lag (d := d) m)) x +
      ((m : ℂ) - d + 1 - m * x) * deriv (lag (d := d) m) x +
      (d : ℂ) * m * lag (d := d) m x = 0 := by
  rw [(lagOSecond d m x).deriv, (lagOFirst d m x).deriv, lagOExpand]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, lagOMonomial]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ',
    Finset.sum_range_succ (f := fun k => (m:ℂ)*(d-k) * lagOT d m k x)]
  rw [show lagOD d m 0 x = 0 by simp [lagOD], mul_zero, add_zero,
    sub_self, mul_zero, zero_mul, add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k hk
  rw [lagOD, lagOT, Nat.succ_sub_one, Nat.cast_succ]
  linear_combination x^k * lagOCoef (m := m) (Finset.mem_range.mp hk)

open Audit.A2580

/- The two derivatives exist everywhere, including at multiple roots.
   The quotient formula is used only away from the factors' zeros. -/
lemma lagTProduct {d : ℕ} (s : Finset (Fin d)) (a : Fin d → ℝ) (c z : ℂ) :
    let F := fun u : ℂ => c * ∏ i ∈ s, (u - a i)
    Differentiable ℂ F ∧ Differentiable ℂ (deriv F) ∧
      ((∀ i ∈ s, z - (a i : ℂ) ≠ 0) →
        deriv F z = F z * (∑ i ∈ s, 1 / (z - a i)) ∧
        deriv (deriv F) z = F z *
          ((∑ i ∈ s, 1 / (z - a i))^2 - ∑ i ∈ s, (1 / (z - a i))^2)) := by
  induction s using Finset.induction_on with
  | empty => simp [deriv_const']
  | @insert i s hi ih =>
    let F := fun u : ℂ => c * ∏ k ∈ s, (u - a k)
    let H := fun u : ℂ => c * ∏ k ∈ insert i s, (u - a k)
    obtain ⟨hF,hD,hq⟩ := ih
    have hp (u : ℂ) : H u = (u - a i) * F u := by
      unfold H F
      rw [Finset.prod_insert hi]
      ring
    have hd (u : ℂ) : HasDerivAt H (F u + (u-a i)*deriv F u) u := by
      rw [show H = (fun v : ℂ => (v-a i) * F v) from funext hp]
      simpa only [one_mul] using
        ((hasDerivAt_id' u).sub_const (a i:ℂ)).fun_mul (hF u).hasDerivAt
    have hder : deriv H = fun u : ℂ => F u + (u-a i)*deriv F u :=
      funext fun u => (hd u).deriv
    have hdd (u : ℂ) : HasDerivAt (deriv H)
        (deriv F u + (deriv F u + (u-a i)*deriv (deriv F) u)) u := by
      rw [hder]
      simpa only [one_mul] using
        (hF u).hasDerivAt.fun_add
          (((hasDerivAt_id' u).sub_const (a i:ℂ)).fun_mul (hD u).hasDerivAt)
    refine ⟨fun u => (hd u).differentiableAt, fun u => (hdd u).differentiableAt, ?_⟩
    intro hn
    have h0 : z - (a i : ℂ) ≠ 0 := hn i (Finset.mem_insert_self _ _)
    obtain ⟨h1,h2⟩ := hq (fun j hj => hn j (Finset.mem_insert_of_mem hj))
    change deriv F z = F z * _ at h1
    change deriv (deriv F) z = F z * _ at h2
    change deriv H z = H z * _ ∧ deriv (deriv H) z = H z * _
    rw [(hd z).deriv,(hdd z).deriv,h1,h2,hp,Finset.sum_insert hi,Finset.sum_insert hi]
    constructor <;> field_simp
    ring

lemma lagTransfer {d m : ℕ} {f : ℂ → ℂ} {a : Fin d → ℝ} {c : ℂ}
    (hc : c ≠ 0) (hf : ∀ z : ℂ, f z = c * ∏ i, (z - a i))
    (ode : ∀ x : ℂ, x * deriv (deriv f) x +
      ((m : ℂ) - d + 1 - m * x) * deriv f x + (d : ℂ) * m * f x = 0)
    (x : ℝ) (hx : ∀ i, a i < x) :
    x * ((∑ i, 1 / (x - a i))^2 - ∑ i, (1 / (x - a i))^2) +
      ((m : ℝ) - d + 1 - m * x) * (∑ i, 1 / (x - a i)) + (d : ℝ) * m = 0 := by
  have hn (i : Fin d) (_ : i ∈ (Finset.univ : Finset (Fin d))) : (x:ℂ) - a i ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (hx i).ne')
  have nz : f x ≠ 0 := by rw [hf]; exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr hn)
  obtain ⟨h1,h2⟩ := (lagTProduct Finset.univ a c x).2.2 hn
  have heq : (fun z : ℂ => c * ∏ i, (z - a i)) = f := (funext hf).symm
  rw [heq] at h1 h2
  have he := ode x
  rw [h1,h2] at he
  apply Complex.ofReal_injective
  push_cast
  apply mul_left_cancel₀ nz
  rw [mul_zero]
  convert he using 1
  ring

lemma lagCross {d : ℕ} (a : Fin d → ℝ) (r : ℝ) (hu : ∀ i, a i ≤ r)
    (hr : ∃ i, a i = r) (s : ℝ) (hs : 0 < s) :
    ∃ x : ℝ, r < x ∧ (∑ i, 1 / (x - a i)) = s := by
  obtain ⟨j, hj⟩ := hr
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_le j.val |>.trans_lt j.isLt)
  have hd' : 0 < (d : ℝ) := zero_lt_one.trans_le hd
  let l := r + 1/s
  let u := r + (d : ℝ)/s
  let F := fun x : ℝ => ∑ i, 1 / (x - a i)
  have hl : r < l := lt_add_of_pos_right _ (one_div_pos.mpr hs)
  have hlu : l ≤ u := add_le_add_right (div_le_div_of_nonneg_right hd hs.le) _
  have hc : ContinuousOn F (Set.Icc l u) := by
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun x hx => (sub_pos.mpr ((hu i).trans_lt (hl.trans_le hx.1))).ne')
  have hleft : s ≤ F l := by
    have he : 1 / (l - a j) = s := by simp [l, hj]
    exact he.ge.trans (Finset.single_le_sum
      (f := fun i => 1 / (l - a i))
      (fun i _ => (one_div_pos.mpr (sub_pos.mpr ((hu i).trans_lt hl))).le)
      (Finset.mem_univ j))
  have hright : F u ≤ s := by
    calc
      F u ≤ ∑ _ : Fin d, 1 / ((d : ℝ) / s) := by
        apply Finset.sum_le_sum
        intro i _
        exact one_div_le_one_div_of_le (div_pos hd' hs) (by dsimp [u]; linarith [hu i])
      _ = s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hlu hc (show s ∈ Set.Icc (F u) (F l)
    from ⟨hright, hleft⟩)
  exact ⟨x, hl.trans_le hx.1, he⟩

open Audit.A2580 Matrix
open scoped ComplexOrder

lemma lagRoots {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    ∃ (a : Fin d → ℝ) (c : ℂ) (r : ℝ),
      c ≠ 0 ∧ (∀ z : ℂ, lag (d := d) m z = c * ∏ i, (z - a i)) ∧
      maxroot (lag (d := d) m) r ∧ (∀ i, a i ≤ r) ∧ (∃ i, a i = r) := by
  let A := fun _ : Fin m => (1 / (m : ℂ)) • (1 : Mat d)
  have ha (i) : (A i).PosSemidef := by
    exact Matrix.PosSemidef.one.smul (show (0:ℂ) ≤ 1 / (m : ℂ) by positivity)
  obtain ⟨a, hf⟩ := Audit.A2580.prove_claim_18 d m A ha
  have hm' : ∃ r, maxroot (mixed A) r := by
    obtain _ | n := d
    · omega
    · exact ⟨_, atLast hf⟩
  obtain ⟨r, hr, hu⟩ := hm'
  obtain ⟨c, hc, he⟩ := Audit.A2580.prove_claim_34 d m hd hm
  change ∀ z, mixed A z = _ at he
  obtain ⟨_, K, hK, hv⟩ := hf
  have hz (x : ℝ) : mixed A x = 0 ↔ lag (d := d) m x = 0 := by
    rw [he, mul_eq_zero, or_iff_right hc]
  refine ⟨a, K / c, r, div_ne_zero (Complex.ofReal_ne_zero.mpr hK.ne') hc, ?_,
    ⟨(hz r).mp hr, fun t h => hu t ((hz t).mpr h)⟩, ?_, ?_⟩
  · intro z
    rw [div_mul_eq_mul_div, eq_div_iff hc, mul_comm _ c, ← he, hv]
  · intro i
    apply hu
    rw [hv]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))
  · rw [hv, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.mpr hK.ne'),
      Finset.prod_eq_zero_iff] at hr
    obtain ⟨i, _, hi⟩ := hr
    exact ⟨i, (Complex.ofReal_injective (sub_eq_zero.mp hi)).symm⟩

/- The logarithmic derivative S and the sum T of the squared inverse
   distances satisfy this identity strictly to the right of the last zero.
   No separateness of the zeros is assumed. -/
def lagIdentity {d : ℕ} (a : Fin d → ℝ) (m : ℝ) (r : ℝ) :=
  ∀ x : ℝ, r < x →
    x * ((∑ i, 1 / (x - a i))^2 - ∑ i, (1 / (x - a i))^2) +
    (m - d + 1 - m * x) * (∑ i, 1 / (x - a i)) + (d : ℝ) * m = 0

lemma lagLowerCalc {x h u m S T : ℝ} (hm : 0 < m) (hx : 0 < x)
    (he : x = (1+u)^2 - h)
    (hs : 0 ≤ S) (ht : T ≤ m * u^2 / h^2)
    (ho : x * (S^2 - T) + (m - m * u^2 + 1 - m*x) * S + m*u^2 * m = 0) :
    m * (h * (4*u - h)) ≤ 4 * x^2 * u^2 / h^2 := by
  have hq : (2*x*S + m*(1-u^2-x))^2 + m^2 * (h * (4*u-h)) =
      4*x * (x*T - S) := by
    have key : (2*x*S + m*(1-u^2-x))^2 + m^2 * (h * (4*u-h)) =
        4*x * (x*S^2 + (m - m*u^2 - m*x)*S + m*u^2*m) := by
      rw [he]
      ring
    rw [key]
    congr 1
    linarith only [ho]
  apply le_of_mul_le_mul_left _ hm
  calc
    _ = m^2 * (h * (4*u-h)) := by ring
    _ ≤ 4*x * (x*T - S) := by rw [← hq]; exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ 4*x * (x*(m*u^2/h^2)) := by
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ hs).trans
        (mul_le_mul_of_nonneg_left ht hx.le)) (by positivity)
    _ = _ := by ring

lemma lagLower {d : ℕ} (a : Fin d → ℝ) {r m u h x : ℝ}
    (hu : ∀ i, a i ≤ r) (hm : 0 < m) (hd : (d : ℝ) = m * u^2)
    (hx : 0 < x) (hh : 0 < h) (he : x = (1+u)^2 - h)
    (ho : lagIdentity a m r)
    (hb : 4 * x^2 * u^2 / h^2 < m * (h * (4*u - h))) :
    x - h < r := by
  by_contra! hbad
  have hdist (i) : h ≤ x - a i := by linarith only [hu i, hbad]
  have hs (i) : 0 ≤ 1 / (x - a i) := one_div_nonneg.mpr (hh.le.trans (hdist i))
  have ht : ∑ i, (1 / (x - a i))^2 ≤ m * u^2 / h^2 := by
    calc
      _ ≤ ∑ _ : Fin d, (1/h)^2 :=
        Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (hs i) (one_div_le_one_div_of_le hh (hdist i)) 2)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hd]
        ring
  have hz := ho x (by linarith only [hbad, hh])
  rw [hd] at hz
  exact (not_le.mpr hb) (lagLowerCalc hm hx he (Finset.sum_nonneg (fun i _ => hs i)) ht hz)

lemma lagUpper {d : ℕ} (a : Fin d → ℝ) {r m u ε : ℝ}
    (ha : ∀ i, a i ≤ r) (hr : ∃ i, a i = r)
    (hm : 0 < m) (hu : 0 < u) (he : 0 < ε) (hd : (d : ℝ) = m * u^2)
    (ho : lagIdentity a m r) (hb : 1+u < m*ε) :
    r < (1+u)^2 + ε := by
  by_contra! hbad
  let s := m*u / (1+u)
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨y, hy, hsum⟩ := lagCross a r ha hr s hs
  have hy' : 0 < y := lt_trans (lt_of_lt_of_le (by positivity) hbad) hy
  have hz := ho y hy
  rw [hsum, hd] at hz
  have hn : 0 ≤ y*s^2 + (m - m*u^2 + 1 - m*y)*s + m*u^2*m := by
    rw [mul_sub, sub_add_eq_add_sub, sub_add_eq_add_sub] at hz
    exact (sub_eq_zero.mp hz).symm ▸
      (mul_nonneg hy'.le (Finset.sum_nonneg (fun i _ => sq_nonneg (1 / (y - a i)))))
  have hq : y*s^2 + (m - m*u^2 + 1 - m*y)*s + m*u^2*m =
      s * (1 + u + m*((1+u)^2-y)) / (1+u) := by
    unfold s
    field_simp
    ring
  rw [hq] at hn
  have hneg : 1 + u + m*((1+u)^2-y) < 0 := by
    have hgap : (1+u)^2 - y < -ε := by linarith only [hbad, hy]
    linarith only [hb, mul_lt_mul_of_pos_left hgap hm]
  exact not_lt_of_ge hn (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs hneg) (by positivity))

/- Fixed positive integers a,b specify the exact constant ratio.  Every
   sequence of positive integer pairs at that ratio runs through a subsequence
   of the positive multiples of its relatively prime representative.
   We bound the largest root directly and do not use the adjacent conjecture
   about a maximizing family of matrices. -/
theorem prove_claim_36 : Audit.A2580.claim_36 := by
  intro a b ha hb ε he
  let u := Real.sqrt ((a : ℝ) / b)
  have hu : 0 < u := by unfold u; positivity
  have hu2 : u^2 = (a : ℝ) / b := Real.sq_sqrt (by positivity)
  let h := min u (ε/2)
  have hh : 0 < h := lt_min hu (by positivity)
  have h1 : h ≤ u := min_le_left _ _
  have h2 : h ≤ ε / 2 := min_le_right _ _
  let x := (1+u)^2 - h
  have hx : 0 < x := by unfold x; nlinarith only [hu, h1, sq_nonneg u]
  have hc : 0 < h * (4*u-h) := mul_pos hh (by linarith only [hu,h1])
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((1+u)/ε) ((4*x^2*u^2/h^2)/(h*(4*u-h))))
  refine ⟨N, ?_⟩
  intro k hk hk'
  obtain ⟨w, c, r, hn, hw, hr, ha', hr'⟩ :=
    lagRoots (Nat.mul_pos hk' ha) (Nat.mul_pos hk' hb)
  refine ⟨r, hr, ?_⟩
  have hg : (N : ℝ) ≤ ↑(k*b) := by
    exact_mod_cast hk.trans (Nat.le_mul_of_pos_right k hb)
  have hlarge := lt_of_lt_of_le hN hg
  have hmass : 0 < (↑(k*b) : ℝ) := by positivity
  have hd : (↑(k*a) : ℝ) = ↑(k*b) * u^2 := by
    rw [hu2, Nat.cast_mul, Nat.cast_mul]
    field_simp
  have ho : lagIdentity w (↑(k*b)) r := by
    intro y hy
    exact lagTransfer hn hw (lagODE (k*a) (k*b)) y (fun i => (ha' i).trans_lt hy)
  have hLo := lagLower w ha' hmass hd hx hh rfl ho
    ((div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hlarge))
  have hHi := lagUpper w ha' hr' hmass hu he hd ho
    ((div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_left _ _) hlarge))
  change |r - (1+u)^2| < ε
  rw [abs_lt]
  unfold x at hLo
  constructor <;> linarith only [hLo, hHi, h2]

end Sub.S11340
