import Mathlib
import Audit.A3408
import Audit.A3408s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3408s4

open scoped BigOperators

set_option maxHeartbeats 100000 in
theorem pow_bridge (n : ℕ) (t : ℝ) (hn : 0 < n) :
    (n:ℂ)^(Complex.I*(t:ℂ)) = Audit.A3408s4.powIt n t := by
  rw [Audit.A3408s4.powIt,if_neg hn.ne',Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne')]
  congr 1
  rw [← Complex.natCast_log,Complex.ofReal_mul]
  ring

set_option maxHeartbeats 100000 in
theorem dist_bridge (f f' g g' : ℕ → ℂ) (X : ℝ)
    (hf : ∀ n, 0<n → f n = f' n) (hg : ∀ n, 0<n → g n = g' n) :
    Audit.A3408.pretentiousDist f g X = Audit.A3408s4.pretentiousDist f' g' X := by
  unfold Audit.A3408.pretentiousDist Audit.A3408.pretentiousDistSq Audit.A3408s4.pretentiousDist Audit.A3408s4.distSq
  congr 1
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_range,Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨_,hp⟩,hprime⟩; exact ⟨hp,hprime⟩
    · rintro ⟨hp,hprime⟩; exact ⟨⟨hprime.pos,hp⟩,hprime⟩
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2.pos
    rw [hf p hp',hg p hp']

set_option maxHeartbeats 100000 in
theorem M_bridge (f f' : ℕ → ℂ) (X : ℝ) (hf : ∀ n, 0<n → f n = f' n) :
    Audit.A3408.MVal f X = Audit.A3408s4.Mfun f' X := by
  unfold Audit.A3408.MVal Audit.A3408s4.Mfun
  congr 1
  ext d
  constructor
  · rintro ⟨t,ht,he⟩
    exact ⟨t,ht,he.trans (congrArg (fun z : ℝ => z^2) (dist_bridge f f' _ _ X hf (fun n hn => pow_bridge n t hn)))⟩
  · rintro ⟨t,ht,he⟩
    exact ⟨t,ht,he.trans (congrArg (fun z : ℝ => z^2) (dist_bridge f f' _ _ X hf (fun n hn => pow_bridge n t hn))).symm⟩

set_option maxHeartbeats 100000 in
theorem range_bridge (X h x : ℝ) (hh : 10≤h) (hX : h≤X) (hx : x ∈ Set.Icc X (2*X)) :
    ((Finset.Icc 1 ⌊2*X+h⌋₊).filter (fun n : ℕ => x≤(n:ℝ) ∧ (n:ℝ)≤x+h)) =
      Finset.Icc ⌈x⌉₊ ⌊x+h⌋₊ := by
  ext n
  simp only [Finset.mem_filter,Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff (by linarith [hx.1] : 0≤x+h),Nat.le_floor_iff (by linarith : 0≤2*X+h)]
  constructor
  · rintro ⟨_,h1,h2⟩; exact ⟨h1,h2⟩
  · rintro ⟨h1,h2⟩
    refine ⟨⟨?_,by linarith [hx.2]⟩,h1,h2⟩
    by_contra hnot
    have hz : n=0 := by omega
    rw [hz,Nat.cast_zero] at h1
    linarith [hx.1]

set_option maxHeartbeats 100000 in
theorem integral_bridge (f f' : ℕ → ℂ) (X h : ℝ) (hh : 10≤h) (hX : h≤X)
    (hf : ∀ n, 0<n → f n = f' n) :
    (∫ x in X..(2*X), ‖(1/(h:ℂ))*∑ n ∈ ((Finset.Icc 1 ⌊2*X+h⌋₊).filter
      (fun n : ℕ => x≤(n:ℝ) ∧ (n:ℝ)≤x+h)), f n‖^2) =
    (∫ x in X..(2*X), ‖(∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x+h⌋₊, f' n)/(h:ℂ)‖^2) := by
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [Set.uIcc_of_le (by linarith : X≤2*X)] at hx
  rw [range_bridge X h x hh hX hx]
  have hs : (∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x+h⌋₊, f n) = ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x+h⌋₊, f' n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hle := (Nat.ceil_le.mp (Finset.mem_Icc.mp hn).1)
    have hp : 0<n := by
      by_contra hnot
      have hz : n=0 := by omega
      rw [hz,Nat.cast_zero] at hle
      linarith [hx.1]
    exact hf n hp
  rw [hs,one_div,div_eq_mul_inv,mul_comm ((h:ℂ)⁻¹)]

set_option maxHeartbeats 100000 in
theorem M_nonneg (f : ℕ → ℂ) (X : ℝ) (hX : 0≤X) : 0≤Audit.A3408s4.Mfun f X := by
  unfold Audit.A3408s4.Mfun
  apply le_csInf
  · exact ⟨_,0,by rw [abs_zero]; exact hX,rfl⟩
  · rintro y ⟨t,ht,rfl⟩
    exact sq_nonneg _

set_option maxHeartbeats 100000 in
theorem rhs_nonneg (f : ℕ → ℂ) (X h : ℝ) (hh : 10≤h) (hX : h≤X) :
    0≤ Real.exp (-Audit.A3408s4.Mfun f X)*Audit.A3408s4.Mfun f X +
      (Real.log (Real.log h))^2/(Real.log h)^2 + 1/(Real.log X)^((1:ℝ)/50) := by
  exact add_nonneg (add_nonneg (mul_nonneg (Real.exp_nonneg _) (M_nonneg f X (by linarith)))
    (div_nonneg (sq_nonneg _) (sq_nonneg _))) (div_nonneg zero_le_one (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))

set_option maxHeartbeats 100000 in
theorem normalize_f (f : ℕ → ℂ) (hf : Audit.A3408.IsOneBoundedMult f) :
    Audit.A3408s4.IsOneBoundedMultiplicative (fun n => if n=0 then 0 else f n) := by
  obtain ⟨h1,hm,hb⟩ := hf
  refine ⟨by simp only [Nat.one_ne_zero,ite_false,h1],?_,?_⟩
  · intro n
    dsimp only
    by_cases hn : n=0
    · rw [if_pos hn,norm_zero]; norm_num
    · rw [if_neg hn]; exact hb n (by omega)
  · intro m n hmn
    by_cases hm0 : m=0
    · subst m; simp only [zero_mul,ite_true]
    · by_cases hn0 : n=0
      · subst n; simp only [mul_zero,ite_true]
      · simp only [hm0,hn0,mul_ne_zero hm0 hn0,ite_false,hm m n hmn]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3408.claim_4 ↔ Audit.A3408s4.claim_1 := by
  unfold Audit.A3408.claim_4 Audit.A3408s4.claim_1
  constructor
  · rintro ⟨C,H⟩
    refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
    intro f X h hf hX hh
    have hF : Audit.A3408.IsOneBoundedMult f := ⟨hf.1,hf.2.2,fun n hn => hf.2.1 n⟩
    have he := H f hF X h hh hX
    rw [integral_bridge f f X h hh hX (fun _ _ => rfl),M_bridge f f X (fun _ _ => rfl)] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rhs_nonneg f X h hh hX))
  · rintro ⟨C,hC,H⟩
    refine ⟨C,?_⟩
    intro f hf X h hh hX
    let f' : ℕ → ℂ := fun n => if n=0 then 0 else f n
    have hp (n : ℕ) (hn : 0<n) : f n=f' n := by
      change f n = if n=0 then 0 else f n
      rw [if_neg hn.ne']
    rw [integral_bridge f f' X h hh hX hp,M_bridge f f' X hp]
    exact H f' X h (normalize_f f hf) hX hh

end Sub.S3408s4
