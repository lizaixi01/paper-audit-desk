import Mathlib
import Audit.A2514

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7873

open Audit.A2514

open Finset Real

noncomputable def eul (n k : ℕ) : ℝ :=
  ∑ l ∈ range (k+1), (-1:ℝ)^l * ((n+1).choose l:ℝ) * ((k:ℝ)+1-l)^n

theorem eulZero (n : ℕ) : eul n 0 = 1 := by simp [eul]

theorem eulStep (n k : ℕ) :
    eul (n+1) (k+1) = ((k:ℝ)+2)*eul n (k+1) + ((n:ℝ)-k)*eul n k := by
  unfold eul
  rw [sum_range_succ', sum_range_succ' (n := k+1) (f := fun l =>
    (-1:ℝ)^l * ((n+1).choose l:ℝ) * (((k+1:ℕ):ℝ)+1-l)^n)]
  rw [mul_add, add_right_comm (_ * ∑ _l ∈ _, _), mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro l _
    have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq (n+1) l)
    rw [Nat.choose_succ_succ] at hc ⊢
    push_cast at hc ⊢
    rw [show (k:ℝ)+1+1-(l+1) = (k:ℝ)+1-l by ring, pow_succ, pow_succ _ n]
    linear_combination -((-1:ℝ)^l * ((k:ℝ)+1-l)^n)*hc
  · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, sub_zero,
      Nat.cast_add, pow_succ]
    ring

theorem eulBase (k : ℕ) : eul 0 (k+1) = 0 := by
  have hz (i : ℕ) : Nat.choose 1 (i+1+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [eul, sum_range_succ', sum_range_succ']
  simp [hz]

theorem eulVanish (n k : ℕ) (hk : n ≤ k) : eul (n+1) (k+1) = 0 := by
  induction n generalizing k with
  | zero =>
    rw [eulStep, eulBase]
    cases k with
    | zero => simp
    | succ k => rw [eulBase]; ring
  | succ n ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [eulStep, ih _ (by omega), ih _ (by omega)]
    ring

theorem eulEnd (n : ℕ) : eul (n+1) n = 1 := by
  induction n with
  | zero => exact eulZero _
  | succ n ih =>
    rw [eulStep, eulVanish n n le_rfl, ih, Nat.cast_succ]
    ring

theorem eulReflect (n k : ℕ) (hk : k ≤ n) : eul (n+1) (n-k) = eul (n+1) k := by
  induction n generalizing k with
  | zero => have h : k = 0 := by omega
            rw [h]
  | succ n ih =>
    by_cases hk0 : k = 0
    · rw [hk0, Nat.sub_zero, eulEnd, eulZero]
    by_cases hkn : k = n+1
    · rw [hkn, Nat.sub_self, eulZero, eulEnd]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [show n+1-(j+1) = (n-(j+1))+1 by omega, eulStep, eulStep (n+1) j,
      show n-(j+1)+1 = n-j by omega, ih j (by omega), ih (j+1) (by omega),
      Nat.cast_sub (by omega : j+1 ≤ n)]
    push_cast
    ring

theorem foldSymmetric (m b : ℕ) (hb : b ≤ 1) (f : ℕ → ℝ)
    (hs : ∀ k ≤ 2*m+b, f (2*m+b-k) = f k) :
    ∑ k ∈ range (2*m+b+1), f k =
      (1+(b:ℝ))*f m + ∑ j ∈ Icc 1 m, 2 * f (m-j) := by
  have hp : ∑ j ∈ Icc 1 m, f (m-j) = ∑ k ∈ range m, f k := by
    apply sum_bij (fun j _ => m-j)
    · simp only [mem_Icc, mem_range]
      omega
    · simp only [mem_Icc]
      omega
    · simp only [mem_Icc, mem_range]
      intro k hk
      exact ⟨m-k, by omega, by omega⟩
    · intro _ _
      rfl
  have ht : ∑ k ∈ range m, f (m+1+b+k) = ∑ k ∈ range m, f k := by
    rw [← sum_range_reflect f]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    rw [← hs (m+1+b+k) (by omega), show 2*m+b-(m+1+b+k) = m-1-k by omega]
  rw [show 2*m+b+1 = m+1+b+m by omega, sum_range_add, ht, ← mul_sum, hp]
  rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
  · rw [Nat.add_zero, sum_range_succ, Nat.cast_zero]
    ring
  · have he : f (m+1) = f m := by
      rw [← hs (m+1) (by omega), show 2*m+1-(m+1) = m by omega]
    rw [sum_range_succ, sum_range_succ, Nat.cast_one, he]
    ring

noncomputable def freq (n k : ℕ) : ℝ := n - 1 - 2*(k:ℝ)

noncomputable def waveTerm (n : ℕ) (x : ℝ) (k : ℕ) := eul n k * cos (freq n k * x)

noncomputable def waveSum (n : ℕ) (x : ℝ) := ∑ k ∈ range n, waveTerm n x k

theorem offsetBound (n : ℕ) : offset n ≤ 1 := by unfold offset; split <;> omega

theorem splitDegree (n : ℕ) (hn : 1 ≤ n) :
    n = 2*((n-1-offset n)/2) + offset n + 1 := by
  unfold offset
  split <;> omega

theorem foldWave {n m : ℕ} (he : n = 2*m + offset n + 1) (y : ℝ) :
    waveSum n y = (1+(offset n:ℝ))*waveTerm n y m +
      ∑ j ∈ Icc 1 m, 2 * waveTerm n y (m-j) := by
  unfold waveSum
  conv_lhs => arg 1; rw [he]
  apply foldSymmetric m (offset n) (offsetBound n)
  intro k hk
  have h1 : eul n (2*m+offset n-k) = eul n k := by
    have hh := eulReflect _ _ hk
    rwa [← he] at hh
  have h2 : freq n (2*m+offset n-k) = -freq n k := by
    unfold freq
    rw [Nat.cast_sub hk]
    have hc := congrArg (Nat.cast : ℕ → ℝ) he
    push_cast at hc ⊢
    linarith
  rw [waveTerm, h1, h2, neg_mul, cos_neg, waveTerm]

theorem freqHalf {n m j : ℕ} (he : n = 2*m + offset n + 1) (hj : j ≤ m) :
    freq n (m-j) = ((2*j+offset n : ℕ):ℝ) := by
  unfold freq
  rw [Nat.cast_sub hj]
  have hc := congrArg (Nat.cast : ℕ → ℝ) he
  push_cast at hc ⊢
  linarith

theorem coeffHalf {n m j : ℕ} (he : n = 2*m + offset n + 1) (hj : j ≤ m) :
    coeffA n (2*j+offset n) = (-1:ℝ)^j * 2 * eul n (m-j) := by
  have hd : n-(2*j+offset n) = 2*(m-j)+1 := by omega
  rw [coeffA, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    hd, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    pow_succ, (even_two_mul _).neg_pow, one_pow, one_mul, show (1:ℝ)- -1 = 2 by norm_num, eul]
  have hc := congrArg (Nat.cast : ℕ → ℝ) he
  have hv : ((n:ℝ)-((2*j+offset n : ℕ):ℝ)-1)/2 = ((m-j:ℕ):ℝ) := by
    rw [Nat.cast_sub hj]
    push_cast at hc ⊢
    linarith
  rw [hv]
  apply congrArg (fun x : ℝ => (-1:ℝ)^j * 2 * x)
  apply sum_congr rfl
  intro l _
  rw [sub_add_eq_add_sub]

theorem trigFold {n : ℕ} (hn : 1 ≤ n) (x y s : ℝ) (g : ℝ → ℝ)
    (h : ∀ j : ℕ, s^j * (-1)^j * g (((2*j+offset n : ℕ):ℝ)*x) =
      cos (((2*j+offset n : ℕ):ℝ)*y)) :
    trigSum n x g s = waveSum n y := by
  let m := (n-1-offset n)/2
  have he : n = 2*m+offset n+1 := splitDegree n hn
  have hp (j : ℕ) (hj : j ≤ m) :
      s^j * harmonicTerm n x g j = 2*waveTerm n y (m-j) := by
    rw [harmonicTerm, coeffHalf he hj, waveTerm, freqHalf he hj, ← h j]
    ring
  have hp0 := hp 0 (Nat.zero_le _)
  rw [pow_zero, one_mul, Nat.sub_zero] at hp0
  rw [trigSum, foldWave he y, hp0]
  apply congrArg₂ (·+·)
  · ring
  · exact sum_congr rfl fun j hj => hp j (mem_Icc.mp hj).2

theorem cotFold {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    trigSum n x cos (-1) = waveSum n x := by
  apply trigFold hn
  intro j
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

theorem tanFold {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    trigSum n x (fun y => sin (y + (1-(offset n:ℝ))*(π/2))) 1 = waveSum n (π/2-x) := by
  apply trigFold hn
  intro j
  rw [one_pow, one_mul]
  have hh := offsetBound n
  rcases show offset n = 0 ∨ offset n = 1 by omega with he|he
  · rw [he]
    push_cast
    rw [sub_zero, one_mul, sin_add_pi_div_two, add_zero,
      show 2*(j:ℝ)*(π/2-x) = (j:ℝ)*π-2*j*x by ring, cos_nat_mul_pi_sub]
  · rw [he]
    push_cast
    rw [sub_self, zero_mul, add_zero,
      show (2*(j:ℝ)+1)*(π/2-x) = (j:ℝ)*π-((2*j+1)*x-π/2) by ring,
      cos_nat_mul_pi_sub, cos_sub_pi_div_two]

theorem eulShift (n : ℕ) (hn : 1 ≤ n) (f : ℕ → ℝ) :
    ∑ k ∈ range (n+1), eul (n+1) k * f k =
      ∑ k ∈ range n, eul n k * (((k:ℝ)+1)*f k + ((n:ℝ)-k)*f (k+1)) := by
  have hz : eul n n = 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact eulVanish m m le_rfl
  have hm := sum_range_succ' (fun k => eul n k * (((k:ℝ)+1)*f k)) n
  rw [sum_range_succ, hz, zero_mul, add_zero, eulZero, one_mul, Nat.cast_zero, zero_add, one_mul] at hm
  simp_rw [mul_add (eul n _) _ _]
  rw [sum_add_distrib, hm, add_right_comm, ← sum_add_distrib, sum_range_succ', eulZero, one_mul]
  apply congrArg (· + f 0)
  apply sum_congr rfl
  intro k _
  rw [eulStep, Nat.cast_succ]
  ring

noncomputable def waveSlope (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range n, eul n k * (-sin (freq n k * x) * freq n k)

theorem waveDerivative (n : ℕ) (x : ℝ) : HasDerivAt (waveSum n) (waveSlope n x) x := by
  unfold waveSum waveSlope waveTerm
  apply HasDerivAt.fun_sum
  intro k _
  have h : HasDerivAt (fun y => freq n k * y) (freq n k) x := by
    simpa using (hasDerivAt_id' x).const_mul (freq n k)
  exact ((Real.hasDerivAt_cos _).comp x h).const_mul _

theorem waveStep (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    waveSum (n+1) x = ((n:ℝ)+1)*cos x*waveSum n x - sin x*waveSlope n x := by
  unfold waveSum waveTerm waveSlope
  rw [eulShift n hn (fun k => cos (freq (n+1) k * x)), mul_sum, mul_sum,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  have h1 : freq (n+1) k * x = freq n k * x + x := by
    unfold freq
    push_cast
    ring
  have h2 : freq (n+1) (k+1) * x = freq n k * x - x := by
    unfold freq
    push_cast
    ring
  rw [h1, h2, cos_add, cos_sub]
  unfold freq
  ring

noncomputable def quotientWave (n : ℕ) (x : ℝ) := waveSum n x / sin x^(n+1)

theorem quotientDerivative {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : sin x ≠ 0) :
    HasDerivAt (quotientWave n) (-quotientWave (n+1) x) x := by
  have h := (waveDerivative n x).fun_div ((Real.hasDerivAt_sin x).fun_pow (n+1))
    (pow_ne_zero _ hx)
  unfold quotientWave
  convert h using 1
  rw [waveStep n hn, Nat.add_sub_cancel, Nat.cast_succ]
  field_simp
  ring

theorem quotientBase (x : ℝ) : quotientWave 1 x = 1 / sin x ^ 2 := by
  simp [quotientWave, waveSum, waveTerm, eulZero, freq]

theorem cotDeriv {x : ℝ} (hx : sin x ≠ 0) : deriv cot x = -1 / sin x^2 := by
  have he : cot = fun x => cos x / sin x := funext cot_eq_cos_div_sin
  rw [he, ((Real.hasDerivAt_cos x).fun_div (Real.hasDerivAt_sin x) hx).deriv]
  rw [show -sin x * sin x - cos x * cos x = -1 by nlinarith [sin_sq_add_cos_sq x]]

theorem iteratedWaves (n : ℕ) (hn : 1 ≤ n) :
    ∀ x : ℝ, (cos x ≠ 0 → iteratedDeriv n tan x = quotientWave n (π/2-x)) ∧
      (sin x ≠ 0 → iteratedDeriv n cot x = (-1:ℝ)^n * quotientWave n x) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro x
    rw [iteratedDeriv_one, iteratedDeriv_one, quotientBase, quotientBase, sin_pi_div_two_sub,
      Real.deriv_tan]
    exact ⟨fun _ => rfl, fun hx => by rw [cotDeriv hx]; ring⟩
  | succ n hn ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    constructor
    · intro hx
      have hs : sin (π/2-x) ≠ 0 := by rwa [sin_pi_div_two_sub]
      have hd := (quotientDerivative hn hs).comp x ((hasDerivAt_id' x).const_sub (π/2))
      have hd' := hd.congr_of_eventuallyEq (f₁ := iteratedDeriv n tan)
        ((Real.continuous_cos.continuousAt.eventually_ne hx).mono (fun y hy => (ih y).1 hy))
      rw [hd'.deriv]
      ring
    · intro hx
      have hd := (quotientDerivative hn hx).const_mul ((-1:ℝ)^n)
      have hd' := hd.congr_of_eventuallyEq (f₁ := iteratedDeriv n cot)
        ((Real.continuous_sin.continuousAt.eventually_ne hx).mono (fun y hy => (ih y).2 hy))
      rw [hd'.deriv, pow_succ]
      ring

theorem prove_claim_3 : Audit.A2514.claim_3 := by
  intro n hn x
  constructor
  · intro hx
    rw [(iteratedWaves n hn x).1 hx, tanFold hn, quotientWave, sin_pi_div_two_sub]
    ring
  · intro hx
    rw [(iteratedWaves n hn x).2 hx, cotFold hn, quotientWave]
    ring

end Sub.S7873
