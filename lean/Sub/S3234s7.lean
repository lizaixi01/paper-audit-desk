import Mathlib
import Audit.A3234
import Audit.A3234s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3234s7

open Audit.A3234 Audit.A3234s7 Finset

private theorem positive (d : ℕ) {z : ℝ} (hz : 0 < z) : 0 < matchPolyKdd d z := by
  unfold matchPolyKdd
  exact sum_pos' (fun i _ => by positivity) ⟨0,by simp,by simp⟩

private theorem total (d : ℕ) (z : ℝ) :
    (∑ k ∈ range (d+1+1), (k : ℝ) * (((d+1).choose k : ℝ)^2 * (k.factorial : ℝ)) * z^k) =
      ((d+1 : ℕ) : ℝ)^2 * z * matchPolyKdd d z := by
  rw [sum_range_succ', matchPolyKdd, mul_sum]
  simp only [Nat.cast_zero, zero_mul,mul_zero,add_zero]

  apply sum_congr rfl
  intro i _
  rw [Nat.factorial_succ, pow_succ z]
  have t : (((d+1 : ℕ) : ℝ) * (d.choose i : ℝ)) =
      (((d+1).choose (i+1) : ℕ) : ℝ) * ((i+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq d i
  rw [Nat.cast_mul]
  calc
    _ = ((((d+1).choose (i+1) : ℕ) : ℝ) * ((i+1 : ℕ) : ℝ))^2 *
        (i.factorial : ℝ) * z^i * z := by ring
    _ = _ := by rw [← t]; ring

private theorem density (d : ℕ) (z : ℝ) (hd : 2 ≤ d) :
    alphaMKdd d z = Audit.A3234.alphaMK d z := by
  cases d with
  | zero => omega
  | succ d =>
    unfold alphaMKdd Audit.A3234.alphaMK
    rw [show mKdd (d+1) z = matchPolyKdd (d+1) z from rfl, total, Nat.add_sub_cancel, mul_assoc _ z, mul_div_mul_left _ _ (by positivity)]

private theorem origRow (d : ℕ) (z : ℝ) (hd : 2 ≤ d) (hz : 0 < z)
    (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ d-1) :
    dualLam d z (i-1) * ((i : ℝ)^2*z) =
      dualLam d z i * (((d-1-i : ℕ) : ℝ) + (i : ℝ)^2*z) -
      dualLam d z (i+1) * ((d-1-i : ℕ) : ℝ) + (i : ℝ)*z*betaVal i z -
      alphaMK d z * betaVal i z * (((d-1 : ℕ) : ℝ) * betaVal i z + (i : ℝ)*z) := by
  have hpos : 0 < (i : ℝ) := by exact_mod_cast hi
  by_cases h : i = d-1
  · have h₁ : d - 1 - (i - 1) = 1 := by omega
    have h₂ : d - 1 - i = 0 := by omega
    unfold dualLam
    rw [h₁, h₂, dualLamDown, dualLamDown]
    rw [h]
    have hp : 0 < ((d-1 : ℕ) : ℝ) := by rw [← h]; exact hpos
    simp only [Nat.cast_zero,zero_add,zero_mul,mul_zero,sub_zero, betaVal,Int.cast_natCast]
    field_simp
    rw [Nat.cast_sub (show 1 ≤ d by omega)]
    push_cast
    ring
  · let k := d-1-(i+1)
    have s₁ : d-1-(i-1) = k+2 := by omega
    have s₂ : d-1-i = k+1 := by omega
    unfold dualLam
    rw [s₁, s₂, dualLamDown]
    rw [show d-2-k = i by omega, ← s₂, div_mul_cancel₀ _ (by positivity)]

private theorem sameLam (d : ℕ) (z : ℝ) (hd : 2 ≤ d) (hz : 0 < z) (t : ℕ)
    (ht : t ≤ d-1) : lamVal d z t = dualLam d z t := by
  have h (l : ℕ) (hl : l ≤ d-1) : lamSeq d z l = dualLamDown d z l := by
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      match l with
      | 0 => rw [lamSeq,dualLamDown]
      | 1 =>
        rw [lamSeq,dualLamDown,density _ _ hd]
        simp [betaFN,betaVal,Nat.cast_sub (show 1 ≤ d by omega)]
      | k+2 =>
        rw [lamSeq,dualLamDown, ih (k+1) (by omega) (by omega), ih k (by omega) (by omega)]
        unfold lamStep betaFR betaVal
        have hp : 0 < (d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ d := by exact_mod_cast hd
          linarith
        have hp' : 0 < (d : ℝ) - 2 - k := by
          have : (k : ℝ) + 2 < d := by exact_mod_cast (show k+2 < d by omega)
          linarith
        simp only [density _ _ hd, Int.cast_natCast, Nat.cast_sub (show d-2-k ≤ d-1 by omega),
          Nat.cast_sub (show k ≤ d-2 by omega),Nat.cast_sub hd,Nat.cast_sub (show 1 ≤ d by omega),
          Nat.cast_one,Nat.cast_ofNat]
        push_cast
        field_simp
        ring
  exact (if_pos ht).trans (h _ (Nat.sub_le _ _))

private theorem value (d : ℕ) (z : ℝ) (hd : 2 ≤ d) (hz : 0 < z) (t : ℕ)
    (ht : t ≤ d-1) : fD d z t = FdVal d z t := by
  unfold fD FdVal
  rw [density d z hd,sameLam d z hd hz t ht,sameLam d z hd hz (t-1) (by omega)]
  by_cases u : t = 0 <;> simp [u]

private def term (n k : ℕ) (z : ℝ) : ℝ :=
  ((n.choose k : ℝ)^2 * (k.factorial : ℝ)) * z^k

private theorem coef (n k : ℕ) (z : ℝ) :
    term (n+1) (k+1) z = term n (k+1) z + (2*(n : ℝ)+1)*z*term n k z -
      z * ((k : ℝ) * ((n.choose k : ℝ)^2 * (k.factorial : ℝ)) * z^k) := by
  have c : (((n+1).choose (k+1) : ℕ) : ℝ) = (n.choose k : ℝ) + n.choose (k+1) := by
    exact_mod_cast Nat.choose_succ_succ n k
  have b : ((n : ℝ)+1) * (n.choose k : ℝ) = (((n+1).choose (k+1) : ℕ) : ℝ) * (k+1 : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [c] at b
  unfold term
  rw [c, Nat.factorial_succ, pow_succ]
  push_cast
  linear_combination -2 * (n.choose k : ℝ) * (k.factorial : ℝ) * z^k * z * b

private theorem lag (m : ℕ) (z : ℝ) :
    matchPolyKdd (m+1+1) z = (1+(2*((m+1 : ℕ) : ℝ)+1)*z)*matchPolyKdd (m+1) z -
      ((m+1 : ℕ) : ℝ)^2 * z^2 * matchPolyKdd m z := by
  have start (n : ℕ) :
      (∑ k ∈ range (n+1), term n (k+1) z) + 1 = matchPolyKdd n z := by
    have e : term n (n+1) z = 0 := by simp [term]
    rw [sum_range_succ, e, add_zero]
    change _ = ∑ k ∈ range (n+1), term n k z
    rw [sum_range_succ']
    simp [term]
  change (∑ k ∈ range (m+1+1+1), term (m+1+1) k z) = _
  rw [sum_range_succ']
  rw [sum_congr rfl (fun k _ => coef (m+1) k z),sum_sub_distrib,sum_add_distrib, ← mul_sum, ← mul_sum, total]
  have e : term (m+1+1) 0 z = 1 := by simp [term]
  rw [e]
  have x : (∑ k ∈ range (m+1+1), term (m+1) k z) = matchPolyKdd (m+1) z := rfl
  rw [x]
  linear_combination start (m+1)

private noncomputable def g (z : ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => z^2 * matchPolyKdd m z + (((m:ℝ)+1)-(i:ℝ))*z*g z i m

private theorem gpos {i m : ℕ} {z : ℝ} (hz : 0 < z) (hi : 0 < i) (hm : i ≤ m) :
    0 < g z i m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [g]
    have p := mul_pos (pow_pos hz 2) (positive m hz)
    by_cases h : i = m+1
    · rw [h,Nat.cast_add,Nat.cast_one,sub_self,zero_mul,zero_mul,add_zero]
      exact p
    · have b : (i : ℝ) < (m : ℝ) + 1 := by exact_mod_cast (by omega : i < m+1)
      exact add_pos p (mul_pos (mul_pos (sub_pos.mpr b) hz) (ih (by omega)))

private noncomputable def remn (m i : ℕ) (z : ℝ) : ℝ :=
  (i : ℝ)^2*z*g z i m - (m-(i:ℝ))*g z (i+1) m +
    z*matchPolyKdd (m+1) z - z*(1+((m:ℝ)+1+(i:ℝ))*z)*matchPolyKdd m z

private theorem remnStep (m i : ℕ) (z : ℝ) :
    remn (m+1) i z = ((m:ℝ)+1-(i:ℝ))*z*remn m i z := by
  unfold remn
  simp only [g, lag m z]
  push_cast
  ring

private theorem recG (m i : ℕ) (z : ℝ) (hi : 1 ≤ i) (hm : i ≤ m) :
    remn m i z = 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    cases i with
    | zero => omega
    | succ i => rw [remnStep, Nat.cast_succ, sub_self, zero_mul,zero_mul]
  | succ m _ ih => rw [remnStep, ih, mul_zero]

private noncomputable def q (d : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  matchPolyKdd d z * (z * (1 - (d:ℝ) * alphaMK d z) + dualLam d z i - dualLam d z (i-1))

private theorem recQ (m i : ℕ) (z : ℝ) (hm : 1 ≤ m) (hi : 1 ≤ i) (hle : i ≤ m)
    (hz : 0 < z) :
    (i:ℝ)^2*z*q (m+1) z i = ((m:ℝ)-i)*q (m+1) z (i+1) -
      m*z*matchPolyKdd (m+1) z + m*z*(1+((m:ℝ)+1+i)*z)*matchPolyKdd m z := by
  have h := origRow (m+1) z (by omega) hz i hi (by omega)
  have p : matchPolyKdd (m+1) z * alphaMK (m+1) z = z * matchPolyKdd m z := by
    unfold alphaMK
    rw [Nat.add_sub_cancel,mul_div_cancel₀ _ (positive _ hz).ne']
  simp only [Nat.add_sub_cancel,Nat.cast_sub hle,betaVal,Int.cast_natCast] at h
  unfold q
  rw [Nat.add_sub_cancel,Nat.cast_succ]
  linear_combination -matchPolyKdd (m+1) z * h + (m:ℝ)*(1+((m:ℝ)+1+i)*z)*p

private theorem qvalue (m : ℕ) (z : ℝ) (hm : 1 ≤ m) (hz : 0 < z) :
    ∀ i : ℕ, i ≤ m → 1 ≤ i → q (m+1) z i = (m:ℝ)*g z i m := by
  have localStep (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ m)
      (h : ((m:ℝ)-i)*q (m+1) z (i+1) = ((m:ℝ)-i)*(m*g z (i+1) m)) :
      q (m+1) z i = (m:ℝ)*g z i m := by
    have a := recQ m i z hm hi hle hz
    have b := recG m i z hi hle
    unfold remn at b
    have pos : 0 < (i:ℝ) := by exact_mod_cast hi
    apply mul_left_cancel₀ (show (i:ℝ)^2*z ≠ 0 by positivity)
    linear_combination a + h - (m:ℝ)*b
  intro i hle
  induction hle using Nat.decreasingInduction with
  | self => exact fun hi => localStep m hi le_rfl (by simp)
  | of_succ i hi ih =>
    intro h
    exact localStep i h hi.le (by rw [ih (by omega)])

private theorem valpos (d : ℕ) (z : ℝ) (hd : 2 ≤ d) (hz : 0 < z) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i ≤ d-1) : 0 < FdVal d z i := by
  cases d with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    have him : i ≤ m := by omega
    have e := qvalue m z hm hz i him hi
    have l : 0 < q (m+1) z i := by
      rw [e]
      exact mul_pos (Nat.cast_pos.mpr hm) (gpos hz hi him)
    unfold q at l
    unfold FdVal
    rw [if_neg (by omega : i ≠ 0)]
    exact mul_pos (Nat.cast_pos.mpr hi) (pos_of_mul_pos_right l (positive _ hz).le)

theorem solution : Audit.A3234.claim_7 ↔ Audit.A3234s7.claim_1 := by
  constructor
  · intro h d hd z hz a ha b hb ab
    rw [value d z hd hz a ha.2, value d z hd hz b hb.2]
    exact h d hd z hz a b ab hb.2
  · intro h d hd z hz a b ab hb
    by_cases h0 : a = 0
    · subst a
      exact (show FdVal d z 0 = 0 by simp [FdVal]).trans_lt (valpos d z hd hz b ab hb)
    have ha : a ≤ d-1 := le_trans ab.le hb
    rw [← value d z hd hz a ha, ← value d z hd hz b hb]
    exact h d hd z hz (Set.mem_Icc.mpr ⟨by omega,ha⟩) (Set.mem_Icc.mpr ⟨by omega,hb⟩) ab

end Sub.S3234s7
