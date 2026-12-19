import Mathlib
import Audit.A2378

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8004

open Audit.A2378

open scoped NumberTheorySymbols

theorem oddSquare {m : ℕ} (hm : m % 2 = 1) : m^2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have h : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  rcases h with h|h|h|h <;> rw [h]

theorem symSquare {x q : ℕ} (h : Nat.Coprime (x^2) q) : J((x:ℤ)^2 | q) = 1 := by
  apply jacobiSym.sq_one'
  rw [Int.gcd_natCast_natCast]
  exact Nat.Coprime.of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) h

theorem symEq {x y q : ℕ} (h : q ∣ x+y) : J((x:ℤ) | q) = J(-1*y | q) := by
  apply jacobiSym.mod_left'
  apply Int.modEq_iff_dvd.mpr
  rw [show (-1:ℤ)*y-x = -((x:ℤ)+y) by ring, dvd_neg]
  exact_mod_cast h

-- Every odd divisor of a has symbol +1 modulo e, by reciprocity.
theorem symOddDivisor {u v a e q : ℕ} (h : 4*a = u^2*e+v^2)
    (hu : Nat.Coprime (u^2) a) (hv : Nat.Coprime (v^2) a)
    (he : e % 4 = 3) (hq : q ∣ a) (ho : Odd q) :
    J((q:ℤ) | e) = 1 := by
  have hs := symEq (x:=u^2*e) (y:=v^2) (q:=q) (by rw [← h]; exact dvd_mul_of_dvd_right hq _)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.mul_left,
    symSquare (hu.of_dvd_right hq),symSquare (hv.of_dvd_right hq),one_mul,mul_one,
    jacobiSym.at_neg_one ho] at hs
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with hq'|hq'
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four hq' (Nat.odd_iff.mpr (by omega)),
      hs,ZMod.χ₄_nat_one_mod_four hq']
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four hq' he,hs,ZMod.χ₄_nat_three_mod_four hq']
    norm_num

theorem symDivisor {u v a e : ℕ} (h : 4*a = u^2*e+v^2)
    (hu : Nat.Coprime (u^2) a) (hv : Nat.Coprime (v^2) a)
    (he : (e+1) % 8 = (4*a) % 8) (q : ℕ) (hq : q ∣ a) (hq0 : 0 < q) :
    J((q:ℤ) | e) = 1 := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases ho : Odd q
    · exact symOddDivisor h hu hv (by omega) hq ho
    have hd : 2 ∣ q := by rw [Nat.odd_iff] at ho; omega
    have ha : 2 ∣ a := dvd_trans hd hq
    have he' : e % 8 = 7 := by omega
    have ht : J(2 | e) = 1 := by
      rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight,he']
      norm_num [show e % 2 = 1 by omega]
    obtain ⟨r,hr⟩ := hd
    have hi := ih r (by omega) (dvd_trans (by rw [hr]; exact dvd_mul_left _ _) hq) (by omega)
    rw [hr,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,ht,hi,one_mul]

theorem symbolObstruction {u v a e b c : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : 4*a = u^2*e+v^2) (hva : Nat.Coprime (v^2) a) (hea : Nat.Coprime (u^2*e) a)
    (hb : 0 < b) (hc : 0 < c) (hd : b*c ∣ a) (hs : e ∣ b+c) : False := by
  obtain ⟨hua,he⟩ := Nat.coprime_mul_iff_left.mp hea
  have h8 : (e+1) % 8 = (4*a) % 8 := by
    rw [h,Nat.add_mod (u^2*e),Nat.mul_mod,oddSquare hu,oddSquare hv,one_mul,
      Nat.add_mod e 1 8]
    omega
  have hp := symDivisor h hua hva h8 (b*c) hd (Nat.mul_pos hb hc)
  have hbn : Nat.Coprime (b^2) e :=
    (Nat.Coprime.of_dvd_left (dvd_trans (dvd_mul_right b c) hd) he.symm).pow_left _
  have hm := symEq (x:=b*c) (y:=b^2) (q:=e) (by
    rw [show b*c+b^2 = b*(b+c) by ring]
    exact dvd_mul_of_dvd_right hs _)
  rw [hp,Nat.cast_pow,jacobiSym.mul_left,symSquare hbn,
    jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_three_mod_four (by omega)] at hm
  norm_num at hm

-- In both denominator patterns, cancel the prescribed square factors.
-- Reduce y:z to b:c before extracting the common divisor e of b+c.
theorem noNormalized {u v a y z : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (hy : 0 < y) (hz : 0 < z) (huy : Nat.Coprime (u^2) (y*z))
    (hva : Nat.Coprime (v^2) a)
    (h : 4*a*(y*z) = u^2*(a*(y+z))+v^2*(y*z)) : False := by
  have hle : v^2 ≤ 4*a :=
    Nat.le_of_mul_le_mul_right (h.symm ▸ Nat.le_add_left _ _) (Nat.mul_pos hy hz)
  have hsub : (4*a-v^2)*(y*z) = u^2*(a*(y+z)) := by rw [Nat.sub_mul,h,Nat.add_sub_cancel]
  obtain ⟨e,he⟩ := huy.dvd_of_dvd_mul_right (show u^2 ∣ (4*a-v^2)*(y*z) by rw [hsub]; exact dvd_mul_right _ _)
  have h₁ : 4*a = u^2*e+v^2 := by rw [← he,Nat.sub_add_cancel hle]
  have h₂ : Nat.Coprime (u^2*e) a := by
    apply Nat.coprime_of_dvd'
    intro k _ hk hka
    have hkv : k ∣ v^2 := by
      rw [Nat.dvd_add_iff_right hk,← h₁]
      exact dvd_mul_of_dvd_right hka _
    exact hva.gcd_eq_one ▸ Nat.dvd_gcd hkv hka
  rw [he,mul_assoc] at hsub
  have hyz := Nat.mul_left_cancel (show 0 < u^2 by exact pow_pos (by omega) _) hsub
  obtain ⟨g,b,c,hg,hbc,ry,rz⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left z hy)
  rw [ry,rz] at hyz
  have hr : e * (b*c*g) = a*(b+c) := by
    apply Nat.mul_right_cancel hg
    calc
      _ = e * (b*g*(c*g)) := by ring
      _ = _ := by rw [hyz]; ring
  have hb : 0 < b := Nat.pos_of_mul_pos_right (ry ▸ hy : 0 < b*g)
  have hc : 0 < c := Nat.pos_of_mul_pos_right (rz ▸ hz : 0 < c*g)
  have hec := (Nat.coprime_mul_iff_left.mp h₂).2
  have had : Nat.Coprime (b*c) (b+c) :=
    (Nat.coprime_self_add_right.mpr hbc).mul_left (Nat.coprime_add_self_right.mpr hbc.symm)
  apply symbolObstruction hu hv h₁ hva h₂ hb hc
  · apply had.dvd_of_dvd_mul_right
    rw [← hr]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · apply hec.dvd_of_dvd_mul_left
    rw [← hr]
    exact dvd_mul_right _ _

theorem noType {m x y z : ℕ} (hm : m % 2 = 1) (hy : 0 < y) (hz : 0 < z)
    (h : 4*x*y*z = m^2*(x*y+x*z+y*z)) :
    ¬ oneDivides (m^2) x y z ∧ ¬ twoDivide (m^2) x y z := by
  have hn : 0 < m^2 := pow_pos (by omega) _
  constructor
  · rintro ⟨hx,hyc,hzc⟩
    obtain ⟨a,rfl⟩ := Nat.dvd_of_mod_eq_zero hx
    have hc : Nat.Coprime (m^2) (y*z) := Nat.Coprime.mul_right hyc hzc
    apply noNormalized (a:=a) hm (by decide : 1 % 2 = 1) hy hz hc (by simp)
    apply Nat.mul_left_cancel hn
    linear_combination h
  · rintro ⟨hxc,hyc,hzc⟩
    obtain ⟨b,rfl⟩ := Nat.dvd_of_mod_eq_zero hyc
    obtain ⟨c,rfl⟩ := Nat.dvd_of_mod_eq_zero hzc
    apply noNormalized (a:=x) (by decide : 1 % 2 = 1) hm
      (Nat.pos_of_mul_pos_left hy) (Nat.pos_of_mul_pos_left hz) (by simp) hxc
    apply Nat.mul_left_cancel (Nat.mul_pos hn hn)
    linear_combination h

theorem prove_claim_1 : Audit.A2378.claim_1 := by
  intro m hm x y z hx hy hz h
  have h₁ := noType hm hy hz h
  have h₂ := noType (x:=y) hm hx hz (by linear_combination h)
  have h₃ := noType (x:=z) hm hx hy (by linear_combination h)
  rintro (h'|h'|h'|h'|h'|h')
  · exact h₁.1 h'
  · exact h₂.1 h'
  · exact h₃.1 h'
  · exact h₁.2 h'
  · exact h₂.2 h'
  · exact h₃.2 h'

end Sub.S8004
