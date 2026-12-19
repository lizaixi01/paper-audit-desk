import Mathlib
import Audit.A6964

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7907

open Audit.A6964

theorem factorPair (a b d : ℕ) (hd : 0 < d) (hc : Nat.gcd (Nat.gcd a b) d = 1) :
    ∃ i j, goodFactors a b d i j := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨1,1,one_pos,one_pos,rfl,by simp,by simp⟩
  | prime_pow p k hp hk =>
    by_cases hpa : p ∣ a
    · have hpb : ¬p ∣ b := by
        intro h
        have he := Nat.dvd_gcd (Nat.dvd_gcd hpa h) (dvd_pow_self p hk.ne')
        rw [hc] at he
        exact hp.ne_one (Nat.dvd_one.mp he)
      exact ⟨1,p^k,one_pos,hd,(one_mul _).symm,by simp,
        ((hp.coprime_iff_not_dvd.mpr hpb).symm.pow_right k).gcd_eq_one⟩
    · exact ⟨p^k,1,hd,one_pos,(mul_one _).symm,
        ((hp.coprime_iff_not_dvd.mpr hpa).symm.pow_right k).gcd_eq_one,by simp⟩
  | coprime x y hx hy _ ihx ihy =>
    have hh := Nat.coprime_iff_gcd_eq_one.mpr hc
    obtain ⟨i,j,hi,hj,he,h1,h2⟩ := ihx (by omega)
      (hh.coprime_dvd_right (dvd_mul_right _ _)).gcd_eq_one
    obtain ⟨u,v,hu,hv,hf,h3,h4⟩ := ihy (by omega)
      (hh.coprime_dvd_right (dvd_mul_left _ _)).gcd_eq_one
    refine ⟨i*u,j*v,Nat.mul_pos hi hu,Nat.mul_pos hj hv,?_,?_,?_⟩
    · rw [he,hf]; ring
    · exact Nat.Coprime.mul_right h1 h3
    · exact Nat.Coprime.mul_right h2 h4

theorem ceilPair {x y m : ℕ} (h : m ≤ x*y) : ceilTwiceSqrt m ≤ x+y := by
  have hs : 4*m ≤ (x+y)*(x+y) := by
    have h' : (m:ℤ) ≤ (x:ℤ)*y := by exact_mod_cast h
    have hh : 4*(m:ℤ) ≤ ((x:ℤ)+y)*((x:ℤ)+y) := by nlinarith [sq_nonneg ((x:ℤ)-y)]
    exact_mod_cast hh
  have hr := Nat.sqrt_le (4*m)
  have ht : Nat.sqrt (4*m) ≤ x+y := Nat.mul_self_le_mul_self_iff.mp (hr.trans hs)
  unfold ceilTwiceSqrt
  dsimp only
  split
  · exact ht
  · next hn =>
    apply Nat.lt_of_le_of_ne ht
    intro he
    rw [← he] at hs
    exact hn (le_antisymm hr hs)

theorem coprimeRemainder {a b n d : ℕ} (he : a*b = n+d) (hc : a.gcd d = 1) :
    a.gcd n = 1 := by
  have h1 : a.gcd n ∣ n+d := he ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_left a n) b
  have hd := Nat.dvd_sub h1 (Nat.gcd_dvd_right a n)
  rw [Nat.add_sub_cancel_left] at hd
  have h := Nat.dvd_gcd (Nat.gcd_dvd_left a n) hd
  rw [hc] at h
  exact Nat.dvd_one.mp h

theorem prove_claim_3 : Audit.A6964.claim_3 := by
  intro a b n d ha hb _ hd he hc
  refine ⟨factorPair a b d hd hc, ?_⟩
  rintro ⟨_,s,t,hs,ht,hst⟩ hab i j ⟨hi,hj,hdij,hci,hcj⟩
  obtain ⟨x,y,_,_,hxy,rfl⟩ := hs.1
  have hmin := ceilPair hxy
  have ht' : a+b < t := by omega
  have h1 : 1 < i := by
    by_contra! h
    have hjd : j = d := by rw [hdij, show i = 1 by omega, one_mul]
    rw [hjd] at hcj
    exact ht.2 _ ht' ⟨b,a,hb,ha,by rw [mul_comm,he]; omega,add_comm _ _,
      by rw [Nat.add_sub_cancel]; exact coprimeRemainder ((mul_comm b a).trans he) hcj⟩
  have h2 : 1 < j := by
    by_contra! h
    have hid : i = d := by rw [hdij, show j = 1 by omega, mul_one]
    rw [hid] at hci
    exact ht.2 _ ht' ⟨a,b,ha,hb,by omega,rfl,
      by rw [Nat.add_sub_cancel]; exact coprimeRemainder he hci⟩
  exact ⟨h1, by nlinarith, h2, by nlinarith⟩

end Sub.S7907
