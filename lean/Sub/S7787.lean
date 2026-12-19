import Mathlib
import Audit.A2785

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7787

open Audit.A2785

-- Reducing in the ring of algebraic integers makes every root of order
-- dividing a power of p equal to one.
theorem rootSumCongruent (s : Multiset ℂ) (m : ℤ) (p e : ℕ) (hp : p.Prime)
    (hs : s.sum = (m:ℂ)) (hr : ∀ z ∈ s, z^(p^e) = 1) : (p:ℤ) ∣ m - s.card := by
  let O := integralClosure ℤ ℂ
  let P : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hprime : P.IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  have hmax : P.IsMaximal := hprime.isMaximal (by
    intro h
    have h1 : (p:ℤ) ∈ P := Ideal.mem_span_singleton.mpr dvd_rfl
    rw [h, Ideal.mem_bot] at h1
    exact hp'.ne_zero h1)
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := O) P
  let π := Ideal.Quotient.mk Q
  have hz : (p : O ⧸ Q) = 0 := by
    have h1 : (p:ℤ) ∈ P := Ideal.mem_span_singleton.mpr dvd_rfl
    rw [Ideal.over_def Q P, Ideal.mem_under, ← Ideal.Quotient.eq_zero_iff_mem] at h1
    simpa using h1
  have hchar : CharP (O ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  have hfact : Fact p.Prime := ⟨hp⟩
  let z (a : {x // x ∈ s}) : O :=
    ⟨a, IsIntegral.of_pow (pow_pos hp.pos e) (by rw [hr _ a.property]; exact isIntegral_one)⟩
  have hsum : (s.attach.map z).sum = (m:O) := by
    apply (show Function.Injective O.val from fun _ _ h => Subtype.ext h)
    rw [map_multiset_sum, Multiset.map_map, map_intCast]
    change (s.attach.map Subtype.val).sum = (m:ℂ)
    rw [Multiset.attach_map_val, hs]
  have hmap : π ∘ z = fun _ => (1 : O ⧸ Q) := by
    funext a
    have hpow : z a ^ (p^e) = 1 := by
      apply (show Function.Injective O.val from fun _ _ h => Subtype.ext h)
      rw [map_pow, map_one]
      exact hr _ a.property
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := p^e)
    rw [sub_pow_char_pow _ _ e (p := p), Function.comp_apply, ← map_pow, hpow, map_one, one_pow,
      sub_self]
  have he := congrArg π hsum
  rw [map_multiset_sum, Multiset.map_map, hmap, Multiset.map_const', Multiset.sum_replicate,
    Multiset.card_attach, nsmul_one, map_intCast] at he
  apply (CharP.intCast_eq_zero_iff (O ⧸ Q) p _).mp
  rw [Int.cast_sub, Int.cast_natCast, he, sub_self]

theorem matrixRootPower {d n : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (hM : M^n = 1)
    (z : ℂ) (hz : z ∈ M.charpoly.roots) : z^n = 1 := by
  have hh : Module.End.HasEigenvalue M.toLin' z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hz
  obtain ⟨x,hx⟩ := (hh.pow n).exists_hasEigenvector
  have he := hx.apply_eq_smul
  rw [← Matrix.toLin'_pow, hM, Matrix.toLin'_one, LinearMap.id_apply] at he
  apply smul_left_injective ℂ hx.2
  exact he.symm.trans (one_smul ℂ x).symm

theorem prove_claim_52 : Audit.A2785.claim_52 := by
  intro G _ _ d f χ hχ p e g hp hg
  have hsplit := IsAlgClosed.splits (f g).charpoly
  have hcard : ((f g).charpoly.roots.card:ℤ) = χ 1 := by
    rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
    apply Int.cast_injective (α := ℂ)
    rw [hχ, map_one, Matrix.trace_one, Int.cast_natCast]
  rw [← hcard]
  apply rootSumCongruent _ _ p e hp
  · rw [hχ, Matrix.trace_eq_sum_roots_charpoly_of_splits hsplit]
  · exact matrixRootPower (f g) (by rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one])

theorem unitCongruence {h u w : ℤ} (hh : h ∣ 24) (he : h ∣ u*w-1) : h ∣ u-w := by
  have h24 : 24 ∣ u^3*(u^2-1) := by
    have hm : u ≡ u%24 [ZMOD 24] := (Int.emod_emod u 24).symm
    apply Int.modEq_zero_iff_dvd.mp
    apply ((hm.pow 3).mul ((hm.pow 2).sub (Int.ModEq.refl 1))).trans
    apply Int.modEq_zero_iff_dvd.mpr
    have hlo := Int.emod_nonneg u (show (24:ℤ) ≠ 0 by decide)
    have hhi := Int.emod_lt_of_pos u (show (0:ℤ) < 24 by decide)
    interval_cases u%24 <;> norm_num
  have hs : h ∣ u^2 - 1 := by
    convert dvd_sub (dvd_mul_of_dvd_left (hh.trans h24) (w^3))
      (dvd_mul_of_dvd_left he (((u*w)^2 + u*w + 1)*(u^2-1))) using 1
    ring
  convert dvd_sub (dvd_mul_of_dvd_left hs w) (dvd_mul_of_dvd_left he u) using 1
  ring

theorem twistFacts {h m a b c d : ℤ} (hh : h ∣ 24) (he : a*d-b*(m*c) = 1)
    (ht : h ∣ a*c-b*d) :
    h ∣ (a^2-m*b^2)-(d^2-m*c^2) ∧ h ∣ a*b-c*d := by
  have hi : h ∣ (a^2-m*b^2)*(d^2-m*c^2)-1 := by
    rw [show (a^2-m*b^2)*(d^2-m*c^2)-1 =
      (a*d-b*(m*c))^2-1 - m*(a*c-b*d)^2 by ring, he, one_pow, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_pow ht (by decide : (2:ℕ) ≠ 0)) _)
  have hw := unitCongruence hh hi
  refine ⟨hw, ?_⟩
  rw [show a*b-c*d = d*b*((a^2-m*b^2)-(d^2-m*c^2)) - (m*b^2+d^2)*(a*c-b*d) by
    linear_combination -(a*b-c*d)*he]
  exact dvd_sub (dvd_mul_of_dvd_right hw _) (dvd_mul_of_dvd_right ht _)

def scaledGroup (m h : ℤ) (A : MxM) : Prop := mxGamma m A ∧ h ∣ A.a*(A.c/m)-A.b*A.d

theorem scaledGroupClosed {m h : ℤ} (hm : m ≠ 0) (hh : h ∣ 24) : mxGroup (scaledGroup m h) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [scaledGroup, mxId, mxGamma, mxSL]
  · rintro ⟨a,b,C,d⟩ ⟨⟨he,hC⟩, ht⟩
    change m ∣ C at hC
    obtain ⟨c,rfl⟩ := hC
    change a*d-b*(m*c) = 1 at he
    change h ∣ a*(m*c/m)-b*d at ht
    rw [Int.mul_ediv_cancel_left _ hm] at ht
    refine ⟨⟨?_, dvd_neg.mpr (dvd_mul_right m c)⟩, ?_⟩
    · change d*a-(-b)*(-(m*c)) = 1
      linear_combination he
    · change h ∣ d*(-(m*c)/m)-(-b)*a
      rw [← mul_neg, Int.mul_ediv_cancel_left _ hm, show d*(-c)-(-b)*a = a*b-c*d by ring]
      exact (twistFacts hh he ht).2
  · rintro ⟨a,b,C,d⟩ ⟨e,f,G,i⟩ ⟨⟨he,hC⟩, ht⟩ ⟨⟨he',hG⟩, ht'⟩
    change m ∣ C at hC
    change m ∣ G at hG
    obtain ⟨c,rfl⟩ := hC
    obtain ⟨g,rfl⟩ := hG
    change a*d-b*(m*c) = 1 at he
    change e*i-f*(m*g) = 1 at he'
    change h ∣ a*(m*c/m)-b*d at ht
    change h ∣ e*(m*g/m)-f*i at ht'
    rw [Int.mul_ediv_cancel_left _ hm] at ht ht'
    have hq : m*c*e+d*(m*g) = m*(c*e+d*g) := by ring
    refine ⟨⟨?_, ⟨_,hq⟩⟩,?_⟩
    · change (a*e+b*(m*g))*(m*c*f+d*i)-(a*f+b*i)*(m*c*e+d*(m*g)) = 1
      linear_combination (e*i-f*(m*g))*he + he'
    · change h ∣ (a*e+b*(m*g))*((m*c*e+d*(m*g))/m)-(a*f+b*i)*(m*c*f+d*i)
      rw [hq, Int.mul_ediv_cancel_left _ hm]
      have hv := (twistFacts hh he' ht').1
      convert dvd_add (dvd_add (dvd_mul_of_dvd_left ht (e^2-m*f^2))
        (dvd_mul_of_dvd_right ht' (a*d+m*b*c))) (dvd_mul_of_dvd_right hv (b*d)) using 1
      ring

theorem preservedCongruence {m h : ℤ} (hm : m ≠ 0) (hh : h ∣ 24) (t : MxT) (A : MxM)
    (hA : scaledGroup m h A) (hf : m ∣ t.f) (ht : h ∣ t.l - t.f/m) :
    h ∣ (mxAct t A).l - (mxAct t A).f/m := by
  obtain ⟨⟨he, ⟨c,hc⟩⟩, ha⟩ := hA
  obtain ⟨r,hr⟩ := hf
  rw [hr, Int.mul_ediv_cancel_left _ hm] at ht
  unfold mxSL at he
  rw [hc] at he ha
  rw [Int.mul_ediv_cancel_left _ hm] at ha
  have hv := (twistFacts hh he ha).1
  have hq : (mxAct t A).f = m*(r*A.a^2+t.g*A.a*c+t.l*m*c^2) := by
    simp only [mxAct, hr, hc]
    ring
  rw [hq, Int.mul_ediv_cancel_left _ hm]
  simp only [mxAct, hr]
  convert dvd_sub (dvd_sub (dvd_mul_of_dvd_left ht (A.d^2-m*c^2))
    (dvd_mul_of_dvd_right hv r)) (dvd_mul_of_dvd_right ha t.g) using 1
  ring

theorem prove_claim_78 : Audit.A2785.claim_78 := by
  rintro n h C D ⟨hn,hpos,hdvd,hh,_⟩ _ hd
  have hm := (Int.ediv_pos_of_pos_of_dvd hn hpos.le hdvd).ne'
  refine ⟨scaledGroupClosed hm hh, ?_, ?_, ?_⟩
  · intro t _
    simp [mxAct,mxId]
  · intro t ht A hA
    obtain ⟨hf, _, hdisc, hmF, hmY, hxy, hcong, hval⟩ := ht
    have hs := hA.1.1
    have hmul := hA.1.2
    obtain ⟨he, hv⟩ := mxActs t A hs
    have hdisc' : mxDisc t < 0 := hdisc.trans_lt hd
    have hfirst : A.a ≠ 0 ∨ A.c ≠ 0 := by
      by_contra! hz
      simp [mxSL,hz.1,hz.2] at hs
    have hsecond : A.b ≠ 0 ∨ A.d ≠ 0 := by
      by_contra! hz
      simp [mxSL,hz.1,hz.2] at hs
    refine ⟨mxPos t hf hdisc' _ _ hfirst, mxPos t hf hdisc' _ _ hsecond, he.trans hdisc,
      ?_, ?_, ?_, preservedCongruence hm hh t A hA hmF hcong, by rw [hv,hval]⟩
    · exact dvd_add (dvd_add (dvd_mul_of_dvd_left hmF _) (dvd_mul_of_dvd_right hmul _))
        (dvd_mul_of_dvd_right (dvd_pow hmul (by decide)) _)
    · exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr hmul) _) (dvd_mul_of_dvd_right hmY _)
    · obtain ⟨u,v,huv⟩ := hxy
      refine ⟨A.a*u+A.c*v,A.b*u+A.d*v,?_⟩
      unfold mxSL at hs
      simp only [mxAct]
      linear_combination (u*t.x+v*t.y)*hs + huv
  · intro t _ A B _ _
    simp only [mxAct, mxComp, MxT.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

end Sub.S7787
