import Audit.A10089
import Audit.A10089s2
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11312

open Audit.A10089 Audit.A10089s2 Polynomial
abbrev P4 := Polynomial (ZMod 4)
abbrev P2 := Polynomial (ZMod 2)
def red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
noncomputable def redP : P4 →+* P2 := Polynomial.mapRingHom red
private theorem nontriv4 : Nontrivial (ZMod 4) := ⟨0,1,by decide⟩

private lemma redOnto : Function.Surjective red := by
  exact ZMod.castHom_surjective (by decide : 2 ∣ 4)

private lemma polyOnto : Function.Surjective redP := Polynomial.map_surjective red redOnto

private lemma evenKer (b : P4) (h : redP b = 0) : ∃ t : P4, b = 2*t := by
  have m : C (2 : ZMod 4) ∣ b := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    have hz := congrArg (fun p : P2 => p.coeff j) h
    change (b.map red).coeff j = (0 : P2).coeff j at hz
    rw [coeff_map,coeff_zero] at hz
    exact (show ∀ x : ZMod 4, red x = 0 → (2:ZMod 4) ∣ x from by
      intro x
      fin_cases x
      · exact fun _ => dvd_zero _
      · exact fun e => False.elim (by revert e; decide)
      · exact fun _ => dvd_refl _
      · exact fun e => False.elim (by revert e; decide)) _ hz
  rw [map_ofNat] at m
  exact m

private lemma twice : (2:P4)*2=0 := by
  have h : (2:ZMod 4)*2=0 := by decide
  simpa only [map_mul,map_ofNat,map_zero] using congrArg (C : ZMod 4 →+* P4) h

private lemma redTwo : redP 2 = 0 := by
  rw [map_ofNat]
  have h : (2:ZMod 2)=0 := by decide
  simpa only [map_mul,map_ofNat,map_zero] using congrArg (C : ZMod 2 →+* P2) h

private lemma cpLift (A B : P4) (h : IsCoprime (redP A) (redP B)) :
    IsCoprime A B := by
  obtain ⟨u,v,h⟩ := h
  obtain ⟨a,rfl⟩ := polyOnto u
  obtain ⟨b,rfl⟩ := polyOnto v
  obtain ⟨t,he⟩ := evenKer (a*A+b*B-1) (by
    rw [map_sub,map_add,map_mul,map_mul,h,map_one,sub_self])
  refine ⟨(1-2*t)*a,(1-2*t)*b,?_⟩
  linear_combination (1-2*t)*he - t^2*twice

private lemma monic2 (p : P2) (hp : p ≠ 0) : p.Monic := by
  have h := leadingCoeff_ne_zero.mpr hp
  change p.leadingCoeff = 1
  exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ h

private lemma degreeTwice (p : P4) : (2*p).degree ≤ p.degree := by
  have h : degree (2:P4) ≤ 0 := by simpa using (degree_natCast_le (R := ZMod 4) 2)
  exact (degree_mul_le _ _).trans ((add_le_add_left h _).trans_eq (zero_add _))

private lemma liftFactor (Q : P4) (c : P2) (hc : c.Monic)
    (hQ : (redP Q).Separable) (hd : c ∣ redP Q) :
    ∃ f H : P4, f.Monic ∧ redP f = c ∧ Q = f*H ∧ IsCoprime f H := by
  let _ : Nontrivial (ZMod 4) := nontriv4
  obtain ⟨b,hb⟩ := hd
  obtain ⟨A,hA,_,ma⟩ :=
    lifts_and_degree_eq_and_monic ((mem_lifts (f:=red) c).mpr (polyOnto c)) hc
  change redP A = c at hA
  obtain ⟨B,hB⟩ := polyOnto b
  obtain ⟨u,v,cp⟩ := cpLift A B (by rw [hA,hB]; exact (hb ▸ hQ : (c*b).Separable).isCoprime)
  obtain ⟨t,ht⟩ := evenKer (Q-A*B) (by rw [map_sub,map_mul,hA,hB,hb,sub_self])
  let r := (t*v) %ₘ A
  let q := (t*v) /ₘ A
  let f := A + 2*r
  let k := t*u+B*q
  let H := B + 2*k
  have mr : (2*r).degree < A.degree := by
    refine lt_of_le_of_lt ?_ (degree_modByMonic_lt (t*v) ma)
    exact degreeTwice r
  have ef : redP f = c := by simp [f,redTwo,hA]
  have eh : redP H = b := by simp [H,redTwo,hB]
  refine ⟨f,H,ma.add_of_left mr,ef,?_,cpLift f H (by
    rw [ef,eh]; exact (hb ▸ hQ : (c*b).Separable).isCoprime)⟩
  have eq : r+A*q=t*v := modByMonic_add_div (t*v) A
  unfold f H k
  linear_combination ht - 2*t*cp - 2*B*eq - r*(t*u+B*q)*twice

private lemma kernelFact (I : Ideal P4) (A : P4)
    (hm : redP A ∈ Ideal.map redP I) : 2*A ∈ I := by
  obtain ⟨z,hz,e⟩ := (Ideal.mem_map_iff_of_surjective redP polyOnto).mp hm
  obtain ⟨t,ht⟩ := evenKer (A-z) (by rw [map_sub,e,sub_self])
  have h : 2*A = 2*z := by linear_combination 2*ht + t*twice
  rw [h]
  exact I.mul_mem_left 2 hz

private lemma splitMod (I : Ideal P4) (Q : P4) (h : Q ∈ I) (hn : redP Q ≠ 0)
    (hs : (redP Q).Separable) :
    ∃ f H : P4, f.Monic ∧ Q = f*H ∧ IsCoprime f H ∧ f ∈ I ∧
      ∀ x ∈ I, redP f ∣ redP x := by
  let J := Ideal.map redP I
  let c := Submodule.IsPrincipal.generator J
  have hc : c ∈ J := Submodule.IsPrincipal.generator_mem J
  have all (x : P4) (hx : x ∈ I) : c ∣ redP x :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp (Ideal.mem_map_of_mem _ hx)
  have cne : c ≠ 0 := fun he => hn ((zero_dvd_iff.mp (he ▸ all Q h)))
  obtain ⟨f,H,mf,ef,eq,cp⟩ := liftFactor Q c (monic2 c cne) hs (all Q h)
  have hm : redP f ∈ Ideal.map redP I := ef.symm ▸ hc
  have t2 := kernelFact I f hm
  obtain ⟨z,hz,ez⟩ := (Ideal.mem_map_iff_of_surjective redP polyOnto).mp hm
  obtain ⟨t,ht⟩ := evenKer (f-z) (by rw [map_sub,ez,sub_self])
  refine ⟨f,H,mf,eq,cp,?_,fun x hx => ef.symm ▸ all x hx⟩
  obtain ⟨u,v,hu⟩ := cp
  have recov : f = (u*t)*(2*f) + v*Q + (1-v*H)*z := by
    linear_combination -v*eq + (1-v*H)*ht - 2*t*hu
  rw [recov]
  exact I.add_mem (I.add_mem (I.mul_mem_left _ t2) (I.mul_mem_left v h))
    (I.mul_mem_left _ hz)

private def twiceIn (I : Ideal P4) : Ideal P4 where
  carrier := {x | 2*x ∈ I}
  add_mem' := by
    intro a b ha hb
    change 2*(a+b) ∈ I
    rw [mul_add]
    exact I.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro a b hb
    change 2*(a*b) ∈ I
    rw [mul_left_comm]
    exact I.mul_mem_left _ hb

private lemma describe (I : Ideal P4) (f g : P4) (hf : f ∈ I)
    (all : ∀ x ∈ I, redP f ∣ redP x)
    (all2 : ∀ x ∈ twiceIn I, redP g ∣ redP x) :
    ∀ x ∈ I, ∃ u v : P4, x = f*u+(2*g)*v := by
  intro x hx
  obtain ⟨b,hb⟩ := all x hx
  obtain ⟨u,rfl⟩ := polyOnto b
  obtain ⟨t,ht⟩ := evenKer (x-f*u) (by rw [map_sub,map_mul,hb,sub_self])
  have hm : t ∈ twiceIn I := by
    change 2*t ∈ I
    rw [← ht]
    exact I.sub_mem hx (I.mul_mem_right _ hf)
  obtain ⟨a,ha⟩ := all2 t hm
  obtain ⟨v,rfl⟩ := polyOnto a
  obtain ⟨z,hz⟩ := evenKer (t-g*v) (by rw [map_sub,map_mul,ha,sub_self])
  exact ⟨u,v,by linear_combination ht+2*hz+z*twice⟩

private lemma shiftsGood (n : ℕ) (hn : Odd n) :
    redP (shifts n) ≠ 0 ∧ (redP (shifts n)).Separable := by
  have h : ¬ 2 ∣ n := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hn
  have ht : redP (shifts n) = X^n - C (1 : ZMod 2) := by
    simp [shifts,redP]
  rw [ht]
  exact ⟨X_pow_sub_C_ne_zero (by omega) _, separable_X_pow_sub_C' 2 n 1 h one_ne_zero⟩

private lemma canonical (n : ℕ) (hn : Odd n) (I : Ideal P4) (hI : shifts n ∈ I) :
    ∃ a : P4, genFour n a ∧ a.Monic ∧ a ∈ I ∧
      ∀ x ∈ I, ∃ w : P4, shifts n ∣ x-w*a := by
  let _ : Nontrivial (ZMod 4) := nontriv4
  obtain ⟨nz,hs⟩ := shiftsGood n hn
  obtain ⟨f,H,mf,eq,cp,hf,hdiv⟩ := splitMod I (shifts n) hI nz hs
  have ff : f ∈ twiceIn I := I.mul_mem_left 2 hf
  have n0 : redP f ≠ 0 := by
    intro e
    exact nz (by rw [eq,map_mul,e,zero_mul])
  have fs := hs.of_dvd (map_dvd redP (show f ∣ shifts n from ⟨H,eq⟩))
  obtain ⟨g,B,mg,fb,_,hg,gd⟩ := splitMod (twiceIn I) f ff n0 fs
  have gdf : g ∣ f := ⟨B,fb⟩
  have fd : f ∣ shifts n := ⟨H,eq⟩
  have sp := describe I f g hf hdiv gd
  by_cases e : f.natDegree ≤ g.natDegree
  · have eg : f = g := eq_of_monic_of_dvd_of_natDegree_le mg mf gdf e
    refine ⟨f,⟨-f,-f,⟨dvd_refl _,neg_dvd.mpr fd⟩,?_⟩,mf,hf,?_⟩
    · linear_combination f*twice
    intro x hx
    obtain ⟨u,v,hx'⟩ := sp x hx
    refine ⟨u+2*v,?_⟩
    rw [hx',eg]
    rw [show g*u+2*g*v-(u+2*v)*g = 0 by ring]
    exact dvd_zero _
  have am : (f+2*g).Monic :=
    mf.add_of_left (lt_of_le_of_lt (degreeTwice g) (degree_lt_degree (lt_of_not_ge e)))
  refine ⟨f+2*g,⟨f,g,⟨gdf,fd⟩,rfl⟩,am,I.add_mem hf hg,?_⟩
  obtain ⟨u,v,hu⟩ := cp
  let q := 2*g*u+v*H
  have hq : q*(f+2*g) = 2*g + v*(shifts n) := by
    unfold q
    linear_combination 2*g*hu - v*eq + g^2*u*twice
  intro x hx
  obtain ⟨b,c,hc⟩ := sp x hx
  refine ⟨b+(c-b)*q,-(c-b)*v,?_⟩
  linear_combination hc - (c-b)*hq

private lemma mkAdd (n : ℕ) (a b : P4) :
    cycMk n (a+b) = cycMk n a + cycMk n b := map_add _ _ _
private lemma mkSub (n : ℕ) (a b : P4) :
    cycMk n (a-b) = cycMk n a - cycMk n b := map_sub _ _ _
private lemma mkZero (n : ℕ) : cycMk n 0 = 0 := map_zero _
private lemma mkMul (n : ℕ) (a b : P4) :
    cycMk n (a*b) = a • cycMk n b := by
  unfold cycMk
  rw [map_mul]
  rfl
private lemma mkEq (n : ℕ) (a b : P4) :
    cycMk n a = cycMk n b ↔ shifts n ∣ a-b := by
  unfold cycMk
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
  rfl
private lemma mkShift (n : ℕ) : cycMk n (shifts n) = 0 := by
  rw [← mkZero n,mkEq,sub_zero]

private def leftPart {r s : ℕ} (D : Submodule P4 (dcRing r s)) : Ideal P4 where
  carrier := {p | (cycMk r p,0) ∈ D}
  add_mem' := by
    intro a b ha hb
    change (cycMk r (a+b),0) ∈ D
    rw [mkAdd]
    simpa only [Prod.mk_add_mk,add_zero] using
      D.add_mem (show (cycMk r a,0) ∈ D from ha) (show (cycMk r b,0) ∈ D from hb)
  zero_mem' := by
    change (cycMk r 0,0) ∈ D
    rw [mkZero]
    exact D.zero_mem
  smul_mem' := by
    intro a b hb
    change (cycMk r (a*b),0) ∈ D
    rw [mkMul]
    simpa only [Prod.smul_mk,smul_zero] using D.smul_mem a (show (cycMk r b,0) ∈ D from hb)

private def projection {r s : ℕ} (D : Submodule P4 (dcRing r s)) : Ideal P4 where
  carrier := {p | ∃ l, dcMk r s l p ∈ D}
  add_mem' := by
    rintro a b ⟨l,hl⟩ ⟨k,hk⟩
    refine ⟨l+k,?_⟩
    unfold dcMk
    rw [mkAdd,mkAdd]
    exact D.add_mem hl hk
  zero_mem' := by
    refine ⟨0,?_⟩
    unfold dcMk
    rw [mkZero,mkZero]
    exact D.zero_mem
  smul_mem' := by
    rintro a b ⟨l,hl⟩
    refine ⟨a*l,?_⟩
    change (cycMk r (a*l),cycMk s (a*b)) ∈ D
    rw [mkMul,mkMul]
    exact D.smul_mem a hl

private lemma spanPair (r s : ℕ) (a l b p q : P4) :
    dcMk r s p q ∈ dcSpan2 r s a 0 l b ↔ (p,q) ∈ twoGenerated r s a l b := by
  unfold dcSpan2
  rw [Submodule.mem_span_pair]
  change _ ↔ ∃ u v : P4, shifts r ∣ p-(u*a+v*l) ∧ shifts s ∣ q-v*b
  apply exists_congr
  intro u
  apply exists_congr
  intro v
  rw [← mkEq,← mkEq,mkAdd,mkMul,mkMul,mkMul]
  simp only [dcMk,mkZero,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,zero_add]
  exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩

private lemma normalize {r s : ℕ} (hr : Odd r) (hs : Odd s) (D : Submodule P4 (dcRing r s)) :
    ∃ a l b : P4, genFour r a ∧ genFour s b ∧ a.Monic ∧ b.Monic ∧
      D = dcSpan2 r s a 0 l b ∧ ∀ x ∈ leftPart D, ∃ w : P4, shifts r ∣ x-w*a := by
  have rl : shifts r ∈ leftPart D := by
    change (cycMk r (shifts r),0) ∈ D
    rw [mkShift]
    exact D.zero_mem
  have sr : shifts s ∈ projection D := by
    refine ⟨0,?_⟩
    unfold dcMk
    rw [mkZero,mkShift]
    exact D.zero_mem
  obtain ⟨a,ga,ma,ha,da⟩ := canonical r hr (leftPart D) rl
  obtain ⟨b,gb,mb,⟨l,hl⟩,db⟩ := canonical s hs (projection D) sr
  refine ⟨a,l,b,ga,gb,ma,mb,le_antisymm ?_ ?_,da⟩
  · rintro ⟨p,q⟩ h
    obtain ⟨x,rfl⟩ : ∃ x, cycMk r x = p := Ideal.Quotient.mk_surjective p
    obtain ⟨y,rfl⟩ : ∃ y, cycMk s y = q := Ideal.Quotient.mk_surjective q
    obtain ⟨v,hv⟩ := db y ⟨x,h⟩
    have hm : x - v*l ∈ leftPart D := by
      change (cycMk r (x-v*l),0) ∈ D
      rw [mkSub,mkMul]
      have eq := (mkEq _ _ _).mpr hv
      rw [mkMul] at eq
      have z := D.sub_mem h (D.smul_mem v hl)
      change (cycMk r x - v • cycMk r l,cycMk s y - v • cycMk s b) ∈ D at z
      rwa [eq,sub_self] at z
    obtain ⟨u,hu⟩ := da _ hm
    apply (spanPair r s a l b x y).mpr
    refine ⟨u,v,?_,hv⟩
    rwa [show x - (u*a+v*l) = x - v*l - u*a by ring]
  · apply Submodule.span_le.mpr
    intro z hz
    rcases hz with rfl | hz
    · change (cycMk r a,cycMk s 0) ∈ D
      rw [mkZero]
      exact ha
    · rw [Set.mem_singleton_iff] at hz
      exact hz.symm ▸ hl

private lemma dualForm (r s : ℕ) (a l b ah lh bh : P4) :
    isDualPolyCode r s (dcSpan2 r s a 0 l b) (dcSpan2 r s ah 0 lh bh) ↔
      dualGen r s a l b ah lh bh := by
  have pt (x : Fin r → ZMod 4) (y : Fin s → ZMod 4) :
      (x,y) ∈ polyToVecCode r s (dcSpan2 r s ah 0 lh bh) ↔
        (toPoly4 x,toPoly4 y) ∈ twoGenerated r s ah lh bh :=
    spanPair r s ah lh bh (toPoly4 x) (toPoly4 y)
  have dt (x : Fin r → ZMod 4) (y : Fin s → ZMod 4) :
      (x,y) ∈ dcDual (polyToVecCode r s (dcSpan2 r s a 0 l b)) ↔
        ∀ (u : Fin r → ZMod 4) (v : Fin s → ZMod 4),
          (toPoly4 u,toPoly4 v) ∈ twoGenerated r s a l b →
          (∑ i, u i*x i) + (∑ j, v j*y j) = 0 := by
    constructor
    · intro h u v hmem
      exact h (u,v) ((spanPair r s a l b _ _).mpr hmem)
    · rintro h ⟨u,v⟩ hmem
      exact h u v ((spanPair r s a l b _ _).mp hmem)
  constructor
  · intro e x y
    unfold isDualPolyCode at e
    rw [← pt,e]
    exact dt x y
  · intro h
    apply Submodule.ext
    rintro ⟨x,y⟩
    rw [pt,dt]
    exact h x y

private lemma reciprocal (p : P4) : p.reverse = polyRecip p := by
  rw [as_sum_range_C_mul_X_pow' p.reverse (Nat.lt_succ_of_le (reverse_natDegree_le p))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_reverse,revAt_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem solution : Audit.A10089.claim_2 ↔ Audit.A10089s2.claim_1 := by
  constructor
  · intro h r s _ _ hr hs a l b ah lh bh _ _ ma mb D
    rw [reciprocal]
    exact h r s hr hs a l b ah lh bh ma mb ((dualForm r s _ _ _ _ _ _).mpr D)
  · intro h r s hr hs a l b ah lh bh _ _ D
    have hp : 0 < r := by obtain ⟨t,ht⟩ := hr;omega
    have hq : 0 < s := by obtain ⟨t,ht⟩ := hs;omega
    obtain ⟨A,L,B,ga,gb,ma,mb,eq,da⟩ := normalize hr hs (dcSpan2 r s a 0 l b)
    have hmem : a ∈ leftPart (dcSpan2 r s a 0 l b) := by
      have he : dcMk r s a 0 ∈ dcSpan2 r s a 0 l b :=
        Submodule.subset_span (Set.mem_insert _ _)
      unfold dcMk at he
      rw [mkZero] at he
      exact he
    obtain ⟨w,t,ht⟩ := da a hmem
    rw [eq] at D
    obtain ⟨v,hv⟩ := h r s hp hq hr hs A L B ah lh bh ga gb ma mb
      ((dualForm r s _ _ _ _ _ _).mp D)
    rw [reciprocal] at hv
    refine ⟨w*v + t*polyRecip lh,?_⟩
    change polyRecip lh*a = _ * shifts r
    linear_combination polyRecip lh * ht + w * hv

end Sub.S11312
