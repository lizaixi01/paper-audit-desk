import Audit.A10082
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
namespace Sub.S11315

open Audit.A10082 Polynomial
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
private lemma monic2 (p : P2) (hp : p ≠ 0) : p.Monic := by
  have h := leadingCoeff_ne_zero.mpr hp
  change p.leadingCoeff = 1
  exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ h
private lemma degreeTwice (p : P4) : (2*p).degree ≤ p.degree := by
  have h : degree (2:P4) ≤ 0 := by simpa using (degree_natCast_le (R := ZMod 4) 2)
  exact (degree_mul_le _ _).trans ((add_le_add_left h _).trans_eq (zero_add _))



private lemma remainder (F l : P4) (hf : redP F ≠ 0) :
    ∃ r q : P4, l = r+q*F ∧ r.degree < F.degree := by
  let _ : Nontrivial (ZMod 4) := nontriv4
  obtain ⟨A,hA,ed,ma⟩ :=
    lifts_and_degree_eq_and_monic ((mem_lifts (f:=red) (redP F)).mpr (polyOnto _))
      (monic2 _ hf)
  change redP A = redP F at hA
  have le : degree A ≤ degree F := by
    rw [ed]
    exact degree_map_le
  obtain ⟨t,ht⟩ := evenKer (F-A) (by rw [map_sub,hA,sub_self])
  let u := l /ₘ A
  let v := (t*u) /ₘ A
  let r := l %ₘ A
  let s := (t*u) %ₘ A
  have x : r+A*u=l := modByMonic_add_div l A
  have y : s+A*v=t*u := modByMonic_add_div (t*u) A
  refine ⟨r-2*s,u-2*v,?_,?_⟩
  · linear_combination -x+2*y-(u-2*v)*ht+v*t*twice
  · exact lt_of_lt_of_le ((degree_sub_le _ _).trans_lt
      (max_lt (degree_modByMonic_lt l ma)
        (lt_of_le_of_lt (degreeTwice s) (degree_modByMonic_lt (t*u) ma)))) le

private lemma contains {r s : ℕ} (F B l u q : P4) (eq : l = u+q*F) :
    dcSpan2 r s F 0 l B ≤ dcSpan2 r s F 0 u B := by
  refine Submodule.span_le.mpr ?_
  intro w hw
  rcases hw with rfl | hw
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff] at hw
    subst w
    apply Submodule.mem_span_pair.mpr
    refine ⟨q,1,?_⟩
    rw [one_smul]
    have mul : q • cycMk r F = cycMk r (q*F) := by
      unfold cycMk
      rw [map_mul]
      rfl
    apply Prod.ext
    · change q • cycMk r F + cycMk r u = cycMk r l
      rw [mul,eq,show cycMk r (u+q*F) = _ from map_add _ u (q*F)]
      exact add_comm _ _
    · change q • cycMk s 0 + cycMk s B = cycMk s B
      rw [show cycMk s 0 = 0 from map_zero _,smul_zero,zero_add]

theorem solution : Audit.A10082.claim_1 := by
  intro r s hr _ f g l p q _ hd _ _
  have ne : redP (X^r-1) ≠ 0 := by
    have hp : 0 < r := by obtain ⟨k,hk⟩ := hr;omega
    rw [show redP (X^r-1) = X^r-C (1 : ZMod 2) by simp [redP]]
    exact X_pow_sub_C_ne_zero hp _
  have hf : redP (f+2*g) ≠ 0 := by
    rw [map_add,map_mul,redTwo,zero_mul,add_zero]
    intro z
    exact ne (zero_dvd_iff.mp (z ▸ map_dvd redP hd))
  obtain ⟨u,v,hv,hu⟩ := remainder (f+2*g) l hf
  exact ⟨u,le_antisymm (contains _ _ _ _ v hv)
    (contains _ _ _ _ (-v) (by rw [hv];ring)),hu⟩

end Sub.S11315
