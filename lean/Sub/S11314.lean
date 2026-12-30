import Audit.A10082
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11314

open Polynomial Audit.A10082
abbrev Z4 := ZMod 4
abbrev P := Polynomial Z4
noncomputable def atOne : P →+* Z4 := evalRingHom (1:Z4)
noncomputable def atNeg : P →+* Z4 := evalRingHom (-1:Z4)
private lemma fourzero : (2:Z4)*2 = 0 := by decide

private lemma parity (p : P) : 2 * atNeg p = 2 * atOne p := by
  have d : X - C (1:Z4) ∣ p-C (atOne p) := by
    apply dvd_iff_isRoot.mpr
    rw [IsRoot.def,eval_sub,eval_C]
    exact sub_self _
  obtain ⟨u,hu⟩ := d
  have z := congrArg atNeg hu
  rw [map_sub,map_mul,map_sub,show atNeg X = 2+1 by
    change eval (-1 : Z4) X = _
    rw [eval_X]
    decide,show atNeg (C 1) = 1 from eval_C,show atNeg (C (atOne p)) = atOne p from eval_C] at z
  linear_combination 2*z + atNeg u * fourzero

private lemma eval_of_eq {a b : P} (h : cycMk 1 a = cycMk 1 b) : atOne a = atOne b := by
  unfold cycMk at h
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,pow_one,
    ← show C (1:Z4) = 1 from map_one _,dvd_iff_isRoot,IsRoot.def,eval_sub] at h
  exact sub_eq_zero.mp h

private lemma scalar (c a : P) : cycMk 1 (c*a) = c • cycMk 1 a := by
  unfold cycMk
  rw [map_mul]
  rfl

private lemma value (a l b x y : P)
    (h : dcMk 1 1 x y ∈ dcSpan2 1 1 a 0 l b) :
    ∃ u v : Z4, u*atOne a+v*atOne l = atOne x ∧ v*atOne b = atOne y := by
  obtain ⟨u,v,h⟩ := Submodule.mem_span_pair.mp h
  have e : cycMk 1 (u*a+v*l) = cycMk 1 x := by
    rw [show cycMk 1 (u*a+v*l) = cycMk 1 (u*a)+cycMk 1 (v*l) from
      map_add _ _ _,scalar,scalar]
    exact congrArg Prod.fst h
  have f : cycMk 1 (v*b) = cycMk 1 y := by
    have hi := congrArg Prod.snd h
    change u • cycMk 1 0 + v • cycMk 1 b = cycMk 1 y at hi
    rw [show cycMk 1 0 = 0 from map_zero _,smul_zero,zero_add] at hi
    rw [scalar]
    exact hi
  refine ⟨atOne u,atOne v,?_,?_⟩
  · simpa only [map_add,map_mul] using eval_of_eq e
  · simpa only [map_mul] using eval_of_eq f

private lemma single (l b : P) : dcSpan1 1 1 l b = dcSpan2 1 1 0 0 l b := by
  have h : dcMk 1 1 0 0 = 0 :=
    Prod.ext (map_zero (Ideal.Quotient.mk _)) (map_zero (Ideal.Quotient.mk _))
  unfold dcSpan1 dcSpan2
  rw [h,Submodule.span_insert_zero]

noncomputable def sameParity := dcSpan2 1 1 2 0 1 1

private lemma constraints (a l b : P) (h : sameParity = dcSpan2 1 1 a 0 l b) :
    atOne a = 2 ∧ 2 * atOne l = 2 := by
  have h₁ : dcMk 1 1 1 1 ∈ dcSpan2 1 1 a 0 l b := by
    rw [← h]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have h₂ : dcMk 1 1 2 0 ∈ dcSpan2 1 1 a 0 l b := by
    rw [← h]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have h₀ : dcMk 1 1 a 0 ∈ sameParity := by
    rw [h]
    exact Submodule.subset_span (Set.mem_insert _ _)
  obtain ⟨u,v,sx,sy⟩ := value a l b 1 1 h₁
  obtain ⟨w,z,tx,ty⟩ := value a l b 2 0 h₂
  obtain ⟨i,j,rx,ry⟩ := value 2 1 1 a 0 h₀
  simp only [map_one,map_zero,map_ofNat,mul_one] at sx sy tx ty rx ry
  have e : 2*atOne a = 0 := by linear_combination 2*ry+i*fourzero-2*rx
  have zz : z = 0 := by linear_combination v*ty-z*sy
  have an : atOne a ≠ 0 := by
    intro az
    rw [az,zz,mul_zero,zero_mul,add_zero] at tx
    exact (show (0:Z4) ≠ 2 by decide) tx
  refine ⟨(by exact (show ∀ a : Z4, 2*a = 0 → a ≠ 0 → a = 2 by decide) _ e an),?_⟩
  have t : v*(2*atOne l) = 2 := by linear_combination 2*sx-u*e
  exact (show ∀ v l : Z4, v*(2*l) = 2 → 2*l = 2 by decide) _ _ t

private lemma oneX : atOne (X^1-1) = 0 := by
  rw [pow_one,map_sub,map_one,show atOne X = 1 from eval_X,sub_self]

private lemma negX : atNeg (X^1-1) = 2 := by
  rw [pow_one,map_sub,map_one,show atNeg X = -1 from eval_X]
  decide

private lemma shiftedZero (f g : P) (hd : f ∣ X^1-1)
    (ha : atOne (f+2*g) = 2) : atNeg (f+2*g) = 0 := by
  obtain ⟨u,hu⟩ := hd
  have pn := negX
  have po := oneX
  rw [hu,map_mul] at pn po
  rw [map_add,map_mul,map_ofNat] at ha ⊢
  have e : 2 * atNeg f = 0 := by
    rw [parity]
    linear_combination 2*ha + (1-atOne g)*fourzero
  have fn : atNeg f = 2 := (show ∀ a b : Z4, 2*a = 0 → a*b = 2 → a = 2 by decide) _ _ e pn
  rw [fn] at pn
  have e' : 2*atOne u = 2 := (parity u).symm.trans pn
  have fo : atOne f = 0 :=
    (show ∀ a b : Z4, 2*b = 2 → a*b = 0 → a = 0 by decide) _ _ e' po
  rw [fn,parity,show 2*atOne g = 2 by simpa only [fo,zero_add] using ha]
  decide

private lemma noSingle (l b : P) (h : sameParity = dcSpan1 1 1 l b) : False := by
  rw [single] at h
  have ha := (constraints _ _ _ h).1
  rw [map_zero] at ha
  exact (show (0:Z4) ≠ 2 by decide) ha

theorem solution : ¬ Audit.A10082.claim_2 := by
  intro hall
  rcases hall 1 1 odd_one odd_one sameParity with
    ⟨f,g,_,_,h⟩ | ⟨l,f,g,q,_,_,_,_,h⟩ | ⟨f,g,l,F,G,q,_,hf,_,_,hQ,_,hd,h⟩
  · exact noSingle _ _ h
  · exact noSingle _ _ h
  · obtain ⟨ha,hl⟩ := constraints _ _ _ h
    have hz := shiftedZero f g hf ha
    obtain ⟨u,hu⟩ := hd
    have hbad : (2:Z4) = 0 := by
      calc
        2 = 2*atNeg l := (parity l |>.trans hl).symm
        _ = atNeg (G*q*l) := by rw [hQ,map_mul,negX]
        _ = 0 := by rw [mul_assoc,hu,map_mul,map_mul,hz,zero_mul,mul_zero]
    exact (show (2:Z4) ≠ 0 by decide) hbad

end Sub.S11314
