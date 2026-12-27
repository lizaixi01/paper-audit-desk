import Audit.A10082
import Audit.A10082s2
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10126

open Polynomial Audit.A10082 Audit.A10082s2

lemma eqCyc (r : ℕ) (p q : Poly4) :
    cycMk r p = cycMk r q ↔ shifts r ∣ p-q :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

lemma combo (r s : ℕ) (a b l u v : Poly4) :
    u • dcMk r s a 0 + v • dcMk r s l b = dcMk r s (u*a+v*l) (v*b) := by
  change dcMk r s (u*a+v*l) (u*0+v*b) = _
  rw [mul_zero,zero_add]

lemma memDc (r s : ℕ) (a l b p q : Poly4) :
    dcMk r s p q ∈ dcSpan2 r s a 0 l b ↔ (p,q) ∈ twoGenerated r s a l b := by
  unfold dcSpan2
  rw [Submodule.mem_span_pair]
  apply exists_congr
  intro u
  apply exists_congr
  intro v
  rw [combo, eq_comm, Prod.ext_iff]
  exact and_congr (eqCyc r _ _) (eqCyc s _ _)

lemma coverDc (r s : ℕ) (w : dcRing r s) : ∃ p q : Poly4, dcMk r s p q = w := by
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective w.1
  obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective w.2
  exact ⟨p,q, Prod.ext hp hq⟩


def pullDc {r s : ℕ} (V : Submodule Poly4 (dcRing r s)) : Set (Poly4 × Poly4) :=
  {w | dcMk r s w.1 w.2 ∈ V}

lemma pullSat {r s : ℕ} (V : Submodule Poly4 (dcRing r s)) : doubleSub r s (pullDc V) := by
  refine ⟨V.zero_mem, fun u hu v hv => V.add_mem hu hv, fun u hu a => V.smul_mem a hu, ?_⟩
  intro u hu v h1 h2
  have he : dcMk r s v.1 v.2 = dcMk r s u.1 u.2 :=
    Prod.ext ((eqCyc r _ _).mpr h1) ((eqCyc s _ _).mpr h2)
  change dcMk r s v.1 v.2 ∈ V
  rw [he]
  exact hu

def pushDc {r s : ℕ} {U : Set (Poly4 × Poly4)} (hu : doubleSub r s U) :
    Submodule Poly4 (dcRing r s) where
  carrier := {z | ∃ w ∈ U, dcMk r s w.1 w.2 = z}
  zero_mem' := ⟨(0,0),hu.1,rfl⟩
  add_mem' := by
    rintro _ _ ⟨u,h1,rfl⟩ ⟨v,h2,rfl⟩
    exact ⟨u+v,hu.2.1 u h1 v h2,rfl⟩
  smul_mem' := by
    rintro a _ ⟨u,h,rfl⟩
    exact ⟨(a*u.1, a*u.2),hu.2.2.1 u h a,rfl⟩

lemma pullPush {r s : ℕ} {U : Set (Poly4 × Poly4)} (hu : doubleSub r s U) :
    pullDc (pushDc hu) = U := by
  apply Set.ext
  intro w
  constructor
  · rintro ⟨v,hv,he⟩
    have h := Prod.ext_iff.mp he.symm
    exact hu.2.2.2 v hv w ((eqCyc r _ _).mp h.1) ((eqCyc s _ _).mp h.2)
  · intro hw
    exact ⟨w,hw,rfl⟩

lemma pullTwo {r s : ℕ} (V : Submodule Poly4 (dcRing r s)) (a l b : Poly4) :
    V = dcSpan2 r s a 0 l b ↔ pullDc V = twoGenerated r s a l b := by
  constructor
  · rintro rfl
    apply Set.ext
    rintro ⟨p,q⟩
    exact memDc r s a l b p q
  · intro h
    apply Submodule.ext
    intro w
    obtain ⟨p,q,rfl⟩ := coverDc r s w
    rw [memDc]
    change (p,q) ∈ pullDc V ↔ _
    rw [h]

lemma singleZero (r s : ℕ) (x y : Poly4) : dcSpan1 r s x y = dcSpan2 r s 0 0 x y := by
  apply Submodule.ext
  intro w
  unfold dcSpan1 dcSpan2
  rw [Submodule.mem_span_pair, Submodule.mem_span_singleton]
  change (∃ a : Poly4, a • dcMk r s x y = w) ↔
    ∃ a b : Poly4, a • (0 : dcRing r s) + b • dcMk r s x y = w
  simp

lemma singleLeft (r s : ℕ) (x : Poly4) : dcSpan1 r s x 0 = dcSpan2 r s x 0 0 0 := by
  rw [singleZero]
  unfold dcSpan2
  rw [Set.pair_comm]

theorem solution : Audit.A10082.claim_2 ↔ Audit.A10082s2.claim_1 := by
  constructor
  · intro H r s _ _ hr hs U hu
    rw [← pullPush hu]
    rcases H r s hr hs (pushDc hu) with ⟨f,g,h1,h2,he⟩ |
      ⟨l,f,g,q,h1,h2,hq,hd,he⟩ | ⟨f,g,l,u,v,q,h1,h2,h3,h4,hq,hl,hd,he⟩
    · rw [singleLeft] at he
      exact Or.inl ⟨f,g,⟨h1,h2⟩,(pullTwo (pushDc hu) _ 0 0).mp he⟩
    · rw [singleZero] at he
      exact Or.inr (Or.inl ⟨l,f,g,q,⟨h1,h2⟩,hq.symm,hd,(pullTwo (pushDc hu) 0 l _).mp he⟩)
    · exact Or.inr (Or.inr ⟨f,g,l,u,v,q,⟨h1,h2⟩,⟨h3,h4⟩,hq.symm,hl,hd,
        (pullTwo (pushDc hu) _ l _).mp he⟩)
  · intro H r s hr hs V
    rcases H r s hr.pos hs.pos hr hs (pullDc V) (pullSat V) with ⟨f,g,h,he⟩ |
      ⟨l,f,g,q,h,hq,hd,he⟩ | ⟨f,g,l,u,v,q,h,h',hq,hl,hd,he⟩
    · refine Or.inl ⟨f,g,h.1,h.2,?_⟩
      rw [singleLeft]
      exact (pullTwo V _ 0 0).mpr he
    · refine Or.inr (Or.inl ⟨l,f,g,q,h.1,h.2,hq.symm,hd,?_⟩)
      rw [singleZero]
      exact (pullTwo V 0 l _).mpr he
    · exact Or.inr (Or.inr ⟨f,g,l,u,v,q,h.1,h.2,h'.1,h'.2,hq.symm,hl,hd,
        (pullTwo V _ l _).mpr he⟩)

end Sub.S10126
