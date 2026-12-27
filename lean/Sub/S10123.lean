import Audit.A10082
import Audit.A10082s1
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10123

open Polynomial Audit.A10082 Audit.A10082s1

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

lemma changeDc (r s : ℕ) (a l l' b : Poly4) :
    dcSpan2 r s a 0 l b = dcSpan2 r s a 0 l' b ↔
      twoGenerated r s a l' b = twoGenerated r s a l b := by
  constructor
  · intro h
    apply Set.ext
    rintro ⟨p,q⟩
    rw [← memDc, ← memDc, h]
  · intro h
    apply Submodule.ext
    intro w
    obtain ⟨p,q,rfl⟩ := coverDc r s w
    rw [memDc,memDc,h]

theorem solution : Audit.A10082.claim_1 ↔ Audit.A10082s1.claim_1 := by
  constructor
  · intro H r s _ _ hr hs f g u v l h1 h2
    obtain ⟨k,hk,hd⟩ := H r s hr hs f g l u v h1.1 h1.2 h2.1 h2.2
    exact ⟨k,hd,(changeDc r s _ l k _).mp hk⟩
  · intro H r s hr hs f g l u v h1 h2 h3 h4
    obtain ⟨k,hd,hk⟩ := H r s hr.pos hs.pos hr hs f g u v l ⟨h1,h2⟩ ⟨h3,h4⟩
    exact ⟨k,(changeDc r s _ l k _).mpr hk,hd⟩

end Sub.S10123
