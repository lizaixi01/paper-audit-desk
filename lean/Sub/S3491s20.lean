import Mathlib
import Audit.A3491
import Audit.A3491s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s20

open Audit.A3491s20 Polynomial

private lemma degrees {F : Type} [Field F] (n : ℕ) (f : Polynomial F) :
    f ∈ polyDegLt F n ↔ f = 0 ∨ f.natDegree < n := by
  change f.degree < (n : WithBot ℕ) ↔ _
  by_cases e : f = 0
  · simp [e]
  · rw [degree_eq_natDegree e]
    simp [e]

private lemma triples {F : Type} [Field F] (c₁ c₂ c₃ : Polynomial F) (A : Finset (Polynomial F)) :
    ¬hasNontrivialSolution c₁ c₂ c₃ A ↔
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      c₁*x + c₂*y + c₃*z = 0 → x = y ∧ y = z) := by
  classical
  constructor
  · intro h x hx y hy z hz he
    by_contra bad
    exact h ⟨x,hx,y,hy,z,hz,he,bad⟩
  · rintro h ⟨x,hx,y,hy,z,hz,e,bad⟩
    exact bad (h x hx y hy z hz e)

theorem solution : Audit.A3491.claim_20 ↔ Audit.A3491s20.claim_1 := by
  constructor
  · intro h q F _ _ hq a b c ha hb hc hsum
    subst q
    obtain ⟨C,N,hC,_,bound⟩ := h F a b c ha hb hc hsum
    refine ⟨C,hC,N,?_⟩
    intro n hn A hd ht
    rw [← mul_assoc]
    exact bound n hn A (fun x hx => (degrees n x).mp (hd x hx)) ((triples _ _ _ _).mp ht)
  · intro h F _ _ a b c ha hb hc hsum
    obtain ⟨C,hC,N,bound⟩ := h (Fintype.card F) F rfl a b c ha hb hc hsum
    refine ⟨C,max 2 N,hC,le_max_left _ _,?_⟩
    intro n hn A hd ht
    rw [mul_assoc]
    exact bound n ((le_max_right _ _).trans hn) A (fun x hx => (degrees n x).mpr (hd x hx))
      ((triples _ _ _ _).mpr ht)

end Sub.S3491s20
