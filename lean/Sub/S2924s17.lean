import Mathlib
import Audit.A2924
import Audit.A2924s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2924s17

open Audit.A2924
open Audit.A2924s17

private theorem rename {n : ℕ} {C : Type} (S : Fin n × Fin n → C)
    (T : Finset (Fin n × Fin n))
    (hr : Set.InjOn Prod.fst (T : Set (Fin n × Fin n))) :
    ∃ g : Fin n → Fin n → Fin n, ∀ x ∈ T, ∀ y ∈ T,
      g x.1 x.2 = g y.1 y.2 ↔ S x = S y := by
  classical
  let used := fun a => ∃ p ∈ T, S p = a
  let code := fun (a : C) (h : used a) => (Classical.choose h).1
  let g := fun i j => if h : used (S (i,j)) then code _ h else i
  refine ⟨g, fun x hx y hy => ?_⟩
  have h1 : used (S x) := ⟨x,hx,rfl⟩
  have h2 : used (S y) := ⟨y,hy,rfl⟩
  change (if h : used (S x) then code _ h else x.1) =
    (if h : used (S y) then code _ h else y.1) ↔ _
  rw [dif_pos h1,dif_pos h2]
  constructor
  · intro e
    obtain ⟨mx,ex⟩ := Classical.choose_spec h1
    obtain ⟨my,ey⟩ := Classical.choose_spec h2
    exact ex.symm.trans ((congrArg S (hr mx my e)).trans ey)
  · intro e
    exact congrArg (fun a : {v // used v} => code a.1 a.2)
      (show (⟨S x,h1⟩ : {v // used v}) = ⟨S y,h2⟩ from Subtype.ext e)

private theorem relate {n : ℕ} {C : Type} (S : Fin n × Fin n → C)
    (T : Finset (Fin n × Fin n)) (g : Fin n → Fin n → Fin n)
    (eqv : ∀ x ∈ T, ∀ y ∈ T, g x.1 x.2 = g y.1 y.2 ↔ S x = S y) :
    (grTrans S T ↔ IsTransversal g T) ∧ (grMatch S T ↔ IsRainbowMatching g T) := by
  constructor
  · constructor
    · rintro ⟨a,b,c⟩
      exact ⟨fun _ hx _ hy h => a hx hy h, fun _ hx _ hy h => b hx hy h,
        fun x hx y hy e => c hx hy ((eqv x hx y hy).mp e)⟩
    · rintro ⟨a,b,c⟩
      refine ⟨?_,?_,?_⟩
      · intro x hx y hy e
        exact a x hx y hy e
      · intro x hx y hy e
        exact b x hx y hy e
      · intro x hx y hy e
        exact c x hx y hy ((eqv x hx y hy).mpr e)
  · constructor
    · intro h
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro x hx y hy e
        by_contra ne
        exact (h x hx y hy ne).1 e
      · intro x hx y hy e
        by_contra ne
        exact (h x hx y hy ne).2.1 e
      · intro x hx y hy e
        by_contra ne
        exact (h x hx y hy ne).2.2 ((eqv x hx y hy).mp e)
    · rintro ⟨⟨a,b⟩,c⟩ x hx y hy ne
      exact ⟨fun e => ne (a x hx y hy e), fun e => ne (b x hx y hy e),
        fun e => ne (c x hx y hy ((eqv x hx y hy).mpr e))⟩

theorem solution : Audit.A2924.claim_17 ↔ Audit.A2924s17.claim_1 := by
  constructor
  · intro h n g T
    let S := fun x : Fin n × Fin n => g x.1 x.2
    obtain ⟨a,b⟩ := relate S T g (fun _ _ _ _ => Iff.rfl)
    exact a.symm.trans ((h n (Fin n) S T).trans b)
  · intro h n C S T
    by_cases hr : Set.InjOn Prod.fst (T : Set (Fin n × Fin n))
    · obtain ⟨g,hg⟩ := rename S T hr
      obtain ⟨a,b⟩ := relate S T g hg
      exact a.trans ((h n g T).trans b.symm)
    · constructor
      · intro tr
        exact (hr tr.1).elim
      · intro mt
        exfalso
        apply hr
        intro x hx y hy e
        by_contra ne
        exact (mt x hx y hy ne).1 e

end Sub.S2924s17
