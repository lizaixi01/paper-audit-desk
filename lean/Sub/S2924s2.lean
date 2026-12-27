import Mathlib
import Audit.A2924
import Audit.A2924s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2924s2

open Audit.A2924
open Audit.A2924s2

private theorem trans {n : ℕ} (f : Fin n × Fin n → Fin n) (T : Finset (Fin n × Fin n)) :
    stTrans f T ↔ IsTransversal n (fun i j => f (i,j)) T := by
  constructor
  · rintro ⟨r,c,s⟩ x hx y hy h
    exact ⟨fun e => h (r hx hy e), fun e => h (c hx hy e), fun e => h (s hx hy e)⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy e
      by_contra hne
      exact (h x hx y hy hne).1 e
    · intro x hx y hy e
      by_contra hne
      exact (h x hx y hy hne).2.1 e
    · intro x hx y hy e
      by_contra hne
      exact (h x hx y hy hne).2.2 e

theorem solution : Audit.A2924.claim_2 ↔ Audit.A2924s2.claim_1 := by
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨f,hf,ht⟩ := h n hn
    exact ⟨fun i j => f (i,j), hf, fun T hT => ht T ((trans f T).mpr hT)⟩
  · rintro ⟨N,h⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨A,hA,ht⟩ := h n hn
    let f : Fin n × Fin n → Fin n := fun p => A p.1 p.2
    exact ⟨f, hA, fun T hT => ht T ((trans f T).mp hT)⟩

end Sub.S2924s2
