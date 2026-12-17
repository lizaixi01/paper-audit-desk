import Mathlib
import Audit.A5891
import Audit.A5891s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5952

open Audit.A5891

theorem moveEval {F A K B : Type*} [Field F] [Ring A] [Algebra F A]
    [Field K] [Ring B] [Algebra K B] (e : F ≃+* K) (u : A ≃+* B)
    (hu : ∀ s x, u (s • x) = e s • u x) {n : ℕ}
    (h : ∀ (x : Fin n → A) (s : F) (c d : Equiv.Perm (Fin n) → F),
      evalPoly (s • c + d) x = s • evalPoly c x + evalPoly d x)
    (y : Fin n → B) (r : K) (p q : Equiv.Perm (Fin n) → K) :
    evalPoly (r • p + q) y = r • evalPoly p y + evalPoly q y := by
  have hz := congrArg u (h (u.symm ∘ y) (e.symm r) (e.symm ∘ p) (e.symm ∘ q))
  simpa only [evalPoly, map_add, map_sum, hu, map_list_prod, Function.comp_def,
    List.map_map, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] using hz

theorem solution : Audit.A5891.claim_12 ↔ Audit.A5891s12.claim_1 := by
  constructor
  · intro h F A _ _ _ _ n _ x a c d
    let _ : Algebra (ULift F) (ULift A) := ULift.algebra' F (ULift A)
    refine moveEval (ULift.ringEquiv : ULift F ≃+* F) (ULift.ringEquiv : ULift A ≃+* A)
      (fun _ _ => rfl) ?_ x a c d
    intro y s p q
    exact (h (s • p) q y).1.trans (congrArg (fun v => v + evalPoly q y)
      ((h p q y).2 s p y))
  · intro h F A _ _ _ n c d x
    by_cases hz : CharZero F ∧ 1 ≤ n ∧ Small.{0} F ∧ Small.{0} A
    · obtain ⟨hf,hn,sf,sa⟩ := hz
      let e : Shrink.{0} F ≃+* F := Shrink.ringEquiv F
      let _ : CharZero (Shrink.{0} F) := ⟨fun i j hij => by
        apply Nat.cast_injective (R := F)
        simpa using congrArg e hij⟩
      let _ : Algebra (Shrink.{0} F) A := Algebra.compHom A e.toRingHom
      have H := moveEval e (Shrink.ringEquiv A : Shrink.{0} A ≃+* A)
        (fun s z => map_smul (Shrink.algEquiv (Shrink.{0} F) A) s z)
        (n := n) (h _ _ n hn)
      constructor
      · simpa only [one_smul] using H x 1 c d
      · intro b p y
        simpa [evalPoly] using H y b p 0
    · constructor
      · simp only [evalPoly, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      · intro a b y
        simp only [evalPoly, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

end Sub.S5952
