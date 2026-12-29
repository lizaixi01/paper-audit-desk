import Mathlib
import Audit.A3613
import Audit.A3613s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s14

open Audit.A3613 Audit.A3613s14 Finset
open scoped Classical

private theorem polyEq {V : Type} [Fintype V] (G : SimpleGraph V) (z : ℝ) :
    poly G z = indepPoly z G := by
  unfold poly indepPoly indepSetsFinset
  rw [← sum_filter]
  refine sum_bij (fun f _ => univ.filter (fun v => f v = true)) ?_ ?_ ?_ ?_
  · intro f hf
    have good := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro i hi j hj _ adj
    exact good i j adj (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · intro f _ g _ eq
    funext u
    apply Bool.eq_iff_iff.mpr
    simpa using Finset.ext_iff.mp eq u
  · intro a ha
    have good := (mem_filter.mp ha).2
    let f := fun i => decide (i ∈ a)
    refine ⟨f,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro i j adj u v
      exact good i (of_decide_eq_true u) j (of_decide_eq_true v) adj.ne adj
    · ext i
      simp [f]
  · intro f _
    apply congrArg (fun m : ℕ => z ^ m)
    unfold wtN
    rw [card_filter]
    apply sum_congr rfl
    intro v _
    cases f v <;> simp

private noncomputable def formal {V : Type} [Fintype V] (G : SimpleGraph V) :
    Polynomial ℝ := ∑ I ∈ indepSetsFinset G, Polynomial.X ^ I.card

private theorem evalFormal {V : Type} [Fintype V] (G : SimpleGraph V) (z : ℝ) :
    Polynomial.eval z (formal G) = indepPoly z G := by
  simp [formal,indepPoly,Polynomial.eval_finsetSum]

theorem solution : Audit.A3613.claim_14 ↔ Audit.A3613s14.claim_1 := by
  constructor
  · intro p V _ G z _ t
    rw [← polyEq,← polyEq]
    exact p V G t z
  · intro p V _ G t z
    have eq : formal (copies t G) = formal G ^ t := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.Ici_infinite (0 : ℝ)).mono
      intro a ha
      simp only [Set.mem_setOf_eq,Polynomial.eval_pow,evalFormal]
      exact p V G a ha t
    rw [polyEq,polyEq,← evalFormal,← evalFormal,eq,Polynomial.eval_pow]

end Sub.S3613s14
