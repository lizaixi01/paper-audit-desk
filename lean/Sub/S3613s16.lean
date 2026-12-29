import Mathlib
import Audit.A3613
import Audit.A3613s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s16

open Audit.A3613 Audit.A3613s16 Finset
open scoped Classical

private theorem polyEq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℝ) :
    poly G z = indepPoly0909 z G := by
  unfold poly indepPoly0909
  rw [← sum_filter]
  refine sum_bij (fun f _ => univ.filter (fun v => f v = true)) ?_ ?_ ?_ ?_
  · intro f hf
    have good := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
    intro i hi j hj adj
    exact good i j adj (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · intro f _ g _ eq
    funext u
    apply Bool.eq_iff_iff.mpr
    simpa using Finset.ext_iff.mp eq u
  · intro a ha
    have good := (mem_filter.mp ha).2
    let f := fun i => decide (i ∈ a)
    refine ⟨f,mem_filter.mpr ⟨by simp,?_⟩,?_⟩
    · intro i j adj u v
      exact good i (of_decide_eq_true u) j (of_decide_eq_true v) adj
    · ext i
      simp [f]
  · intro f _
    apply congrArg (fun m : ℕ => z ^ m)
    unfold wtN
    rw [card_filter]
    apply sum_congr rfl
    intro v _
    cases f v <;> simp


private theorem regEq {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    Reg G d ↔ ∀ v, (univ.filter fun w => G.Adj v w).card = d := by
  unfold Reg deg
  apply forall_congr'
  intro i
  rw [card_filter]
  apply iff_of_eq
  apply congrArg (fun n : ℕ => n = d)
  apply sum_congr rfl
  intro j _
  by_cases h : G.Adj i j <;> simp [h]

private theorem complete (d : ℕ) : completeB d = completeBipartite0909 d := by
  ext a b
  cases a <;> cases b <;> simp [completeB,crossG,completeBipartite0909,isLeft0909]

theorem solution : Audit.A3613.claim_16 ↔ Audit.A3613s16.claim_1 := by
  constructor
  · intro h V _ _ G _ d hd r c z hz cmp
    have reg := (regEq G d).mpr r
    have m := bip_even hd reg c
    rw [← polyEq,← polyEq,← complete] at cmp
    have p := h V G c d hd reg z hz _ m cmp
    rw [complete_poly,polyEq] at p
    exact p
  · intro h V _ G c d hd reg z hz m em cmp
    have p := h G d hd ((regEq G d).mp reg) c z hz
    have div : Fintype.card V / 2 = m := by omega
    rw [← polyEq,← polyEq,← polyEq,← complete,div] at p
    rw [complete_poly]
    exact p cmp

end Sub.S3613s16
