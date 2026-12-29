import Mathlib
import Audit.A3613
import Audit.A3613s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s19

open Audit.A3613 Audit.A3613s19 Finset
open scoped Classical

private theorem degreeEq {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : deg G u = G.degree u := by
  have eq : (univ.filter fun v => G.Adj u v) = G.neighborFinset u := by
    ext v
    simp
  unfold deg
  trans ∑ _ ∈ G.neighborFinset u,(1 : ℕ)
  · rw [← eq,sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases e : G.Adj u v <;> simp [e]
  · simp

private theorem regular {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    Reg G d ↔ G.IsRegularOfDegree d := by
  unfold Reg SimpleGraph.IsRegularOfDegree
  simp only [degreeEq]

private theorem countEq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : nIS G = indepSetCount G := by
  unfold nIS indepSetCount
  refine card_bij (fun f _ => univ.filter (fun u => f u = true)) ?_ ?_ ?_
  · intro f hf
    have good := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
    intro i hi j hj _ adj
    exact good i j adj (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · intro f _ g _ eq
    funext u
    have iff : f u = true ↔ g u = true := by
      have m := Finset.ext_iff.mp eq u
      simpa using m
    exact Bool.eq_iff_iff.mpr iff
  · intro a ha
    have good := (mem_filter.mp ha).2
    let f := fun i => decide (i ∈ a)
    refine ⟨f,mem_filter.mpr ⟨by simp,?_⟩,?_⟩
    · intro i j adj u v
      exact good i (of_decide_eq_true u) j (of_decide_eq_true v) adj.ne adj
    · ext i
      simp [f]

theorem solution : Audit.A3613.claim_19 ↔ Audit.A3613s19.claim_1 := by
  constructor
  · rintro ⟨K,_,p⟩
    refine ⟨K,?_⟩
    intro d N V _ _ G _ hd hn reg
    subst N
    rw [← countEq]
    exact p V G d hd ((regular G d).mpr reg)
  · rintro ⟨C,p⟩
    refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
    intro V _ G d hd reg
    rw [countEq]
    refine (p d _ V _ _ G _ hd rfl ((regular G d).mp reg)).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

end Sub.S3613s19
