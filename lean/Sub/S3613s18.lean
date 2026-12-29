import Mathlib
import Audit.A3613
import Audit.A3613s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s18

open Audit.A3613 Audit.A3613s18 Finset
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


private theorem regOnly {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    Reg G d ↔ ∀ v, Nat.card (G.neighborSet v) = d := by
  rw [regular]
  unfold SimpleGraph.IsRegularOfDegree
  simp only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree]

private theorem convertSets {V : Type} [Fintype V] (G : SimpleGraph V) :
    nIS G = indepSetsCard V G := by
  let e : {f : V → Bool // Stable G f} ≃
      {s : Set V // ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b} :=
    { toFun := fun f => ⟨{u | f.val u = true},fun a ha b hb _ adj => f.property a b adj ha hb⟩
      invFun := fun s => ⟨fun u => decide (u ∈ s.val),
        fun i j h u v => s.property i (of_decide_eq_true u) j (of_decide_eq_true v) h.ne h⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext u
        simp only [Set.mem_setOf_eq]
        simp
      right_inv := by
        intro s
        apply Subtype.ext
        ext v
        simp }
  unfold indepSetsCard nIS
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem boundAll {V : Type} [Fintype V] (G : SimpleGraph V) :
    (nIS G : ℝ) ≤ (2 : ℝ) ^ (Fintype.card V : ℝ) := by
  have h : nIS G ≤ 2 ^ Fintype.card V := by
    simpa [nIS,Fintype.card_fun] using
      (card_le_univ (univ.filter (Stable G)))
  rw [Real.rpow_natCast]
  exact_mod_cast h

theorem solution : Audit.A3613.claim_18 ↔ Audit.A3613s18.claim_1 := by
  have q : (-0.1 : ℝ) = -1/10 := by norm_num
  constructor
  · rintro ⟨K,hk,a⟩
    refine ⟨K,1,hk.le,by decide,?_⟩
    intro V _ G N d hn reg hd
    rw [Nat.card_eq_fintype_card] at hn
    rw [← hn,q,← convertSets]
    exact a V G d hd ((regOnly G d).mpr reg)
  · rintro ⟨C,r,hc,hr,a⟩
    let K := C + r
    have lt : 0 < K := by unfold K;positivity
    refine ⟨K,lt,?_⟩
    intro V _ G d hd reg
    by_cases big : r ≤ d
    · have v := a V G (Fintype.card V) d Nat.card_eq_fintype_card ((regOnly G d).mp reg) big
      rw [q,← convertSets] at v
      apply v.trans
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right (by unfold K; simp) (by positivity)
    · have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h : (d : ℝ) ^ (1/10 : ℝ) ≤ K := by
        have lt : (d : ℝ) < r := by exact_mod_cast lt_of_not_ge big
        have low := Real.rpow_le_rpow_of_exponent_le d1 (show (1/10:ℝ) ≤ 1 by norm_num)
        rw [Real.rpow_one] at low
        unfold K
        linarith
      have e : 1 ≤ K * (d : ℝ) ^ (-1/10 : ℝ) := by
        rw [neg_div,Real.rpow_neg (by positivity),← div_eq_mul_inv]
        exact (one_le_div (by positivity)).mpr h
      refine (boundAll G).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      exact le_mul_of_one_le_left (by positivity) (by linarith)

end Sub.S3613s18
