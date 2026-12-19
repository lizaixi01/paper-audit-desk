import Mathlib
import Audit.A6993

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7686

open Classical
open Audit.A6993
universe u

theorem eigenSet_zero {V : Type*} [Fintype V] [Nonempty V] :
    eigenSet (0 : Matrix V V ℝ) = {0} := by
  ext mu
  constructor
  · rintro ⟨x, hx, h⟩
    have hne : ∃ v, x v ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hx (funext fun i => hc i)
    obtain ⟨v, hv⟩ := hne
    have h1 := congrFun h v
    simp only [Matrix.zero_mulVec, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h1
    rcases mul_eq_zero.mp h1.symm with h2 | h2
    · exact h2
    · exact absurd h2 hv
  · rintro rfl
    refine ⟨fun i => if i = Classical.arbitrary V then 1 else 0, ?_, ?_⟩
    · intro hx
      have h0 := congrFun hx (Classical.arbitrary V)
      simp at h0
    · funext i
      simp
theorem lambdaMax_zero {V : Type*} [Fintype V] [Nonempty V] :
    lambdaMax (0 : Matrix V V ℝ) = 0 := by
  rw [lambdaMax, eigenSet_zero, csSup_singleton]
theorem aMatrix_bot {V : Type*} [Fintype V] [DecidableEq V] (alpha : ℝ) :
    aMatrix (⊥ : SimpleGraph V) alpha = 0 := by
  rw [aMatrix, SimpleGraph.degMatrix_bot, SimpleGraph.adjMatrix_bot]
  simp
theorem lambdaMaxG_bot {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (alpha : ℝ) : lambdaMaxG (⊥ : SimpleGraph V) alpha = 0 := by
  rw [lambdaMaxG, aMatrix_bot, lambdaMax_zero]
theorem refute_claim_6 : ¬ claim_6.{u} := by
  intro h
  have h' := h (V := PUnit.{u+1}) (G := ⊥) 0 1 0
    (by intro v; rw [SimpleGraph.bot_degree])
    (by rw [SimpleGraph.chromaticNumber_bot]; norm_num)
    (by norm_num) (by norm_num)
  rw [aMatrix_bot] at h'
  exact h' Matrix.PosSemidef.zero
theorem refute_claim_9 : ¬ claim_9.{u} := by
  intro h
  have h' := h (V := PUnit.{u+1}) (G := ⊥) 1 (by norm_num) (by norm_num)
  simp only [SimpleGraph.maxDegree_bot_eq_zero, Nat.cast_zero,
    lambdaMaxG_bot, Real.sqrt_one] at h'
  norm_num at h'
theorem refute_claim_10 : ¬ claim_10.{u} := by
  intro h
  have h' := h (V := PUnit.{u+1}) (G := ⊥) (3/4) (by norm_num) (by norm_num)
  have h1 := h'.2 (by norm_num) (by norm_num)
  rw [SimpleGraph.maxDegree_bot_eq_zero, lambdaMaxG_bot] at h1
  norm_num at h1

theorem sum_neighbor_swap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    ∑ v, ∑ u ∈ G.neighborFinset v, f u = ∑ u, (G.degree u : ℝ) * f u := by
  have h1 : ∀ v : V, (∑ u ∈ G.neighborFinset v, f u)
      = ∑ u, if G.Adj v u then f u else 0 := by
    intro v
    rw [G.neighborFinset_eq_filter, Finset.sum_filter]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun v => G.Adj v u)).card = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    rw [G.neighborFinset_eq_filter]
    ext v
    simp [G.adj_comm]
  rw [hcard]

theorem sum_neighbor_add_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    ∑ v, ∑ u ∈ G.neighborFinset v, (x v + x u) ^ 2 =
      2 * (∑ v, (G.degree v : ℝ) * x v ^ 2) +
      2 * (∑ v, ∑ u ∈ G.neighborFinset v, x v * x u) := by
  have h : ∀ v, (∑ u ∈ G.neighborFinset v, (x v + x u) ^ 2)
      = (∑ u ∈ G.neighborFinset v, x v ^ 2) + 2 * (∑ u ∈ G.neighborFinset v, x v * x u)
        + (∑ u ∈ G.neighborFinset v, x u ^ 2) := by
    intro v
    have h1 : (∑ u ∈ G.neighborFinset v, (x v + x u) ^ 2)
        = ∑ u ∈ G.neighborFinset v, (x v ^ 2 + 2 * (x v * x u) + x u ^ 2) := by
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : ∀ v, (∑ u ∈ G.neighborFinset v, x v ^ 2) = (G.degree v : ℝ) * x v ^ 2 := by
    intro v
    rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
  simp_rw [hA]
  have h2U : (∑ v, 2 * (∑ u ∈ G.neighborFinset v, x v * x u))
      = 2 * (∑ v, ∑ u ∈ G.neighborFinset v, x v * x u) := by
    rw [Finset.mul_sum]
  rw [h2U, sum_neighbor_swap G (fun u => x u ^ 2)]
  ring

theorem aMatrix_quadratic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (x : V → ℝ) :
    quadratic (aMatrix G alpha) x =
      alpha * (∑ v, (G.degree v : ℝ) * x v ^ 2) +
      (1 - alpha) * (∑ v, ∑ u ∈ G.neighborFinset v, x v * x u) := by
  have hq : quadratic (aMatrix G alpha) x = x ⬝ᵥ (aMatrix G alpha).mulVec x := by
    rw [quadratic]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact mul_comm _ _
  rw [hq, aMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    SimpleGraph.dotProduct_mulVec_degMatrix]
  have h1 : (∑ i, ↑(G.degree i) * x i * x i) = ∑ v, (G.degree v : ℝ) * x v ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 : x ⬝ᵥ (G.adjMatrix ℝ).mulVec x = ∑ v, ∑ u ∈ G.neighborFinset v, x v * x u := by
    rw [SimpleGraph.dotProduct_mulVec_adjMatrix]
    simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [h1, h2]

theorem aMatrix_quadratic' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (x : V → ℝ) :
    quadratic (aMatrix G alpha) x =
      (2 * alpha - 1) * (∑ v, (G.degree v : ℝ) * x v ^ 2) +
      ((1 - alpha) / 2) * (∑ v, ∑ u ∈ G.neighborFinset v, (x v + x u) ^ 2) := by
  rw [aMatrix_quadratic, sum_neighbor_add_sq]
  ring

theorem posSemidef_aMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (ha : 1/2 < alpha) (hb : alpha ≤ 1) :
    (aMatrix G alpha).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · exact aMatrix_isHermitian G alpha
  · intro x
    have hx : star x = x := by funext i; exact star_trivial _
    have hq : quadratic (aMatrix G alpha) x = x ⬝ᵥ (aMatrix G alpha).mulVec x := by
      rw [quadratic]
      refine Finset.sum_congr rfl ?_
      intro i _
      exact mul_comm _ _
    rw [hx, ← hq, aMatrix_quadratic']
    have hS : 0 ≤ ∑ v, (G.degree v : ℝ) * x v ^ 2 :=
      Finset.sum_nonneg fun v _ => by positivity
    have hT : 0 ≤ ∑ v, ∑ u ∈ G.neighborFinset v, (x v + x u) ^ 2 :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => by positivity
    have h1 : 0 ≤ 2 * alpha - 1 := by linarith
    have h2 : 0 ≤ (1 - alpha) / 2 := by linarith
    nlinarith [mul_nonneg h1 hS, mul_nonneg h2 hT]

theorem posDef_aMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (ha : 1/2 < alpha) (hb : alpha ≤ 1)
    (hd : ∀ v, 0 < G.degree v) : (aMatrix G alpha).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · exact aMatrix_isHermitian G alpha
  · intro x hx
    have hx' : star x = x := by funext i; exact star_trivial _
    have hq : quadratic (aMatrix G alpha) x = x ⬝ᵥ (aMatrix G alpha).mulVec x := by
      rw [quadratic]
      refine Finset.sum_congr rfl ?_
      intro i _
      exact mul_comm _ _
    rw [hx', ← hq, aMatrix_quadratic']
    have hne : ∃ v, x v ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hx (funext fun i => hc i)
    obtain ⟨v, hv⟩ := hne
    have hS : 0 < ∑ w, (G.degree w : ℝ) * x w ^ 2 := by
      apply Finset.sum_pos'
      · intro w _
        positivity
      · exact ⟨v, Finset.mem_univ v, by
          have hdv : (0:ℝ) < (G.degree v : ℝ) := by exact_mod_cast hd v
          have hx2 : 0 < x v ^ 2 := by positivity
          exact mul_pos hdv hx2⟩
    have hT : 0 ≤ ∑ w, ∑ u ∈ G.neighborFinset w, (x w + x u) ^ 2 :=
      Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun u _ => by positivity
    have h1 : 0 < 2 * alpha - 1 := by linarith
    have h2 : 0 ≤ (1 - alpha) / 2 := by linarith
    have h3 := mul_pos h1 hS
    have h4 := mul_nonneg h2 hT
    linarith

theorem prove_claim_5 : claim_5 := by
  intro V _ _ G _ alpha ha hb
  exact ⟨posSemidef_aMatrix G alpha ha hb, fun hd => posDef_aMatrix G alpha ha hb hd⟩

end Sub.S7686
