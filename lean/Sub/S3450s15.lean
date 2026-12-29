import Mathlib
import Audit.A3450
import Audit.A3450s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s15

open Audit.A3450 Audit.A3450s15 Finset Filter Topology

private theorem mono {X : Type} [Fintype X] [DecidableEq X] {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) {A B : Finset X → Prop} (h : ∀ U, A U → B U) :
    binomProb p A ≤ randomSetProb p B := by
  classical
  unfold binomProb randomSetProb
  rw [powerset_univ]
  apply sum_le_sum
  intro U _
  have hn := sub_nonneg.mpr hp'
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact (h2 (h U h1)).elim
  · positivity
  · exact le_rfl

private noncomputable def cutoff (n : ℕ) (p C t : ℝ) :=
  2 * Real.exp (-(t ^ 2 * p * (n : ℝ) / (3 * C ^ 2)))

private theorem perturb {X : Type} [Fintype X] [DecidableEq X] (p l t : ℝ)
    (ht : t < l) (ξ : X → ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ U : Finset X,
      l ≤ |innerProd (assocMeas p U - fun _ => 1) ξ| →
      t ≤ |avgProduct (fun x => assocMeasure p U x - 1) (fun x => ξ x + d)| := by
  rw [eventually_all]
  intro U
  let F : ℝ → ℝ := fun d =>
    |avgProduct (fun x => assocMeasure p U x - 1) (fun x => ξ x + d)|
  have hc : Continuous F := by unfold F avgProduct; fun_prop
  by_cases h : l ≤ |innerProd (assocMeas p U - fun _ => 1) ξ|
  · have hs : t < F 0 := by
      simp only [F, add_zero]
      exact ht.trans_le h
    filter_upwards [tendsto_nhdsWithin_of_tendsto_nhds hc.continuousAt.tendsto |>.eventually_const_lt hs] with d hd
    exact fun _ => hd.le
  · exact Eventually.of_forall (fun _ hx => (h hx).elim)

private theorem weak {X : Type} [Fintype X] [DecidableEq X]
    (h : Audit.A3450s15.claim_1) {p C l : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hl : 0 < l) (hl' : l ≤ C) (ξ : X → ℝ)
    (hξ : ∀ x, 0 ≤ ξ x) (hC : ∀ x, |ξ x| ≤ C) :
    binomProb p (fun U => l ≤ |innerProd (assocMeas p U - fun _ => 1) ξ|) ≤
      cutoff (Fintype.card X) p C l := by
  have hc := hl.trans_le hl'
  have hc1 : ContinuousAt (cutoff (Fintype.card X) p C) l := by
    unfold cutoff
    fun_prop
  apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio l) hc1.tendsto)
  have pos : ∀ᶠ t in 𝓝[<] l, 0 < t := (eventually_gt_nhds hl).filter_mono nhdsWithin_le_nhds
  have lt : ∀ᶠ t in 𝓝[<] l, t < l := self_mem_nhdsWithin
  filter_upwards [pos,lt] with t ht ht'
  have hc2 : ContinuousAt (fun d => cutoff (Fintype.card X) p (C+d) t) 0 := by
    unfold cutoff
    fun_prop (disch := norm_num; positivity)
  have htend := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hc2.tendsto
  simp only [add_zero] at htend
  apply ge_of_tendsto htend
  have hd : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  filter_upwards [perturb p l t ht' ξ,hd] with d hpert hpd
  refine (mono hp hp' hpert).trans (h p (C+d) t hp hp' ht ?_ (fun x => ξ x + d) ?_ ?_)
  · linarith
  · exact fun x => add_pos_of_nonneg_of_pos (hξ x) hpd
  · intro x
    rw [abs_of_pos (add_pos_of_nonneg_of_pos (hξ x) hpd)]
    exact add_le_add_left ((le_abs_self _).trans (hC x)) d

theorem solution : Audit.A3450.claim_15 ↔ Audit.A3450s15.claim_1 := by
  constructor
  · intro h X _ _ p C l hp hp' hl hl' ξ hξ hC
    rcases isEmpty_or_nonempty X with hx | hx
    · have he : ∀ U : Finset X, avgProduct (fun x => assocMeasure p U x - 1) ξ = 0 :=
        fun U => by simp [avgProduct]
      unfold randomSetProb
      simp only [he, abs_zero, if_neg (not_le.mpr hl), sum_const_zero]
      positivity
    · have hv := h X p C l hp hp' hl hl' ξ (fun x => (hξ x).le)
        ((sup'_le_iff _ _).mpr (fun x _ => hC x))
      unfold binomProb at hv
      unfold randomSetProb
      rw [powerset_univ, ← neg_div]
      exact hv
  · intro h X _ _ _ p C l hp hp' hl hl' ξ hξ hC
    rw [neg_div]
    exact weak h hp hp' hl hl' ξ hξ (fun x => (sup'_le_iff _ _).mp hC x (mem_univ _))

end Sub.S3450s15
