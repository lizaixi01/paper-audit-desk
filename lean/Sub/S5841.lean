import Audit.A5111
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Bounded

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5841

open Audit.A5111 Set Metric

private theorem realDual : ontoBidual ℝ := by
  intro L
  refine ⟨L (ContinuousLinearMap.id ℝ ℝ), fun g => ?_⟩
  have hg : g = g 1 • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    change g x = g 1 * x
    calc
      g x = g (x • (1 : ℝ)) := by simp
      _ = g 1 * x := by rw [map_smul, smul_eq_mul, mul_comm]
  have he (x : ℝ) : g x = g 1 * x := DFunLike.congr_fun hg x
  rw [he, congrArg L hg, map_smul, smul_eq_mul]

private theorem weakEval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E →L[ℝ] ℝ) :
    Continuous (fun y : WeakSpace ℝ E => g ((toWeakSpace ℝ E).symm y)) :=
  WeakBilin.eval_continuous (topDualPairing ℝ E).flip g

private theorem smaller {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x / 2 ∈ Ioo (0 : ℝ) 1 ∧ x / 2 < x := by
  obtain ⟨a,b⟩ := hx
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem refute_claim_2 : ¬ Audit.A5111.claim_2 := by
  intro h
  have hc := weakEval (ContinuousLinearMap.id ℝ ℝ)
  have hw : Continuous (fun y : WeakSpace ℝ ℝ => (toWeakSpace ℝ ℝ).symm y) := hc
  obtain ⟨y, hy, v, hv, hvm, _⟩ := h ℝ realDual (Ioo 0 1) (nonempty_Ioo.mpr zero_lt_one)
    (convex_Ioo _ _) (fun x y => y - x)
    (by
      intro y _ l
      have eq : {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ l ≤ y - x} = Ioo 0 1 ∩ Iic (y-l) := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff, mem_Iic]
        constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a, by linarith⟩
      rw [eq]
      exact (convex_Ioo _ _).inter (convex_Iic _))
    (by
      intro x _ l
      exact isClosed_le ((hw.comp continuous_subtype_val).sub continuous_const) continuous_const)
    0 (by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, _, rfl⟩
        simp
      · intro b hb
        simpa using hb (show (1/2 : ℝ) - 1/2 ∈ (fun x : ℝ => x-x) '' Ioo 0 1 from
          ⟨1/2, by norm_num, rfl⟩))
    ⟨1/2, by norm_num, (isBounded_Ioo 0 1).subset (fun _ hx => hx.1)⟩
  obtain ⟨hs, hlt⟩ := smaller hy
  have hv' : y - y/2 ≤ v := hv.1 ⟨y/2, hs, rfl⟩
  linarith

private theorem boundedCoercive (f : ℝ → ℝ) : coerciveOnSet (Ioo 0 1) f := by
  intro b
  refine ⟨1, fun x hx h => ?_⟩
  rw [Real.norm_eq_abs, abs_of_pos hx.1] at h
  exact (not_le.mpr hx.2 h).elim

theorem refute_claim_4 : ¬ Audit.A5111.claim_4 := by
  intro h
  have hn : (Ioo (0 : ℝ) 1).Nonempty := nonempty_Ioo.mpr zero_lt_one
  have hc : Convex ℝ (Ioo (0 : ℝ) 1) := convex_Ioo _ _
  obtain ⟨a, ha, b, _, hmin, _⟩ := h ℝ ℝ realDual realDual _ _ hn hc hn hc
    (fun x _ => x)
    (fun _ _ => ⟨convexOn_id hc, fun _ => isClosed_le continuous_subtype_val continuous_const⟩)
    (fun x _ => ⟨concaveOn_const x hc, fun _ => isClosed_le continuous_const continuous_const⟩)
    ⟨1/2, by norm_num, 1/2, by norm_num, boundedCoercive _, boundedCoercive _⟩
  exact (not_le.mpr (smaller ha).2) (hmin (a/2) (smaller ha).1)
theorem refute_claim_3 : ¬ Audit.A5111.claim_3 := by
  intro h
  let X := {q : Fin 1 → ℝ | ∀ i, q i ∈ Ioo (0 : ℝ) 1}
  have hX : Bornology.IsBounded X := by
    apply (isBounded_Icc (a := (fun _ : Fin 1 => (0 : ℝ))) (b := fun _ => 1)).subset
    exact fun q hq => ⟨fun i => (hq i).1.le, fun i => (hq i).2.le⟩
  obtain ⟨q,hq,hmin⟩ := h 1 Nat.one_pos (fun _ => ℝ) (fun _ => realDual)
    (fun _ => Ioo (0 : ℝ) 1)
    (fun _ => ⟨nonempty_Ioo.mpr zero_lt_one, convex_Ioo _ _⟩)
    (fun i p => p i)
    (by
      intro i q _
      simp only [Function.update_self]
      exact convexOn_id (convex_Ioo _ _))
    (fun i => (weakEval (ContinuousLinearMap.proj i : (Fin 1 → ℝ) →L[ℝ] ℝ)).continuousOn)
    ⟨fun _ => 1/2, fun _ => by norm_num, hX.subset (fun _ hx => hx.1)⟩
  have hm := hmin 0 (q 0 / 2) (smaller (hq 0)).1
  simp only [Function.update_self] at hm
  exact (not_le.mpr (smaller (hq 0)).2) hm

end Sub.S5841
