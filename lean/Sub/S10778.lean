import Audit.A3728
import Audit.A3728s25
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Linear

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10778

open Filter Topology
private theorem linearGradient {d : ℕ} (a x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y => (InnerProductSpace.toDual ℝ _ a) y) x = a := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ _ a).hasFDerivAt

open Audit.A3728 Audit.A3728s25 Finset

theorem solution : Audit.A3728.claim_25 ↔ Audit.A3728s25.claim_1 := by
  constructor
  · intro h N d nk n F μ w u hn hn0 hp
    let p : FedWeights (Fin N) :=
      ⟨fun i => (nk i:ℝ)/n, fun i => by positivity, by
        rw [← Finset.sum_div,← Nat.cast_sum,← hn,div_self (by positivity)]⟩
    have ht := h N d p (fun i => gradient (F i)) w u (proxGrad F μ w u) μ hp.ne'
      (fun i => sub_self _)
    rw [neg_div] at ht
    exact ht
  · intro h N d p g w u e μ hp he
    have point (i : Fin N) :
        u i - w = (-1/μ) • (g i (u i)) + (1/μ) • e i := by
      let a := (1/μ) • g i (u i)
      let F : ClientVector d → ℝ := fun x => (InnerProductSpace.toDual ℝ _ a) x
      have hg : gradient F (u i) = a := linearGradient _ _
      have er : a + (u i-w) = (1/μ) • e i := by
        rw [← sub_eq_zero.mp (he i),smul_add,smul_smul,one_div,inv_mul_cancel₀ hp,one_smul]
        simp only [a,one_div]
      have ht := h (N:=1) (d:=d) (fun _ => 1) 1 (fun _ => F)
        1 w (fun _ => u i) (by simp) one_pos one_pos
      simp only [weightedAvg,proxGrad,Fin.sum_univ_one,hg,one_smul,Nat.cast_one,div_one,er] at ht
      rw [neg_div]
      simpa only [neg_smul,one_smul] using ht
    unfold fedMean
    rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    calc
      _ = ∑ i, p.weight i • (u i-w) := by
        simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,p.total,one_smul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [point,smul_add,smul_comm (p.weight i) (-1/μ),smul_comm (p.weight i) (1/μ)]

end Sub.S10778
