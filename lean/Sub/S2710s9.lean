import Mathlib
import Audit.A2710
import Audit.A2710s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s9

open Finset Audit.A2710 Audit.A2710s9
private theorem normsup {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    (⨆ i, |f i|) = ‖f‖ := by
  have low (i : I) : ‖f i‖ ≤ ⨆ j, |f j| := by
    rw [Real.norm_eq_abs]
    exact le_ciSup (Finite.bddAbove_range (fun j => |f j|)) i
  obtain ⟨i⟩ := ‹Nonempty I›
  exact le_antisymm (ciSup_le fun j => by rw [← Real.norm_eq_abs];exact norm_le_pi_norm f j)
    ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (low i))).mpr low)

private theorem it {n : ℕ} (p : Uot n) (k : ℕ) :
    uvSeq n p.e p.t p.a p.b p.c k = p.iter k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [uvSeq, Uot.iter, ih]
    unfold Uot.nextPair
    split
    · rfl
    · congr 1
      funext j
      simp only [colSum,Uot.flip,Uot.up,Uot.marg,Uot.B]
      simp only [add_comm ((p.iter k).2 j)]

private theorem ucmp {n} (p : Uot n) (ε : ℝ) :
    p.U ε = UOf p.a p.b p.t ε := by
  unfold Uot.U
  rw [max_assoc]
  rfl

private theorem translate {n} (p : Uot n) (ε : ℝ) (he : p.e = etaOf p.a p.b p.t ε)
    (k : ℕ) (u v : UotVec n) :
    (p.opt u v → 1 + p.cut ε ≤ (k:ℝ) →
       p.L (k-1) ≤ p.e^2/(8*(p.t+1)) ∧
       |p.xk k - p.x u v| ≤ 3/p.e * p.D u v k * min (p.x u v) (p.xk k) ∧ p.xk k ≤ p.S) ↔
    (IsDualOptimal (etaOf p.a p.b p.t ε) p.t p.a p.b p.c u v →
      (k : ℝ) ≥ 1 + (p.t * UOf p.a p.b p.t ε / ε + 1) *
        (Real.log (8 * etaOf p.a p.b p.t ε * ROf p.a p.b p.c p.t ε)
        + Real.log (p.t * (p.t + 1)) + 3 * Real.log (UOf p.a p.b p.t ε / ε)) →
      quantityLambda (etaOf p.a p.b p.t ε) p.t (ROf p.a p.b p.c p.t ε) (k - 1) ≤
        (etaOf p.a p.b p.t ε) ^ 2 / (8 * (p.t + 1)) ∧
      |xSeq n (etaOf p.a p.b p.t ε) p.t p.a p.b p.c k - xStarVal n (etaOf p.a p.b p.t ε) p.c u v| ≤
        3 / etaOf p.a p.b p.t ε * deltaSeq n (etaOf p.a p.b p.t ε) p.t p.a p.b p.c u v k *
        min (xStarVal n (etaOf p.a p.b p.t ε) p.c u v) (xSeq n (etaOf p.a p.b p.t ε) p.t p.a p.b p.c k) ∧
      xSeq n (etaOf p.a p.b p.t ε) p.t p.a p.b p.c k ≤ SOf p.a p.b) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by have := p.hn;omega)
  have rm : ROf p.a p.b p.c p.t ε = p.R := by
    have mm : matSupNorm p.c = ‖p.c‖ := by
      unfold matSupNorm
      simp_rw [normsup]
      apply le_antisymm (ciSup_le fun i => norm_le_pi_norm p.c i)
      have h (i : Fin n) : ‖p.c i‖ ≤ ⨆ j, ‖p.c j‖ :=
        le_ciSup (Finite.bddAbove_range (fun j => ‖p.c j‖)) i
      obtain ⟨i⟩ := ‹Nonempty (Fin n)›
      exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h i))).mpr h
    simp only [ROf, ← he, quantityR, mm, supNorm, normsup]
    rfl
  simp only [Uot.cut, Uot.L, ← ucmp p ε, rm, ← he, xSeq, deltaSeq, uSeq, vSeq, it,
    supNorm, normsup, Uot.opt, Uot.h, neg_div, IsDualOptimal, dualObjective]
  rfl

theorem solution : Audit.A2710.claim_9 ↔ Audit.A2710s9.claim_1 := by
  constructor
  · intro h n hn a b C t ε k ha hb _ _ ht hε hc u v
    have he : 0 < etaOf a b t ε := by
      apply div_pos hε
      exact lt_of_lt_of_le (by positivity : 0 < 2 * ε) ((le_max_left _ _).trans (le_max_right _ _))
    let p : Uot n := ⟨a,b,C,t,etaOf a b t ε,hn,ha,hb,hc,ht,he⟩
    have hu : p.e = ε / p.U ε := by rw [ucmp];rfl
    exact (translate p ε rfl k u v).mp (fun ho => h n p u v ho ε hε hu k)
  · intro h n p u v ho ε hε he k
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by have := p.hn;omega)
    rw [ucmp] at he
    exact (translate p ε he k u v).mpr (h n p.hn p.a p.b p.c p.t ε k p.ha p.hb
      (sum_pos (fun i _ => p.ha i) univ_nonempty) (sum_pos (fun i _ => p.hb i) univ_nonempty)
      p.ht hε p.hc u v) ho

end Sub.S2710s9
