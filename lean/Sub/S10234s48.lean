import Mathlib
import Audit.A10234
import Audit.A10234s48

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s48

private lemma cd_eq_c (d : ℕ) : Audit.A10234.cd d = Audit.A10234s48.c d := rfl

private lemma rpow_add_one {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    x ^ ((d : ℝ) + 1) = x ^ (d + 1) := by
  rw [show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

private lemma epower_eq {p q n : ℕ}
    (X : Fin n → Audit.A10234.Vec p) (Y : Fin n → Audit.A10234.Vec q)
    (z : Audit.A10234.Vec p × Audit.A10234.Vec q) :
    Audit.A10234.epower X Y z = Audit.A10234s48.omegaIntegrand p q n X Y z := by
  unfold Audit.A10234.epower Audit.A10234s48.omegaIntegrand
    Audit.A10234.eXi Audit.A10234s48.xi
    Audit.A10234.ca Audit.A10234.ph Audit.A10234s48.phase
    Audit.A10234.invK Audit.A10234s48.complexNormSq
  rw [cd_eq_c p, cd_eq_c q, rpow_add_one (norm_nonneg _) p, rpow_add_one (norm_nonneg _) q]
  have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    intro w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm]
  have hsum :
      (∑ i : Fin n,
        Complex.exp (Complex.I * (inner ℝ (X i) z.1 : ℂ)) *
        Complex.exp (Complex.I * (inner ℝ (Y i) z.2 : ℂ))) =
      (∑ k : Fin n,
        Complex.exp (Complex.I * ((inner ℝ z.1 (X k) + inner ℝ z.2 (Y k) : ℝ) : ℂ))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.exp_add, real_inner_comm z.1 (X i), real_inner_comm z.2 (Y i)]
    push_cast
    ring_nf
  have hX :
      (∑ i : Fin n, Complex.exp (Complex.I * (inner ℝ (X i) z.1 : ℂ))) =
      (∑ k : Fin n, Complex.exp (Complex.I * ((inner ℝ z.1 (X k) : ℝ) : ℂ))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm z.1 (X i)]
  have hY :
      (∑ i : Fin n, Complex.exp (Complex.I * (inner ℝ (Y i) z.2 : ℂ))) =
      (∑ k : Fin n, Complex.exp (Complex.I * ((inner ℝ z.2 (Y k) : ℝ) : ℂ))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm z.2 (Y i)]
  rw [hsum, hX, hY]
  ring

private lemma mean2_eq {n : ℕ} (a : Audit.A10234.Tab n) :
    Audit.A10234.mean2 a = (∑ i : Fin n, ∑ j : Fin n, a i j) / (n : ℝ) ^ 2 := by
  unfold Audit.A10234.mean2 Audit.A10234.avg
  rw [← Finset.sum_div, div_div, sq]

private lemma emp_eq {p q n : ℕ}
    (X : Fin n → Audit.A10234.Vec p) (Y : Fin n → Audit.A10234.Vec q) :
    Audit.A10234.emp (Audit.A10234.distTab X) (Audit.A10234.distTab Y) =
      Audit.A10234s48.Vn2 p q n X Y := by
  unfold Audit.A10234.emp Audit.A10234.rawProd Audit.A10234.dc
    Audit.A10234s48.Vn2 Audit.A10234s48.Aentry Audit.A10234s48.Bentry
    Audit.A10234s48.arow Audit.A10234s48.acol Audit.A10234s48.aall
    Audit.A10234s48.brow Audit.A10234s48.bcol Audit.A10234s48.ball
    Audit.A10234s48.da Audit.A10234s48.db Audit.A10234.distTab
  simp only [mean2_eq, Audit.A10234.avg, dist_eq_norm]

private lemma shell_prod_eq {p q : ℕ} {δ : ℝ} :
    Audit.A10234.shell p δ ×ˢ Audit.A10234.shell q δ =
      {u : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) |
        δ ≤ ‖u.1‖ ∧ ‖u.1‖ ≤ 1 / δ ∧ δ ≤ ‖u.2‖ ∧ ‖u.2‖ ≤ 1 / δ} := by
  ext u
  simp [Audit.A10234.shell, and_assoc]

theorem solution : Audit.A10234.claim_48 ↔ Audit.A10234s48.claim_1 := by
  have heq :
      ∀ {p q n : ℕ} (X : Fin n → Audit.A10234.Vec p) (Y : Fin n → Audit.A10234.Vec q)
        (s : Set (Audit.A10234.Vec p × Audit.A10234.Vec q)),
      (∫ z in s, Audit.A10234.epower X Y z ∂(MeasureTheory.volume.prod MeasureTheory.volume)) =
        Audit.A10234s48.restrictedIntegral p q n X Y s := by
    intro p q n X Y s
    unfold Audit.A10234s48.restrictedIntegral Audit.A10234s48.omegaMeasure
    congr 1
    ext z
    exact epower_eq X Y z
  constructor
  · intro h p q n hp hq hn X Y δ hδ
    have := h p q n hp hq hn X Y δ hδ
    dsimp only at this
    unfold Audit.A10234s48.VnDeltaSq
    rw [← shell_prod_eq, ← heq, ← heq, ← heq, ← heq, ← heq, ← emp_eq]
    simpa [gt_iff_lt] using this
  · intro h p q n hp hq hn X Y δ hδ
    have := h p q n hp hq hn X Y δ hδ
    dsimp only
    rw [heq, heq, heq, heq, heq, shell_prod_eq, emp_eq]
    simpa [Audit.A10234s48.VnDeltaSq, gt_iff_lt] using this

end Sub.S10234s48
