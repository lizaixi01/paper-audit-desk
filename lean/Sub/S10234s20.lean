import Mathlib
import Audit.A10234
import Audit.A10234s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s20

open scoped BigOperators

theorem solution : Audit.A10234.claim_20 ↔ Audit.A10234s20.claim_1 := by
  have hdist_aux : ∀ {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
      (M : Fin n → Fin p → ℝ),
      (∀ i l, (X i).ofLp l = M i l) →
      ∀ i j, dist (X i) (X j) =
        Audit.A10234s20.euclidNorm (M i - M j) := by
    intro n p X M hcoord i j
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Audit.A10234s20.euclidNorm, Pi.sub_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have hsubcoord : (X i - X j).ofLp l =
        (X i).ofLp l - (X j).ofLp l := by
      simp
    rw [hsubcoord, hcoord i l, hcoord j l, Real.norm_eq_abs, sq_abs]
  have hemp_aux : ∀ {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
      (M : Fin n → Fin p → ℝ),
      (∀ i j, dist (X i) (X j) =
        Audit.A10234s20.euclidNorm (M i - M j)) →
      Audit.A10234.emp (Audit.A10234.distTab X) (Audit.A10234.distTab X)
        = Audit.A10234s20.empDistCovSq M M := by
    intro n p X M hdist
    have hmean : ∀ f : Fin n → Fin n → ℝ,
        Audit.A10234.mean2 f =
          (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, f i j := by
      intro f
      simp only [Audit.A10234.mean2, Audit.A10234.avg]
      rw [← Finset.sum_div]
      rw [div_div]
      simp only [div_eq_mul_inv, one_mul, pow_two]
      exact mul_comm _ _
    have hrow : ∀ i, Audit.A10234.avg (Audit.A10234.distTab X i)
        = Audit.A10234s20.aRowMean M i := by
      intro i
      simp only [Audit.A10234.avg, Audit.A10234.distTab,
        Audit.A10234s20.aRowMean, Audit.A10234s20.aEntry]
      have hsum : (∑ j, dist (X i) (X j)) =
          ∑ j, Audit.A10234s20.euclidNorm (M i - M j) :=
        Finset.sum_congr rfl (fun j hj => hdist i j)
      rw [hsum]
      simp only [div_eq_mul_inv, one_mul]
      exact mul_comm _ _
    have hcol : ∀ j, Audit.A10234.avg (fun k => Audit.A10234.distTab X k j)
        = Audit.A10234s20.aColMean M j := by
      intro j
      simp only [Audit.A10234.avg, Audit.A10234.distTab,
        Audit.A10234s20.aColMean, Audit.A10234s20.aEntry]
      have hsum : (∑ k, dist (X k) (X j)) =
          ∑ k, Audit.A10234s20.euclidNorm (M k - M j) :=
        Finset.sum_congr rfl (fun k hk => hdist k j)
      rw [hsum]
      simp only [div_eq_mul_inv, one_mul]
      exact mul_comm _ _
    have hgrand : Audit.A10234.mean2 (Audit.A10234.distTab X)
        = Audit.A10234s20.aGrandMean M := by
      rw [hmean (Audit.A10234.distTab X)]
      simp only [Audit.A10234s20.aGrandMean, Audit.A10234.distTab,
        Audit.A10234s20.aEntry]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hdist i j
    have hdc : ∀ i j, Audit.A10234.dc (Audit.A10234.distTab X) i j
        = Audit.A10234s20.centeredDist M i j := by
      intro i j
      simp only [Audit.A10234.dc, Audit.A10234s20.centeredDist,
        Audit.A10234s20.aEntry]
      have h1 : Audit.A10234.distTab X i j =
          Audit.A10234s20.euclidNorm (M i - M j) := hdist i j
      rw [h1, hrow i, hcol j, hgrand]
    simp only [Audit.A10234.emp, Audit.A10234.rawProd,
      Audit.A10234s20.empDistCovSq]
    rw [hmean (fun i j =>
      Audit.A10234.dc (Audit.A10234.distTab X) i j *
        Audit.A10234.dc (Audit.A10234.distTab X) i j)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    simp only [hdc i j]
  have collapse_aux : ∀ {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
      (M : Fin n → Fin p → ℝ),
      (∀ i l, (X i).ofLp l = M i l) →
      ((∀ i j, X i = X j) ↔ ∀ k l, M k = M l) := by
    intro n p X M hcoord
    constructor
    · intro hX k l
      funext c
      have hc : (X k).ofLp c = (X l).ofLp c :=
        congrArg (fun v : EuclideanSpace ℝ (Fin p) => v.ofLp c) (hX k l)
      rw [hcoord k c, hcoord l c] at hc
      exact hc
    · intro hM k l
      ext c
      have hc : M k c = M l c := congrFun (hM k l) c
      rw [hcoord k c, hcoord l c]
      exact hc
  constructor
  · intro h n p hn hp M
    let X : Fin n → EuclideanSpace ℝ (Fin p) :=
      fun i => WithLp.toLp 2 (M i)
    have hcoord : ∀ i l, (X i).ofLp l = M i l := by
      intro i l
      simp [X]
    have hdist := hdist_aux X M hcoord
    have hemp := hemp_aux X M hdist
    have hcol := collapse_aux X M hcoord
    have hclaim := h p n hp hn X
    rw [hemp] at hclaim
    change Real.sqrt (Audit.A10234s20.empDistCovSq M M) = 0 ↔
      ∀ k l, M k = M l
    exact hclaim.trans hcol
  · intro h p n hp hn X
    let M : Matrix (Fin n) (Fin p) ℝ := fun k l => (X k).ofLp l
    have hcoord : ∀ i l, (X i).ofLp l = M i l := by
      intro i l
      simp [M]
    have hdist := hdist_aux X M hcoord
    have hemp := hemp_aux X M hdist
    have hcol := collapse_aux X M hcoord
    have hclaim := h n p hn hp M
    simp only [Audit.A10234s20.empDistCovSingle,
      Audit.A10234s20.empDistCov] at hclaim
    rw [← hemp] at hclaim
    exact hclaim.trans hcol.symm

end Sub.S10234s20
