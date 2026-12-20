import Audit.A4061
import Audit.A4061s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8551

open Audit.A4061 Audit.A4061s28 Finset

private theorem residual_invariance {n : ℕ} (X : LX n 2) (y p μ : LV n)
    (h : ∀ j, lrC X y p j = 0) : lrC X y μ = lrC X p μ := by
  funext j
  apply sub_eq_zero.mp
  have hj := h j
  unfold lrC lrDot at hj ⊢
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl ?_) hj
  intro i _
  simp only [Pi.sub_apply]
  ring

private theorem projection_normal {n : ℕ} (X : Fin n → Fin 2 → ℝ) (y p : LV n)
    (hu : ∀ j, (∑ i, X i j ^ 2) = 1) (hp : isProjectionOntoColumns X y p) :
    ∀ j, lrC (fun j i => X i j) y p j = 0 := by
  intro j
  obtain ⟨⟨b, hb⟩, hmin⟩ := hp
  let c := ∑ i, X i j * (y i - p i)
  change c = 0
  let z : Fin 2 → ℝ := fun k => b k + if j = k then c else 0
  have hz (i : Fin n) : fittedValue X z i = p i + c * X i j := by
    rw [hb]
    simp only [fittedValue, z, mul_add, Finset.sum_add_distrib]
    simp [mul_ite, mul_comm]
  have he :
      (∑ i, (y i - fittedValue X z i) ^ 2) =
      (∑ i, (y i - p i) ^ 2) - 2 * c * c + c ^ 2 * 1 := by
    calc
      _ = ∑ i, ((y i - p i) ^ 2 - 2 * c * (X i j * (y i - p i)) +
          c ^ 2 * X i j ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hz]
            ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hu j]
  have h := hmin z
  rw [he] at h
  by_contra hc
  nlinarith [sq_pos_of_ne_zero hc]

private theorem normal_projection {n : ℕ} (X : LX n 2) (y : LV n) (b : LV 2)
    (h : lrOLS X y univ b) :
    isProjectionOntoColumns (fun i j => X j i) y (lrFit X b) := by
  let p := lrFit X b
  have orth (z : LV 2) : (∑ i, (y i - p i) * lrFit X z i) = 0 := by
    simp only [lrFit, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have hz := congrArg (fun t : ℝ => z j * t) (h.2 j (mem_univ j))
    simpa only [lrC, lrDot, Pi.sub_apply, Finset.mul_sum, mul_zero, mul_assoc, mul_left_comm,
      mul_comm, p, lrFit] using hz
  constructor
  · exact ⟨b, by funext i; simp only [lrFit, fittedValue, mul_comm]⟩
  intro z
  have aux : (∑ i, ((y i - p i)^2 + 2 * ((y i - p i) * p i) -
      2 * ((y i - p i) * lrFit X z i))) ≤ ∑ i, (y i - lrFit X z i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (p i - lrFit X z i)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, orth z, show (∑ i, (y i - p i) * p i) = 0 from orth b] at aux
  simpa only [fittedValue, p, lrFit, mul_zero, zero_mul, sub_zero, add_zero, mul_comm] using aux

theorem solution : Audit.A4061.claim_28 ↔ Audit.A4061s28.claim_1 := by
  constructor
  · intro h n X y p β hy hc hu hp
    refine ⟨rfl, ?_⟩
    let Y : LX n 2 := fun j i => X i j
    have normal := projection_normal X y p hu hp
    by_cases ind : ∀ b, lrFit Y b = 0 → b = 0
    · have des : lrDesign Y :=
        ⟨fun j => ⟨hc j, by simpa only [lrSq, lrDot, Y, pow_two] using hu j⟩, ind⟩
      obtain ⟨b, hb⟩ := hp.1
      have he : p = lrFit Y b := by rw [hb]; funext i; simp only [fittedValue, lrFit, Y, mul_comm]
      rw [he] at normal ⊢
      exact h n Y y (fittedValue X β) b des hy
        ⟨fun j hj => (hj (mem_univ j)).elim, fun j _ => normal j⟩
    · exact residual_invariance Y y p (fittedValue X β) normal
  · intro h n X y μ b des hy hols
    have he := (h n (fun i j => X j i) y (lrFit X b) b hy (fun j => (des.1 j).1)
      (fun j => by simpa only [lrSq, lrDot, pow_two] using (des.1 j).2)
      (normal_projection X y b hols)).2
    have hn : lrC X y (lrFit X b) = lrC X (lrFit X b) (lrFit X b) := by
      funext j
      simpa only [lrC, lrDot, Pi.sub_apply, transposeTimes, fittedValue, lrFit, mul_comm] using congrFun he j
    apply residual_invariance
    intro j
    rw [hn]
    simp [lrC, lrDot]

end Sub.S8551
