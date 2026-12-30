import Audit.A10905
import Audit.A10905s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11215

theorem positiveRadius {d : ℕ} (N : Submodule ℝ (Audit.A10905.OptVec d))
    (v : Audit.A10905.OptVec d) {R : ℝ} (hR : 0 < R) :
    (‖N.starProjection v‖ ≤ (1 / R) / 2 * ‖v‖ ^ 2 ∧
      (1 / R * ‖v‖ < 1 →
        ‖N.starProjection v‖ ≤ 1 / R * ‖N.orthogonal.starProjection v‖ ^ 2)) ↔
    (‖N.starProjection v‖ ≤ 1 / (2 * R) * ‖v‖ ^ 2 ∧
      (‖v‖ < R → ‖N.starProjection v‖ ≤ ‖v - N.starProjection v‖ ^ 2 / R)) := by
  have hproj : N.orthogonal.starProjection v = v - N.starProjection v := by
    rw [Submodule.starProjection_orthogonal]
    rfl
  simp only [hproj, show (1 / R) / 2 = 1 / (2 * R) by ring,
    one_div_mul_eq_div, div_lt_iff₀ hR, one_mul]

theorem solution : Audit.A10905.claim_5 ↔ Audit.A10905s5.claim_1 := by
  constructor
  · intro h d m c g b α R feasible hb hg hs ha hlicq hr hsum x y hx hy
    have eg : g = fun i => gradient (c i) := by
      funext i z
      exact (hg i z).gradient.symm
    subst g
    have geom : Audit.A10905.eqGeometry c b α (1 / R) := by
      refine ⟨ha, fun i => ⟨hb i, fun z => (hg i z).differentiableAt, hs i⟩, hlicq, ?_⟩
      rw [hsum, show (1 : ℝ) / R ^ 2 = (1 / R) ^ 2 by rw [div_pow, one_pow],
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / R)]
    exact (positiveRadius (Audit.A10905.eqNormal c y) (x - y) hr).mp
      (h d m c b α (1 / R) geom x y hx hy)
  · intro h d m c b α k geom x y hx hy
    obtain ⟨ha, hb, hlicq, hk⟩ := geom
    have hg : ∀ i z, HasGradientAt (c i) (gradient (c i) z) z :=
      fun i z => ((hb i).2.1 z).hasGradientAt
    have hs : 0 ≤ ∑ i, b i ^ 2 / α ^ 2 :=
      Finset.sum_nonneg fun i _ => by positivity
    have hk2 : (∑ i, b i ^ 2 / α ^ 2) = k ^ 2 := by
      rw [hk, Real.sq_sqrt hs]
    rcases (show 0 ≤ k by rw [hk]; exact Real.sqrt_nonneg _).eq_or_lt with hz | hp
    · clear hk
      subst k
      have hn : ‖(Audit.A10905.eqNormal c y).starProjection (x - y)‖ ≤ 0 := by
        cases m with
        | zero => simp [Audit.A10905.eqNormal]
        | succ m =>
          have hzsum : (∑ i, b i ^ 2 / α ^ 2) = 0 := by
            rw [hk2, sq, mul_zero]
          have bz (i : Fin (m + 1)) : b i = 0 := by
            have hi := (Finset.sum_eq_zero_iff_of_nonneg
              (s := Finset.univ) (f := fun j => b j ^ 2 / α ^ 2)
              (fun j _ => by positivity)).mp hzsum i (Finset.mem_univ i)
            exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hi).resolve_right (by positivity))
          by_contra! hn
          let R := (‖x - y‖ ^ 2 + 1) / ‖(Audit.A10905.eqNormal c y).starProjection (x - y)‖
          have hr : 0 < R := by unfold R; positivity
          let b' : Fin (m + 1) → ℝ := fun i => if i = 0 then α / R else 0
          have hb' (i) : 0 ≤ b' i := by unfold b'; split <;> positivity
          have lip (i) (z w : Audit.A10905.OptVec d) :
              ‖gradient (c i) z - gradient (c i) w‖ ≤ b' i * ‖z - w‖ :=
            ((hb i).2.2 z w).trans (mul_le_mul_of_nonneg_right
              (by rw [bz]; exact hb' i) (norm_nonneg _))
          have hsum : (∑ i, b' i ^ 2 / α ^ 2) = 1 / R ^ 2 := by
            rw [Finset.sum_eq_single (0 : Fin (m + 1))]
            · simp only [b', ite_true]
              field_simp
            · intro j _ hj
              simp [b', hj]
            · simp
          have bound := (h d (m+1) c (fun i => gradient (c i)) b' α R hb' hg lip ha
            hlicq hr hsum x y hx hy).1
          change ‖(Audit.A10905.eqNormal c y).starProjection (x - y)‖ ≤
            1 / (2 * R) * ‖x - y‖ ^ 2 at bound
          rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * R)] at bound
          unfold R at bound
          field_simp at bound
          nlinarith [sq_nonneg ‖x - y‖]
      simpa only [zero_div, zero_mul, zero_lt_one, true_implies, and_self] using hn
    · have hr : 0 < 1 / k := by positivity
      have hsum : (∑ i, b i ^ 2 / α ^ 2) = 1 / (1 / k) ^ 2 := by
        rw [hk2, div_pow, one_pow, one_div_one_div]
      have bound := (positiveRadius (Audit.A10905.eqNormal c y) (x - y) hr).mpr
        (h d m c (fun i => gradient (c i)) b α (1 / k) (fun i => (hb i).1)
          hg (fun i => (hb i).2.2) ha hlicq hr hsum x y hx hy)
      rw [one_div_one_div] at bound
      exact bound

end Sub.S11215
