import Mathlib
import Audit.A3515
import Audit.A3515s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3515s5

open Matrix Audit.A3515 Audit.A3515s5

lemma twoSigns (u v : ℝ) :
    ((Finset.univ : Finset (Fin 2)).filter (fun i => 0 < (![u,v] : Fin 2 → ℝ) i)).card = 1 ↔
    (0 < u ∧ v ≤ 0) ∨ (0 < v ∧ u ≤ 0) := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0,1} by decide]
  by_cases hu : 0 < u <;> by_cases hv : 0 < v <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hu, hv, ← not_lt]

lemma signs (B : Matrix (Fin 2) (Fin 2) ℝ) (hs : B.IsSymm) (a b c : ℝ)
    (tr : B.trace = a + c) (dt : B.det = a * c - b ^ 2) :
    ExactlyOnePosEig B ↔ ExactlyOnePositiveEigenvalue2 a b c := by
  have h : B.IsHermitian := isHermitian_iff_isSymm.mpr hs
  let u := h.eigenvalues 0
  let v := h.eigenvalues 1
  have ts : u + v = a + c := by
    rw [← tr, h.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
    simp [u, v]
  have ds : u * v = a * c - b ^ 2 := by
    rw [← dt, h.det_eq_prod_eigenvalues, Fin.prod_univ_two]
    simp [u, v]
  have card : posEigCard B h = 1 ↔ (0 < u ∧ v ≤ 0) ∨ (0 < v ∧ u ≤ 0) := by
    have e : h.eigenvalues = ![u,v] := by funext i; fin_cases i <;> rfl
    rw [posEigCard, e]
    exact twoSigns u v
  constructor
  · rintro ⟨h', hc⟩
    rcases card.mp hc with ⟨hp, hn⟩ | ⟨hp, hn⟩
    · exact ⟨u, v, hp, hn, ts, ds⟩
    · exact ⟨v, u, hp, hn, (add_comm v u).trans ts, (mul_comm v u).trans ds⟩
  · rintro ⟨x, y, hx, hy, t, d⟩
    have r : (x - u) * (x - v) = 0 := by
      linear_combination x * t - x * ts + ds - d
    refine ⟨h, card.mpr ?_⟩
    rcases mul_eq_zero.mp r with r | r
    · left; constructor <;> linarith
    · right; constructor <;> linarith

theorem solution : Audit.A3515.claim_5 ↔ Audit.A3515s5.claim_1 := by
  constructor
  · intro orig a b c hv
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;b,c]
    have hs : B.IsSymm := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have dt : B.det = a * c - b ^ 2 := by
      simp [B, Matrix.det_fin_two, pow_two]
    have ht : B.trace = a + c := by simp [B, Matrix.trace_fin_two]
    have h := orig B hs ((signs B hs a b c ht dt).mpr hv)
    exact sub_nonpos.mp (dt ▸ h : a * c - b ^ 2 ≤ 0)
  · intro alt B hs hv
    have dt : B.det = B 0 0 * B 1 1 - B 0 1 ^ 2 := by
      have eq : B 1 0 = B 0 1 := congrArg (fun M => M 0 1) hs.eq
      rw [Matrix.det_fin_two, eq, pow_two]
    exact dt.symm ▸ sub_nonpos.mpr (alt _ _ _ ((signs B hs _ _ _ (Matrix.trace_fin_two _) dt).mp hv))

end Sub.S3515s5
