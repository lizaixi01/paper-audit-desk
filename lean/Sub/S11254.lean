import Audit.A2678
import Audit.A2678s9
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11254

open Audit.A2678 Audit.A2678s9 Matrix Finset
open scoped Matrix
variable {n r : ℕ}

noncomputable def range9 (M : Mat n) : Set ℝ :=
  {b | ∃ x : Vec n, vecNorm x = 1 ∧ b = vecNorm (M.mulVec x)}

theorem bound9 (M : Mat n) : BddAbove (range9 M) := by
  classical
  refine ⟨Real.sqrt (∑ i, (∑ j, ‖M i j‖)^2), ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hx1 := Real.sqrt_eq_one.mp hx
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold Matrix.mulVec dotProduct
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  have hj : ‖x j‖ ^ 2 ≤ 1 := by
    rw [← hx1]
    exact single_le_sum (f:=fun k => ‖x k‖ ^ 2) (fun k _ => sq_nonneg _) (mem_univ j)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by nlinarith [norm_nonneg (x j)])

theorem norm9 (M : Mat n) : 0 ≤ matrixOpNorm M := by
  change 0 ≤ sSup (range9 M)
  rcases (range9 M).eq_empty_or_nonempty with h | ⟨b,h⟩
  · rw [h,Real.sSup_empty]
  refine le_trans ?_ (le_csSup (bound9 _) h)
  obtain ⟨_,_,rfl⟩ := h
  exact Real.sqrt_nonneg _

theorem tight9 (M : Mat n) {b : ℝ} (hb : 0 ≤ b) :
    opBound M b ↔ matrixOpNorm M ≤ b := by
  simp only [opBound,Complex.normSq_eq_norm_sq]
  change _ ↔ sSup (range9 M) ≤ b
  constructor
  · intro h
    rcases (range9 M).eq_empty_or_nonempty with ha|ha
    · rwa [ha,Real.sSup_empty]
    apply csSup_le ha
    rintro _ ⟨x,hx,rfl⟩
    exact h x (Real.sqrt_eq_one.mp hx)
  · intro h x hx
    exact le_trans (le_csSup (bound9 M) (show vecNorm (M.mulVec x) ∈ range9 M from
      ⟨x,Real.sqrt_eq_one.mpr hx,rfl⟩)) h

def block9 (c : Fin n → Fin r) (j : Fin r) : Mat n :=
  Matrix.diagonal (fun x => if c x = j then 1 else 0)

theorem diag9 (c : Fin n → Fin r) (j : Fin r) : isDiagonalProjection (block9 c j) := by
  refine ⟨fun x y h => by simp [block9, h],?_,?_⟩
  · rw [block9,diagonal_mul_diagonal]
    congr 1
    ext i
    split <;> simp
  · unfold Matrix.IsHermitian
    ext i k
    by_cases h : i = k
    · subst k
      simp [block9]
    · simp [block9,h,Ne.symm h]

theorem split9 (c : Fin n → Fin r) : ∑ j, block9 c j = 1 := by
  ext i k
  rw [Matrix.sum_apply]
  by_cases h : i = k
  · subst k
    simp [block9]
  · simp [block9,h]

theorem compress9 (c : Fin n → Fin r) (j : Fin r) (M : Mat n) :
    block9 c j * M * block9 c j =
    Matrix.of (fun x y => if c x = j ∧ c y = j then M x y else 0) := by
  ext i k
  rw [block9,mul_diagonal,diagonal_mul,of_apply]
  by_cases hi : c i = j <;> by_cases hk : c k = j <;> simp [hi,hk]

theorem color9 (P : Fin r → Mat n) (hp : ∀ j, isDiagonalProjection (P j))
    (hs : ∑ j, P j = 1) : ∃ c : Fin n → Fin r, P = block9 c := by
  classical
  have ht (i : Fin n) (j : Fin r) : P j i i = 1 ∨ P j i i = 0 := by
    have e : P j i i * P j i i = P j i i := by
      have w := congrArg (fun X : Mat n => X i i) (hp j).2.1
      change (P j * P j) i i = _ at w
      rw [Matrix.mul_apply,Finset.sum_eq_single i] at w
      · exact w
      · intro k _ hk
        simp [(hp j).1 k i hk]
      · simp
    exact or_iff_not_imp_left.mpr fun h =>
      (mul_eq_zero.mp (show (P j i i - 1) * P j i i = 0 by rw [sub_mul, e, one_mul, sub_self])).resolve_left
        (sub_ne_zero.mpr h)
  have hex (i : Fin n) : ∃ a : Fin r, ∀ j, P j i i = if a = j then 1 else 0 := by
    let s := univ.filter fun j => P j i i = 1
    have he : (s.card : ℂ) = 1 := by
      calc
        (s.card : ℂ) = ∑ j ∈ s, (1 : ℂ) := by simp
        _ = ∑ j, P j i i := by
          unfold s
          rw [Finset.sum_filter]
          exact sum_congr rfl fun j _ => by rcases ht i j with h | h <;> simp [h]
        _ = 1 := by rw [← Matrix.sum_apply,hs, Matrix.one_apply_eq]
    have hh : s.card = 1 := Nat.cast_injective (R:=ℂ) (by simpa using he)
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hh
    refine ⟨a,fun j => ?_⟩
    have hj : P j i i = 1 ↔ a = j := by
      rw [← show j ∈ s ↔ P j i i = 1 by simp [s],ha,mem_singleton,eq_comm]
    split
    · exact hj.mpr ‹_›
    · exact (ht i j).resolve_left (mt hj.mp ‹_›)
  choose c hc using hex
  refine ⟨c,?_⟩
  funext j
  ext i k
  by_cases h : i = k
  · subst k
    simpa [block9] using hc i j
  · simp [block9, h, (hp j).1 i k h]

theorem solution : Audit.A2678.claim_9 ↔ Audit.A2678s9.claim_1 := by
  classical
  constructor
  · intro h ε he
    obtain ⟨r,hr⟩ := h ε he
    obtain ⟨u,_⟩ := hr 1 0 Matrix.isHermitian_zero (fun _ => rfl)
    refine ⟨r,lt_of_le_of_lt (Nat.zero_le _) (u 0).isLt,?_⟩
    intro n M hh hz
    obtain ⟨c,hc⟩ := hr n M hh hz
    refine ⟨block9 c,diag9 c,split9 c,?_⟩
    intro j
    rw [compress9]
    apply (tight9 _ (mul_nonneg he.le (norm9 M))).mp
    exact hc j _ (norm9 M) ((tight9 M (norm9 M)).mpr le_rfl)
  · intro h ε he
    obtain ⟨r,_,hr⟩ := h ε he
    refine ⟨r,?_⟩
    intro n M hh hz
    obtain ⟨P,hp,hs,hc⟩ := hr n M hh hz
    obtain ⟨c,rfl⟩ := color9 P hp hs
    refine ⟨c,?_⟩
    intro j b hb hm
    apply (tight9 _ (mul_nonneg he.le hb)).mpr
    rw [← compress9]
    exact (hc j).trans (mul_le_mul_of_nonneg_left ((tight9 M hb).mp hm) he.le)

end Sub.S11254
