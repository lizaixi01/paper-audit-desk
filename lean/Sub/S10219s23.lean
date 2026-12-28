import Mathlib
import Audit.A10219
import Audit.A10219s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s23

open Audit.A10219 Audit.A10219s23 Matrix
variable {n r : ℕ}

private theorem diagonal_entry (P Q : RMat n n) (i j : Fin n) :
    pEntry P Q i j i j = P i i + Q j j - P i i * Q j j := by
  have e (k : Fin n) : (P * basisMatrix i j) i k = if k = j then P i i else 0 := by
    by_cases h : k = j <;> simp [Matrix.mul_apply, basisMatrix, h, mul_ite]
  rw [pEntry, projT, Matrix.sub_apply, Matrix.add_apply, e,
    Matrix.mul_apply (M := P * basisMatrix i j)]
  simp only [e]
  simp [Matrix.mul_apply, basisMatrix, ite_mul]

private theorem leverage_entry (U V : RMat n r) (i j : Fin n) :
    pEntry (proj U) (proj V) i j i j = leverage U V i j := by
  rw [diagonal_entry]
  simp [leverage, rowE, proj, Matrix.mul_apply, pow_two]

private theorem expand_t (U V : RMat n r) (Y : RMat n n) (i j : Fin n) :
    tangentProj U V Y i j = ∑ a, ∑ b, Y a b * pEntry (proj U) (proj V) a b i j := by
  have e : Y = ∑ a, ∑ b, Y a b • basisMatrix a b := by
    ext a b
    simp [Matrix.sum_apply, Matrix.smul_apply, basisMatrix, ite_and, mul_ite]
  calc
    _ = tangentProj U V (∑ a, ∑ b, Y a b • basisMatrix a b) i j := by rw [← e]
    _ = _ := by
      unfold tangentProj
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Matrix.sum_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [pEntry, projT, Matrix.sub_apply, Matrix.add_apply, mul_add, mul_sub]

private theorem off_eq (U V : RMat n r) (p : ℝ) : hMatrix U V p = offMatrix U V p := by
  ext i j
  let f (a b : Fin n) := (U * Vᵀ) a b * leverage U V a b * pEntry (proj U) (proj V) a b i j
  change p⁻¹ * (∑ a, ∑ b, if a = i ∧ b = j then (0 : ℝ) else
    (U * Vᵀ) a b * pEntry (proj U) (proj V) a b a b * pEntry (proj U) (proj V) a b i j) = _
  rw [offMatrix, Matrix.of_apply, expand_t]
  simp only [leverage_entry, weightedLeverage, Matrix.of_apply]
  have g (a b : Fin n) :
      (if a = i ∧ b = j then 0 else f a b) =
        f a b - (if a = i ∧ b = j then f a b else 0) := by split <;> simp
  change p⁻¹ * (∑ a, ∑ b, if a = i ∧ b = j then 0 else f a b) =
    p⁻¹ * ((∑ a, ∑ b, f a b) - (U * Vᵀ) i j * leverage U V i j ^ 2)
  simp_rw [g, Finset.sum_sub_distrib]
  have h : (∑ a, ∑ b, if a = i ∧ b = j then f a b else 0) = f i j := by
    simp [ite_and]
  rw [h, show f i j = _ from (by unfold f; rw [leverage_entry, mul_assoc, ← sq] :
    f i j = (U * Vᵀ) i j * leverage U V i j ^ 2)]

private theorem max_iff (hn : 0 < n) (X : RMat n n) (c : ℝ) :
    maxAbs X ≤ c ↔ ∀ i j, |X i j| ≤ c := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let f := fun a : Fin n × Fin n => |X a.1 a.2|
  have e : {a | ∃ i j, a = |X i j|} = Set.range f := by
    ext t
    constructor
    · rintro ⟨i,j,rfl⟩
      exact ⟨(i,j),rfl⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨i,j,rfl⟩
  rw [maxAbs, e, csSup_le_iff (Finite.bddAbove_range f) (Set.range_nonempty _),
    Set.forall_mem_range, Prod.forall]

private theorem polar_bound (hn : 0 < n) (hr : 0 < r) (U V : RMat n r) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ i j,
      |polarMatrix U V i j| ≤ c * Real.sqrt ((r : ℝ) / (n * (n : ℝ))) := by
  let b := Real.sqrt ((r : ℝ) / (n * (n : ℝ)))
  have hb : 0 < b := by unfold b; positivity
  let X := polarMatrix U V
  refine ⟨max 1 (maxAbs X / b), le_max_left _ _, ?_⟩
  apply (max_iff hn X _).mp
  exact (div_le_iff₀ hb).mp (le_max_right _ _)

private theorem scale_bound (U V : RMat n r) (u p : ℝ) (hn : 0 < n) (hp : 0 < p)
    (h : maxAbs (offMatrix U V 1) ≤
      (u * r / (n * (1 : ℝ))) * (3 * maxAbs (U * Vᵀ) + 2 * u * r / n)) :
    maxAbs (offMatrix U V p) ≤
      (u * r / (n * p)) * (3 * maxAbs (U * Vᵀ) + 2 * u * r / n) := by
  apply (max_iff hn _ _).mpr
  intro i j
  have e : offMatrix U V p i j = p⁻¹ * offMatrix U V 1 i j := by simp [offMatrix]
  rw [e, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_left ((max_iff hn _ _).mp h i j) (inv_pos.mpr hp).le).trans
    (le_of_eq (by simp only [div_eq_mul_inv, mul_inv, mul_one]; ring))

theorem solution : Audit.A10219.claim_23 ↔ Audit.A10219s23.claim_1 := by
  constructor
  · intro h n r m u U V hn hr hrn hm hmn hu hU hV cu cv _
    let p : ℝ := m / (n : ℝ) ^ 2
    have hp : 0 < p := by unfold p; positivity
    have hp' : p ≤ 1 := by
      unfold p
      rw [div_le_one (by positivity)]
      exact_mod_cast hmn
    have e : aZero U V u := by
      simpa only [aZero, rowE, pow_two] using And.intro cu cv
    have t := h n r U V u p hr hrn hU hV hu e hp hp'
    rw [← off_eq, mul_assoc (2 : ℝ) u, mul_div_assoc (2 : ℝ)] at t
    exact t
  · intro h n r U V u p hr hrn hU hV hu hc hp _
    have hn := hr.trans_le hrn
    have hX := hc.1
    have hY := hc.2
    simp only [rowE, pow_two] at hX hY
    have t := h n r (n ^ 2) u U V hn hr hrn (by positivity) le_rfl hu hU hV hX hY
      (polar_bound hn hr U V)
    have he : ((n ^ 2 : ℕ) : ℝ) / (n : ℝ) ^ 2 = 1 := by
      rw [Nat.cast_pow, div_self (by positivity)]
    dsimp only at t
    rw [he, off_eq, ← mul_div_assoc (2 : ℝ), ← mul_assoc (2 : ℝ) u] at t
    exact scale_bound U V u p hn hp t

end Sub.S10219s23
