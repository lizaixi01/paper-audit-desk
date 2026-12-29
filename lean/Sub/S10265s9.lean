import Mathlib
import Audit.A10265
import Audit.A10265s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s9

open Audit.A10265 Audit.A10265s9
open scoped Matrix

noncomputable def liftRows (r n : ℕ) : Design r n :=
  fun i j => if i.val = j.val then 1 else 0

theorem lift_isometry {r n : ℕ} (hn : n ≤ r) :
    (liftRows r n)ᵀ * liftRows r n = 1 := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (Fin.castLE hn i)]
  · simp [liftRows, Matrix.one_apply, Fin.ext_iff]
  · intro k _ hk
    have ne : k.val ≠ i.val := fun h => hk (Fin.ext h)
    simp [liftRows,ne]
  · simp

theorem lift_entry {r n h : ℕ} (X : Design n h) (i : Fin r) (j : Fin h) :
    (liftRows r n * X) i j = if u : i.val < n then X ⟨i.val,u⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split
  next u =>
    rw [Finset.sum_eq_single (⟨i.val,u⟩ : Fin n)]
    · simp [liftRows]
    · intro k _ hk
      have ne : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [liftRows, ne]
    · simp
  next u =>
    apply Finset.sum_eq_zero
    intro k _
    have ne : i.val ≠ k.val := fun h => u (h.symm ▸ k.isLt)
    simp [liftRows,ne]

noncomputable def extend_s {n : ℕ} (r : ℕ) (s : Fin n → ℝ) : Fin r → ℝ :=
  fun i => if h : i.val < n then s ⟨i.val,h⟩ else 0

theorem extend_modes {r n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (ho : ∀ i j : Fin n, i.val ≤ j.val → s j ≤ s i) :
    modeData (extend_s r s) := by
  constructor
  · intro i
    unfold extend_s
    split
    · exact hs _
    · exact le_rfl
  · intro i j hij
    have h : i.val ≤ j.val := hij
    unfold extend_s
    split_ifs with a b
    · exact ho _ _ h
    · exact (b (lt_of_le_of_lt h a)).elim
    · exact hs _
    · exact le_rfl

theorem diagonal_lift {r n m : ℕ} (s : Fin n → ℝ) (S : Design m n)
    (hz : ∀ α : Fin n, m ≤ α.val → s α = 0)
    (he : ∀ β α, S β α = if β.val = α.val then s α else 0) :
    liftRows r m * S * (liftRows r n)ᵀ = Matrix.diagonal (extend_s r s) := by
  ext i j
  change (liftRows r m * S * (liftRows r n)ᵀ)ᵀ j i = _
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,
      lift_entry,Matrix.diagonal_apply]
  split
  next hj =>
    rw [Matrix.transpose_apply, lift_entry]
    by_cases h : i = j
    · subst j
      simp only [extend_s, if_pos rfl, dif_pos hj]
      split
      · simp [he]
      · exact (hz ⟨i.val,hj⟩ (le_of_not_gt (by assumption))).symm
    · simp [he, h, show i.val ≠ j.val from fun e => h (Fin.ext e)]
  next hj =>
    by_cases h : i = j
    · subst i; simp [extend_s,hj]
    · simp [h]

theorem conditional_lift (H : Audit.A10265.claim_9)
    {n h m : ℕ} (hh : 0 < h) (S : Design m n) (s : Fin n → ℝ)
    (hs : ∀ α, 0 ≤ s α) (hz : ∀ α : Fin n, m ≤ α.val → s α = 0)
    (ho : ∀ α β : Fin n, α.val ≤ β.val → s β ≤ s α)
    (he : ∀ β α, S β α = if β.val = α.val then s α else 0)
    (A : Design h n) (B : Design m h) (e : IsFixedPoint n h m A B S) :
    B * A = S := by
  let r := max n m
  let P := liftRows r m
  let Q := liftRows r n
  have hp : Pᵀ * P = 1 := lift_isometry (le_max_right _ _)
  have hq : Qᵀ * Q = 1 := lift_isometry (le_max_left _ _)
  have hd : P * S * Qᵀ = Matrix.diagonal (extend_s r s) := diagonal_lift s S hz he
  have heq : P * B * (A * Qᵀ) = P * (B * A) * Qᵀ := by simp only [Matrix.mul_assoc]
  have e' : atRest (Matrix.diagonal (extend_s r s)) (A * Qᵀ) (P * B) := by
    have hres : Matrix.diagonal (extend_s r s) - P * B * (A * Qᵀ) =
        P * (S - B * A) * Qᵀ := by rw [← hd,heq,Matrix.mul_sub,Matrix.sub_mul]
    unfold atRest leftF rightF
    rw [hres]
    constructor
    · rw [Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Pᵀ P,
        hp,Matrix.mul_one,e.1,Matrix.zero_mul]
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc _ Q,
        Matrix.mul_assoc _ Qᵀ Q,hq,Matrix.mul_one,Matrix.mul_assoc,e.2, Matrix.mul_zero]
  have l := H r h (extend_s r s) (A * Qᵀ) (P * B) hh (extend_modes s hs ho) e'
  have eq : P * B * (A * Qᵀ) = P * S * Qᵀ := by
    rw [hd]
    ext j i
    rw [l i j,Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h,Ne.symm]
  have cancel (C : Design m n) : Pᵀ * (P * C * Qᵀ) * Q = C := by
    rw [← Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc Pᵀ, hp, Matrix.one_mul,
      Matrix.mul_assoc, hq, Matrix.mul_one]
  rw [heq] at eq
  exact (cancel (B*A)).symm.trans ((congrArg (fun X => Pᵀ * X * Q) eq).trans (cancel S))

theorem solution : Audit.A10265.claim_9 ↔ Audit.A10265s9.claim_1 := by
  constructor
  · intro first n h m _ hh _ _ _ U V S s A B _ _ _ hs hz ho he _ e β α
    have p := conditional_lift first hh S s hs hz ho he (modeA n h A V) (modeB h m B U) e
    have q := congrArg (fun M => M β α) p
    simpa [Matrix.mul_apply,he,mul_comm] using q
  · intro second n h s A B hh hs e i j
    have hn := Nat.zero_lt_of_lt i.isLt
    have hi : IsOrthogonal n (1 : Design n n) := by simp [IsOrthogonal]
    have hdiag (β α : Fin n) :
        Matrix.diagonal s β α = if β.val = α.val then s α else 0 := by
      by_cases he : β = α
      · simp [he]
      · simp [Matrix.diagonal_apply, he, show β.val ≠ α.val from fun h => he (Fin.ext h)]
    have st : IsFixedPoint n h n (modeA n h A 1) (modeB h n B 1) (Matrix.diagonal s) := by
      simpa [IsFixedPoint,modeA,modeB,atRest,leftF,rightF] using e
    have p := second n h n hn hh hn 1 (Matrix.diagonal s) 1 1 (Matrix.diagonal s)
      s A B rfl hi hi hs.1 (fun α h => ((not_le.mpr α.isLt) h).elim)
      (fun _ _ h => hs.2 h) hdiag (by simp) st j i
    simp only [modeA,modeB,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one] at p
    simpa [Matrix.mul_apply,mul_comm,Fin.ext_iff,eq_comm] using p

end Sub.S10265s9
