import Mathlib
import Audit.A10265
import Audit.A10265s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s4

open Audit.A10265 Audit.A10265s4 Matrix

variable {n m p h : ℕ}

private def columns4 (X : Design n p) (μ : Fin p) : Fin n → ℝ := fun i => X i μ

private theorem corr4 (X : Design n p) (Y : Design m p) (A : Design h n) (B : Design m h) :
    corrRhs21 n h m p (columns4 X) (columns4 Y) A B = Bᵀ * residue X Y (B*A) ∧
    corrRhs32 n h m p (columns4 X) (columns4 Y) A B = residue X Y (B*A) * Aᵀ := by
  have Hi : inputCorr n p (columns4 X) = X*Xᵀ := by ext i j; rfl
  have Ho : ioCorr n m p (columns4 X) (columns4 Y) = Y*Xᵀ := by ext i j; rfl
  simp only [corrRhs21,corrRhs32,residue,Hi,Ho,and_self]

private theorem sum4 (X : Design n p) (Y : Design m p) (Z : Design m n) :
    (∑ μ, (outer m n (columns4 Y μ) (columns4 X μ) - Z * outer n n (columns4 X μ) (columns4 X μ))) =
    (Y-Z*X)*Xᵀ := by
  ext i j
  rw [Matrix.sum_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro μ _
  simp only [Matrix.sub_apply,outer,columns4,Matrix.mul_apply,Matrix.transpose_apply,
    sub_mul,Finset.sum_mul,mul_assoc]

private theorem batch4 (X : Design n p) (Y : Design m p) (A : Design h n) (B : Design m h) :
    batchRhs21 n h m p (columns4 X) (columns4 Y) A B = Bᵀ * ((Y-B*A*X)*Xᵀ) ∧
    batchRhs32 n h m p (columns4 X) (columns4 Y) A B = ((Y-B*A*X)*Xᵀ) * Aᵀ := by
  unfold batchRhs21 batchRhs32
  rw [← Matrix.mul_sum,← Matrix.sum_mul,sum4]
  exact ⟨rfl,rfl⟩

private theorem scale4 {a b : ℕ} (r : ℝ) (hr : 0 < r) (X : Design a b) :
    (1/r) • (r • X) = X := by rw [smul_smul,one_div,inv_mul_cancel₀ hr.ne',one_smul]

private theorem stationary4 (q : Audit.A10265s4.claim_1)
    (X : Design n p) (A : Design h n) (B : Design m h) :
    Bᵀ * residue X (B*A*X) (B*A) = 0 ∧ residue X (B*A*X) (B*A) * Aᵀ = 0 := by
  let Y := B*A*X
  have hz := batch4 X Y A B
  have bb : batchRhs21 n h m p (columns4 X) (columns4 Y) A B = 0 ∧
      batchRhs32 n h m p (columns4 X) (columns4 Y) A B = 0 := by
    rw [hz.1,hz.2]
    simp [Y]
  have path := q n h m p (columns4 X) (columns4 Y) 1 1 one_pos (by simp)
    (fun _ => A) (fun _ => B)
  have obs := path (by
    intro t _
    constructor
    · intro i j
      rw [bb.1,Matrix.zero_apply,mul_zero]
      exact hasDerivAt_const t (A i j)
    · intro i j
      rw [bb.2,Matrix.zero_apply,mul_zero]
      exact hasDerivAt_const t (B i j)) 0 le_rfl
  obtain ⟨h₁,h₂⟩ := corr4 X Y A B
  constructor
  · ext i j
    have left := (obs.1 i j).unique (hasDerivAt_const (0 : ℝ) (A i j))
    rw [inv_one,one_mul,h₁] at left
    exact left
  · ext i j
    have right := (obs.2 i j).unique (hasDerivAt_const (0 : ℝ) (B i j))
    rw [inv_one,one_mul,h₂] at right
    exact right

theorem solution : Audit.A10265.claim_4 ↔ Audit.A10265s4.claim_1 := by
  constructor
  · intro q n h m p x y r τ hr hτ U V flow t ht
    let X : Design n p := fun i μ => x μ i
    let Y : Design m p := fun i μ => y μ i
    have e := q n m h p X Y (U t) (V t) r hr
    dsimp only at e
    rw [scale4 r hr,scale4 r hr] at e
    have h₁ := batch4 X Y (U t) (V t)
    have h₂ := corr4 X Y (U t) (V t)
    have u : batchRhs21 n h m p x y (U t) (V t) = corrRhs21 n h m p x y (U t) (V t) :=
      h₁.1.trans (e.1.trans h₂.1.symm)
    have v : batchRhs32 n h m p x y (U t) (V t) = corrRhs32 n h m p x y (U t) (V t) :=
      h₁.2.trans (e.2.trans h₂.2.symm)
    rw [hτ,inv_inv,← u,← v]
    exact flow t ht
  · intro q n m h p X Y A B r hr
    have h₀ := stationary4 q X A B
    have splitting :
        residue X Y (B*A) = (Y-B*A*X)*Xᵀ + residue X (B*A*X) (B*A) := by
      rw [residue,residue,Matrix.sub_mul]
      abel
    dsimp only
    rw [scale4 r hr,scale4 r hr,splitting,Matrix.mul_add,Matrix.add_mul,h₀.1,h₀.2,add_zero,add_zero]
    exact ⟨rfl,rfl⟩

end Sub.S10265s4
