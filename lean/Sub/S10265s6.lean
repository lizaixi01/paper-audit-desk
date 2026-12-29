import Mathlib
import Audit.A10265
import Audit.A10265s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s6

open Audit.A10265 Audit.A10265s6
open scoped Matrix Matrix.Norms.Elementwise

theorem right_path {a b c : ℕ} {W : ℝ → Design a b} {V : Design a b} {t : ℝ}
    (h : HasDerivAt W V t) (Q : Design b c) :
    HasDerivAt (fun x => W x * Q) (V * Q) t := by
  let R : Design a b →ₗ[ℝ] Design a c :=
    { toFun := fun x => x * Q
      map_add' := fun x y => Matrix.add_mul x y Q
      map_smul' := fun x y => Matrix.smul_mul x y Q }
  exact (LinearMap.toContinuousLinearMap R).hasFDerivAt.comp_hasDerivAt t h

theorem left_path {a b c : ℕ} {W : ℝ → Design b c} {V : Design b c} {t : ℝ}
    (h : HasDerivAt W V t) (Q : Design a b) :
    HasDerivAt (fun x => Q * W x) (Q * V) t := by
  let L : Design b c →ₗ[ℝ] Design a c :=
    { toFun := fun x => Q * x
      map_add' := fun x y => Matrix.mul_add Q x y
      map_smul' := fun x y => Matrix.mul_smul Q x y }
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t h

theorem along_affine {a b : ℕ} (U V : Design a b) :
    HasDerivAt (fun x : ℝ => U + x • V) V 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add U
  rw [one_smul] at h
  exact h

theorem zeroSignal (H : Audit.A10265s6.claim_1) {n m h : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hh : 0 < h) (U : Design m m) (V : Design n n)
    (A : Design h n) (B : Design m h) (hu : ort U) (hv : ort V) :
    rotField U V 1 0 A B := by
  let W := A * Vᵀ
  let T := U * B
  let P := Tᵀ * (0 - T * W)
  let Q := (0 - T * W) * Wᵀ
  let f := fun x : ℝ => W + x • P
  let g := fun x : ℝ => T + x • Q
  have hf (x : ℝ) : f x = f x * V * Vᵀ := by rw [Matrix.mul_assoc,hv.2,Matrix.mul_one]
  have hg (x : ℝ) : g x = U * (Uᵀ * g x) := by rw [← Matrix.mul_assoc,hu.2,Matrix.one_mul]
  have hz : rectDiag m n (fun _ => 0) = 0 := by ext; simp [rectDiag]
  have fa : f 0 * V = A := by simp [f, W, Matrix.mul_assoc, hv.1]
  have gb : Uᵀ * g 0 = B := by simp [g, T, ← Matrix.mul_assoc, hu.1]
  have out := H n h m hn hh hm 1 1 one_pos (by simp) U V hu hv (fun _ => 0)
    (fun _ => le_rfl) (fun _ _ _ => le_rfl) 0 hz.symm 1 0 rfl (by simp)
    f g (fun x => f x * V) (fun x => Uᵀ * g x) hf hg 0
    (by simpa [f,g,P] using along_affine W P)
    (by simpa [f,g,Q] using along_affine T Q)
  have e := (right_path (along_affine W P) V).unique out.1
  have e' := (left_path (along_affine T Q) Uᵀ).unique out.2
  change P * V = _ at e
  change Uᵀ * Q = _ at e'
  rw [fa,gb] at e e'
  simpa [rotField, hv.2, W, T, P, Q] using And.intro e e'

theorem solution : Audit.A10265.claim_6 ↔ Audit.A10265s6.claim_1 := by
  constructor
  · intro first n h m _ _ _ lr τ _ _ U V hu hv s _ _ Z hZ X Y hX hY W T f g hf hg t dw dt
    subst X
    subst Y
    have hu' : ort U := hu
    have hv' : ort V := hv
    have dZ : diagRect Z := by
      intro i j hij
      simp [hZ, rectDiag, hij]
    have e := first n m h U V Z (f t) (g t) hu' hv' dZ
    simp only [rotField, Matrix.mul_one, hv'.2] at e
    have a := right_path dw V
    have b := left_path dt Uᵀ
    have fa : (fun x => W x * V) = f := by
      funext x; rw [hf,Matrix.mul_assoc,hv'.1,Matrix.mul_one]
    have gb : (fun x => Uᵀ * T x) = g := by
      funext x; rw [hg,← Matrix.mul_assoc,hu'.1,Matrix.one_mul]
    rw [fa, Matrix.smul_mul, Matrix.mul_one, hf, hg, e.1] at a
    rw [gb, Matrix.mul_smul, Matrix.mul_one, hf, hg, e.2] at b
    exact ⟨a,b⟩
  · intro second n m h U V Z A B hu hv _
    by_cases hn : n = 0
    · subst n
      have a0 : A = 0 := Subsingleton.elim _ _
      have z0 : Z = 0 := Subsingleton.elim _ _
      simp [rotField, a0, z0]
    by_cases hm : m = 0
    · subst m
      have b0 : B = 0 := Subsingleton.elim _ _
      have z0 : Z = 0 := Subsingleton.elim _ _
      simp [rotField, b0, z0]
    by_cases hh : h = 0
    · subst h
      exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have e := zeroSignal second (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm)
      (Nat.pos_of_ne_zero hh) U V A B hu hv
    have a : (U * B)ᵀ * (U * Z * Vᵀ) * V = Bᵀ * Z := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc _ _ V, Matrix.mul_assoc (U * Z),
        hv.1, Matrix.mul_one, ← Matrix.mul_assoc _ U, Matrix.mul_assoc _ Uᵀ U,
        hu.1, Matrix.mul_one]
    have b : Uᵀ * (U * Z * Vᵀ * (A * Vᵀ)ᵀ) = Z * Aᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc _ V,
        Matrix.mul_assoc (U * Z), hv.1, Matrix.mul_one, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hu.1, Matrix.one_mul]
    simp only [rotField, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_zero,
      Matrix.zero_mul, zero_sub, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at e
    simp only [rotField, Matrix.mul_sub, Matrix.sub_mul, a, b, e.1, e.2, and_self]

end Sub.S10265s6
