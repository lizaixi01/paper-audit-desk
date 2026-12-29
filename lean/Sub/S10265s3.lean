import Mathlib
import Audit.A10265
import Audit.A10265s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s3

open Audit.A10265 Audit.A10265s3
open scoped Matrix Matrix.Norms.Elementwise

noncomputable def samples {n p : ℕ} (X : Design n p) (μ : Fin p) : Design n 1 :=
  fun i _ => X i μ

theorem sample_loss {n m h p : ℕ} (X : Design n p) (Y : Design m p)
    (A : Design h n) (B : Design m h) :
    batchLoss n h m p (samples X) (samples Y) A B = dataLoss X Y A B := by
  unfold batchLoss squaredNorm networkOutput dataLoss errSq ips
  rw [Finset.sum_comm]
  simp only [Matrix.sub_apply, Matrix.mul_apply, samples, pow_two]

theorem sample_residue {n m h p : ℕ} (X : Design n p) (Y : Design m p)
    (A : Design h n) (B : Design m h) :
    (∑ μ, errorOuter n h m (samples X μ) (samples Y μ) A B) =
    residue X Y (B * A) := by
  unfold residue errorOuter networkOutput
  rw [← Matrix.mul_assoc]
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, samples, Finset.sum_sub_distrib]

theorem grad_scale {n m : ℕ} (r : ℝ) (hr : 0 < r) (G D : Design n m) :
    -2/r * ips (r • G) D = -2 * ips G D := by
  have e : ips (r • G) D = r * ips G D := by
    simp [ips, Finset.mul_sum, mul_assoc]
  rw [e]
  field_simp

theorem along_single {n m : ℕ} (A : Design n m) (i : Fin n) (j : Fin m) (t : ℝ) :
    perturb n m A i j t = A + t • Matrix.single i j (1 : ℝ) := by
  ext a b
  simp [perturb, Matrix.single_apply, eq_comm]

theorem single_dot {n m : ℕ} (G : Design n m) (i : Fin n) (j : Fin m) :
    ips G (Matrix.single i j 1) = G i j := by
  simp [ips, Matrix.single_apply, ite_and]

theorem to_directions {n m : ℕ} (f : Design n m → ℝ) (A G : Design n m)
    (hf : Differentiable ℝ f)
    (hp : ∀ i j, deriv (fun t => f (perturb n m A i j t)) 0 = -2 * G i j)
    (D : Design n m) :
    HasDerivAt (fun t : ℝ => f (A + t • D)) (-2 * ips G D) 0 := by
  have step (E : Design n m) :
      HasDerivAt (fun t : ℝ => f (A + t • E)) (fderiv ℝ f A E) 0 := by
    have w := ((hasDerivAt_id' (0 : ℝ)).smul_const E).const_add A
    have v : HasFDerivAt f (fderiv ℝ f A) (A + (0 : ℝ) • E) := by
      simpa using (hf A).hasFDerivAt
    rw [one_smul] at w
    exact v.comp_hasDerivAt 0 w
  have hs (i : Fin n) (j : Fin m) : fderiv ℝ f A (Matrix.single i j 1) = -2 * G i j := by
    simpa only [along_single, (step (Matrix.single i j 1)).deriv] using hp i j
  have lin : fderiv ℝ f A D = -2 * ips G D := by
    calc
      _ = fderiv ℝ f A (∑ i, ∑ j, Matrix.single i j (D i j)) :=
        congrArg _ (Matrix.matrix_eq_sum_single D)
      _ = _ := by
        simp only [map_sum, ips, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have e : Matrix.single i j (D i j) = D i j • Matrix.single i j (1 : ℝ) := by
          simp [Matrix.smul_single]
        rw [e, map_smul, hs, smul_eq_mul]
        ring
  rw [← lin]
  exact step D

theorem gradient_forms {n m h p : ℕ} (X : Design n p) (Y : Design m p)
    (A : Design h n) (B : Design m h) (r : ℝ) :
    (batchUpdateW21 n h m p (samples X) (samples Y) A B r =
       printedUpdateW21 n h m p (samples X) (samples Y) A B r ∧
     batchUpdateW32 n h m p (samples X) (samples Y) A B r =
       printedUpdateW32 n h m p (samples X) (samples Y) A B r) ↔
    ((∀ i j, -(r / 2) * deriv (fun t => dataLoss X Y (perturb h n A i j t) B) 0 =
      r * (Bᵀ * residue X Y (B * A)) i j) ∧
     (∀ i j, -(r / 2) * deriv (fun t => dataLoss X Y A (perturb m h B i j t)) 0 =
      r * (residue X Y (B * A) * Aᵀ) i j)) := by
  unfold batchUpdateW21 batchUpdateW32 printedUpdateW21 printedUpdateW32
  rw [← Matrix.mul_sum, ← Matrix.sum_mul, sample_residue]
  rw [← and_congr Matrix.ext_iff Matrix.ext_iff]
  simp only [Matrix.smul_apply, smul_eq_mul, gradW21, gradW32,
    Matrix.of_apply, partialW21, partialW32, sample_loss]

theorem loss_diff {n m h p : ℕ} (X : Design n p) (Y : Design m p)
    (A : Design h n) (B : Design m h) :
    Differentiable ℝ (fun C => dataLoss X Y C B) ∧
    Differentiable ℝ (fun C => dataLoss X Y A C) := by
  simp only [dataLoss, errSq, ips, Matrix.sub_apply, Matrix.mul_apply]
  constructor <;> fun_prop

theorem solution : Audit.A10265.claim_3 ↔ Audit.A10265s3.claim_1 := by
  constructor
  · intro h1 n h m p x y A B r
    let X : Design n p := fun i μ => x μ i 0
    let Y : Design m p := fun i μ => y μ i 0
    have hx : x = samples X := by
      funext μ
      ext i j
      fin_cases j
      rfl
    have hy : y = samples Y := by
      funext μ
      ext i j
      fin_cases j
      rfl
    rw [hx, hy, gradient_forms]
    constructor
    · intro i j
      have q := (h1 n m h p X Y A B (Matrix.single i j 1) 0 1 one_pos).1
      simp only [along_single]
      rw [q.deriv, one_smul, single_dot]
      ring
    · intro i j
      have q := (h1 n m h p X Y A B 0 (Matrix.single i j 1) 1 one_pos).2
      simp only [along_single]
      rw [q.deriv, one_smul, single_dot]
      ring
  · intro h2 n m h p X Y A B D F r hr
    have hp := (gradient_forms X Y A B 1).mp (h2 n h m p (samples X) (samples Y) A B 1)
    dsimp only
    rw [grad_scale r hr, grad_scale r hr]
    constructor
    · apply to_directions _ _ _ (loss_diff X Y A B).1
      intro i j
      linarith only [hp.1 i j]
    · apply to_directions _ _ _ (loss_diff X Y A B).2
      intro i j
      linarith only [hp.2 i j]

end Sub.S10265s3
