import Mathlib
import Audit.A2670
import Audit.A2670s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2670s2

open Audit.A2670 Audit.A2670s2
variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {i j k : ℕ}

private noncomputable def residual (D : E →ₗ[ℝ] G) (A : G →ₗ[ℝ] E)
    (μ : ℝ) (X B : E) (C F : G) (Z : E) : E :=
  μ • X + μ • A F + B - A C - (μ • Z + μ • A (D Z))

-- Restrict the two quadratic terms to Z + t • U, retaining both the linear and quadratic terms.
private theorem diff (D : E →ₗ[ℝ] G) (A : G →ₗ[ℝ] E)
    (ha : ∀ x y, inner ℝ (D x) y = inner ℝ x (A y))
    (μ : ℝ) (X B : E) (C F : G) (Z U : E) (t : ℝ) :
    zwObjective D μ X B C F (Z + t • U) - zwObjective D μ X B C F Z =
      - inner ℝ (residual D A μ X B C F Z) U * t +
      μ * (‖U‖^2 + ‖D U‖^2) / 2 * t^2 := by
  have sq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : H) :
      ‖t • x‖ ^ 2 = t^2 * ‖x‖^2 := by rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  unfold zwObjective residual
  rw [map_add, map_smul, ← sub_sub X Z (t • U), add_sub_right_comm (D Z) (t • D U) F,
    norm_sub_sq_real (X - Z) (t • U), norm_add_sq_real (D Z - F) (t • D U), sq, sq]
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left,inner_sub_right,
    inner_add_right,real_inner_smul_right]
  have h (y : G) : inner ℝ y (D U) = inner ℝ (A y) U := by
    rw [real_inner_comm (D U),ha,real_inner_comm]
  simp only [h]
  ring

-- The tensor theorem on the one-entry tensor detects the linear coefficient.
private theorem scalarNecessary (h : Audit.A2670.claim_2) (b r : ℝ) (hr : 0 < r)
    (hc : ∀ t : ℝ, 0 ≤ -b * t + r / 2 * t^2) : b = 0 := by
  have hp := (h 1 1 1 r hr 0 0 (by simp [innerBlock,inner3]) 0
    (fun _ _ _ => b) 0 0 0).mp
  have hm : (fun _ _ _ => b : Tensor3 1 1 1) = 0 := by
    suffices hh : 0 = (fun _ _ _ => b : Tensor3 1 1 1) from hh.symm
    simp only [LinearMap.zero_apply,smul_zero,zero_add,sub_zero] at hp
    apply hp
    intro W
    have ht := hc (W 0 0 0)
    simp [innerBlock,inner3,frobNorm3,frobNormBlock, Real.sq_sqrt (mul_self_nonneg _),
      Fintype.sum_unique,Fin.default_eq_zero]
    nlinarith
  exact congrArg (fun x => x 0 0 0) hm
private theorem necessary (h : Audit.A2670.claim_2)
    (D : E →ₗ[ℝ] G) (A : G →ₗ[ℝ] E)
    (ha : ∀ x y, inner ℝ (D x) y = inner ℝ x (A y))
    (μ : ℝ) (X B : E) (C F : G) (Z : E) (hp : 0 < μ)
    (hm : ∀ W : E, zwObjective D μ X B C F Z ≤ zwObjective D μ X B C F W) :
    μ • Z + μ • A (D Z) = μ • X + μ • A F + B - A C := by
  let U := residual D A μ X B C F Z
  suffices hz : U = 0 from (sub_eq_zero.mp hz).symm
  by_contra hne
  have hr : 0 < μ * (‖U‖^2 + ‖D U‖^2) :=
    mul_pos hp (add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hne) _) (sq_nonneg _))
  have hi := scalarNecessary h (inner ℝ U U) _ hr fun t => by
    rw [← diff D A ha μ X B C F Z U t]
    exact sub_nonneg.mpr (hm _)
  exact hne (inner_self_eq_zero.mp hi)

private theorem suff (D : E →ₗ[ℝ] G) (A : G →ₗ[ℝ] E)
    (ha : ∀ x y, inner ℝ (D x) y = inner ℝ x (A y))
    (μ : ℝ) (X B : E) (C F : G) (Z : E) (hp : 0 < μ)
    (he : μ • Z + μ • A (D Z) = μ • X + μ • A F + B - A C) (W : E) :
    zwObjective D μ X B C F Z ≤ zwObjective D μ X B C F W := by
  have hd := diff D A ha μ X B C F Z (W-Z) 1
  have hz : residual D A μ X B C F Z = 0 := sub_eq_zero.mpr he.symm
  rw [one_smul,add_sub_cancel,hz,inner_zero_left,neg_zero,zero_mul,zero_add] at hd
  rw [← sub_nonneg,hd]
  positivity
private abbrev ix (i j k : ℕ) := Fin i × Fin j × Fin k
private noncomputable def box : EuclideanSpace ℝ (ix i j k) ≃ₗ[ℝ] Tensor3 i j k where
  toFun x a b c := x (a,b,c)
  invFun x := WithLp.toLp 2 fun z => x z.1 z.2.1 z.2.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem boxInner (x y : EuclideanSpace ℝ (ix i j k)) :
    inner3 (box x) (box y) = inner ℝ x y := by
  rw [PiLp.inner_apply]
  unfold ix
  simp only [Fintype.sum_prod_type,Real.inner_apply,inner3,mul_comm]
  rfl


private noncomputable def block :
    EuclideanSpace ℝ (Fin 3 × ix i j k) ≃ₗ[ℝ] Block3 i j k where
  toFun x d a b c := x (d,a,b,c)
  invFun x := WithLp.toLp 2 fun z => x z.1 z.2.1 z.2.2.1 z.2.2.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem blockInner (x y : EuclideanSpace ℝ (Fin 3 × ix i j k)) :
    innerBlock (block x) (block y) = inner ℝ x y := by
  rw [PiLp.inner_apply]
  unfold ix
  simp only [Fintype.sum_prod_type,Real.inner_apply,innerBlock,inner3,mul_comm]
  rfl

private theorem gIff [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (h : Audit.A2670s2.claim_1) (D : E →ₗ[ℝ] G) (A : G →ₗ[ℝ] E)
    (ha : ∀ x y, inner ℝ (D x) y = inner ℝ x (A y))
    (μ : ℝ) (X B : E) (C F : G) (Z : E) (hp : 0 < μ) :
    (∀ W : E, zwObjective D μ X B C F Z ≤ zwObjective D μ X B C F W) ↔
    μ • Z + μ • A (D Z) = μ • X + μ • A F + B - A C :=
  ⟨h E G D A ha μ 0 (fun _ => X) (fun _ => B) (fun _ => C) (fun _ => F) Z hp,
   suff D A ha μ X B C F Z hp⟩
private theorem transfer [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (h : Audit.A2670s2.claim_1) (e : E ≃ₗ[ℝ] Tensor3 i j k) (f : G ≃ₗ[ℝ] Block3 i j k)
    (hi : ∀ x y, inner3 (e x) (e y) = inner ℝ x y)
    (hf : ∀ x y, innerBlock (f x) (f y) = inner ℝ x y)
    (μ : ℝ) (hp : 0 < μ)
    (Dw : Tensor3 i j k →ₗ[ℝ] Block3 i j k)
    (Adj : Block3 i j k →ₗ[ℝ] Tensor3 i j k)
    (ha : ∀ x y, innerBlock (Dw x) y = inner3 x (Adj y))
    (X B : Tensor3 i j k) (F C : Block3 i j k) (Z : Tensor3 i j k) :
    let obj := fun W => inner3 B (X - W) + innerBlock C (Dw W - F) +
      μ / 2 * (frobNorm3 (X - W)^2 + frobNormBlock (Dw W - F)^2)
    (∀ W, obj Z ≤ obj W) ↔ μ • Z + μ • Adj (Dw Z) = μ • X + μ • Adj F + B - Adj C := by
  let D : E →ₗ[ℝ] G := f.symm.toLinearMap.comp (Dw.comp e.toLinearMap)
  let A : G →ₗ[ℝ] E := e.symm.toLinearMap.comp (Adj.comp f.toLinearMap)
  have hd (x : E) : Dw (e x) = f (D x) := by simp [D]
  have had (y : G) : Adj (f y) = e (A y) := by simp [A]
  have ha' (x : E) (y : G) : inner ℝ (D x) y = inner ℝ x (A y) := by
    rw [← hf, ← hi, ← hd, ← had, ha]
  have hn (x : E) : frobNorm3 (e x)^2 = ‖x‖^2 := by
    rw [frobNorm3,hi,real_inner_self_eq_norm_sq,Real.sq_sqrt (sq_nonneg _)]
  have hb (y : G) : frobNormBlock (f y)^2 = ‖y‖^2 := by
    rw [frobNormBlock,hf,real_inner_self_eq_norm_sq,Real.sq_sqrt (sq_nonneg _)]
  obtain ⟨x,rfl⟩ := e.surjective X
  obtain ⟨b,rfl⟩ := e.surjective B
  obtain ⟨v,rfl⟩ := f.surjective F
  obtain ⟨c,rfl⟩ := f.surjective C
  obtain ⟨z,rfl⟩ := e.surjective Z
  dsimp only
  rw [e.surjective.forall]
  simp only [hd, had, ← map_sub, ← map_smul, ← map_add, hi, hf, hn, hb, e.injective.eq_iff]
  simpa only [zwObjective, map_smul] using gIff h D A ha' μ x b c v z hp
theorem solution : Audit.A2670.claim_2 ↔ Audit.A2670s2.claim_1 := by
  constructor
  · intro h E G _ _ _ _ _ _ D A ha μ n X B C F Z hp
    exact necessary h D A ha μ (X (n+1)) (B n) (C n) (F n) Z hp
  · intro h l m n
    exact transfer h box block boxInner blockInner

end Sub.S2670s2
