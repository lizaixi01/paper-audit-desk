import Mathlib
import Audit.A4360

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7393

open Audit.A4360
open scoped BigOperators Matrix

variable {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]

lemma fb_vecMul_mul {m n o : Type} [Fintype m] [Fintype n] [Fintype o]
    (v : m → ℝ) (M : Matrix m n ℝ) (N : Matrix n o ℝ) :
    (v ᵥ* M) ᵥ* N = v ᵥ* (M * N) := by
  ext j
  rw [Matrix.vecMul_apply, Matrix.vecMul_apply]
  have h : (M * N).col j = M *ᵥ N.col j := rfl
  rw [h, Matrix.dotProduct_mulVec]

lemma fb_D_succ (K : Matrix S S ℝ) (ρ : S → ℝ) (n : ℕ) :
    MatrixDistAt K ρ (n+1) = MatrixDistAt K ρ n ᵥ* K := by
  simp only [MatrixDistAt, pow_succ]
  rw [fb_vecMul_mul]

lemma fb_vecMul_apply' (v : S → ℝ) (K : Matrix S S ℝ) (s : S) :
    (v ᵥ* K) s = ∑ t, v t * K t s := by
  rw [Matrix.vecMul_apply]
  rfl

lemma fb_K_nonneg (M : MDPStruct S A) (π : S → A → ℝ) (hπ : IsPolicyFamily π) :
    ∀ s s', 0 ≤ PolicyKernelMatrix M π s s' := by
  intro s s'
  exact Finset.sum_nonneg fun a _ => mul_nonneg ((hπ s).1 a) (M.trans_nonneg s a s')

lemma fb_K_row (M : MDPStruct S A) (π : S → A → ℝ) (hπ : IsPolicyFamily π) (s : S) :
    ∑ s', PolicyKernelMatrix M π s s' = 1 := by
  have h1 : ∀ a, ∑ s', π s a * M.trans s a s' = π s a := by
    intro a
    rw [← Finset.mul_sum, M.trans_sum, mul_one]
  simp only [PolicyKernelMatrix]
  rw [Finset.sum_comm]
  calc ∑ a, ∑ s', π s a * M.trans s a s' = ∑ a, π s a := Finset.sum_congr rfl fun a _ => h1 a
    _ = 1 := (hπ s).2

lemma fb_D_zero (K : Matrix S S ℝ) (ρ : S → ℝ) : MatrixDistAt K ρ 0 = ρ := by
  simp [MatrixDistAt]

lemma fb_D_nonneg (K : Matrix S S ℝ) (ρ : S → ℝ)
    (hK : ∀ s t, 0 ≤ K s t) (hρ : ∀ s, 0 ≤ ρ s) :
    ∀ n s, 0 ≤ MatrixDistAt K ρ n s := by
  intro n
  induction n with
  | zero => intro s; rw [fb_D_zero]; exact hρ s
  | succ n ih =>
      intro s
      rw [fb_D_succ, fb_vecMul_apply']
      exact Finset.sum_nonneg fun t _ => mul_nonneg (ih t) (hK t s)

lemma fb_D_sum (K : Matrix S S ℝ) (ρ : S → ℝ)
    (hK : ∀ s t, 0 ≤ K s t) (hKrow : ∀ t, ∑ s, K t s = 1) (hρsame : ∀ s, 0 ≤ ρ s) (hρ : ∑ s, ρ s = 1) :
    ∀ n, ∑ s, MatrixDistAt K ρ n s = 1 := by
  intro n
  induction n with
  | zero => rw [fb_D_zero]; exact hρ
  | succ n ih =>
      rw [fb_D_succ]
      calc ∑ s, (MatrixDistAt K ρ n ᵥ* K) s
          = ∑ s, ∑ t, MatrixDistAt K ρ n t * K t s := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [fb_vecMul_apply']
        _ = ∑ t, ∑ s, MatrixDistAt K ρ n t * K t s := Finset.sum_comm
        _ = ∑ t, MatrixDistAt K ρ n t * ∑ s, K t s := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ t, MatrixDistAt K ρ n t * 1 := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [hKrow t]
        _ = 1 := by simpa using ih
lemma fb_D_le_one (K : Matrix S S ℝ) (ρ : S → ℝ)
    (hK : ∀ s t, 0 ≤ K s t) (hKrow : ∀ t, ∑ s, K t s = 1) (hρ0 : ∀ s, 0 ≤ ρ s) (hρ : ∑ s, ρ s = 1) (n : ℕ) (s : S) :
    MatrixDistAt K ρ n s ≤ 1 := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun s => MatrixDistAt K ρ n s)
      (fun i _ => fb_D_nonneg K ρ hK hρ0 n i) (Finset.mem_univ s)
  rw [fb_D_sum K ρ hK hKrow hρ0 hρ n] at h
  simpa using h

lemma fb_bellman_sum (M : MDPStruct S A) (π : S → A → ℝ) (Qhat : S → A → ℝ) (γ : ℝ) (s : S) :
    ∑ a, π s a * Bellman M π γ Qhat s a
      = (∑ a, π s a * M.reward s a)
        + γ * ∑ t, PolicyKernelMatrix M π s t * (∑ a, π t a * Qhat t a) := by
  have h1 : ∀ a, π s a * Bellman M π γ Qhat s a
      = π s a * M.reward s a + γ * ∑ t, π s a * (M.trans s a t * (∑ a', π t a' * Qhat t a')) := by
    intro a
    simp only [Bellman, PolicyExp]
    rw [mul_add]
    congr 1
    rw [mul_left_comm, Finset.mul_sum]
  have h2 : ∑ a, ∑ t, π s a * (M.trans s a t * (∑ a', π t a' * Qhat t a'))
      = ∑ t, PolicyKernelMatrix M π s t * (∑ a', π t a' * Qhat t a') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [PolicyKernelMatrix]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  calc ∑ a, π s a * Bellman M π γ Qhat s a
      = ∑ a, (π s a * M.reward s a + γ * ∑ t, π s a * (M.trans s a t * (∑ a', π t a' * Qhat t a'))) :=
          Finset.sum_congr rfl fun a _ => h1 a
    _ = ∑ a, π s a * M.reward s a
          + γ * ∑ a, ∑ t, π s a * (M.trans s a t * (∑ a', π t a' * Qhat t a')) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ a, π s a * M.reward s a
          + γ * ∑ t, PolicyKernelMatrix M π s t * (∑ a', π t a' * Qhat t a') := by
          rw [h2]

lemma fb_V_eq (M : MDPStruct S A) (π β : S → A → ℝ) (Qhat : S → A → ℝ) (γ α : ℝ)
    (hQ : ∀ s a, Qhat s a = Bellman M π γ Qhat s a - α * ((π s a - β s a) / β s a)) (s : S) :
    (∑ a, π s a * Qhat s a)
      = ((∑ a, π s a * M.reward s a) - α * (∑ a, π s a * ((π s a - β s a) / β s a)))
        + γ * ∑ t, PolicyKernelMatrix M π s t * (∑ a, π t a * Qhat t a) := by
  have hα : ∑ a, π s a * (α * ((π s a - β s a) / β s a))
      = α * ∑ a, π s a * ((π s a - β s a) / β s a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  calc ∑ a, π s a * Qhat s a
      = ∑ a, π s a * (Bellman M π γ Qhat s a - α * ((π s a - β s a) / β s a)) :=
          Finset.sum_congr rfl fun a _ => by rw [hQ s a]
    _ = ∑ a, π s a * Bellman M π γ Qhat s a
          - ∑ a, π s a * (α * ((π s a - β s a) / β s a)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
    _ = ((∑ a, π s a * M.reward s a) - α * (∑ a, π s a * ((π s a - β s a) / β s a)))
          + γ * ∑ t, PolicyKernelMatrix M π s t * (∑ a, π t a * Qhat t a) := by
          rw [fb_bellman_sum, hα]
          ring

lemma fb_D_summable (K : Matrix S S ℝ) (ρ : S → ℝ)
    (hK : ∀ s t, 0 ≤ K s t) (hKrow : ∀ t, ∑ s, K t s = 1) (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∑ s, ρ s = 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    Summable (fun n => γ ^ n * MatrixDistAt K ρ n s) := by
  apply Summable.of_norm_bounded (g := fun n => γ ^ n) (summable_geometric_of_lt_one hγ0 hγ1)
  intro n
  have h0 : 0 ≤ MatrixDistAt K ρ n s := fb_D_nonneg K ρ hK hρ0 n s
  have h1 : MatrixDistAt K ρ n s ≤ 1 := fb_D_le_one K ρ hK hKrow hρ0 hρ1 n s
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ0, abs_of_nonneg h0]
  simpa using mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ0 n)

lemma fb_occ_eq (K : Matrix S S ℝ) (ρ : S → ℝ)
    (hK : ∀ s t, 0 ≤ K s t) (hKrow : ∀ t, ∑ s, K t s = 1) (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∑ s, ρ s = 1)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (s : S) :
    (∑' n, γ ^ n * MatrixDistAt K ρ n s)
      = ρ s + γ * ∑ t, (∑' n, γ ^ n * MatrixDistAt K ρ n t) * K t s := by
  have hsum : ∀ t, Summable (fun n => γ ^ n * MatrixDistAt K ρ n t) :=
    fun t => fb_D_summable K ρ hK hKrow hρ0 hρ1 γ hγ0.le hγ1 t
  have hstep : ∀ n, γ ^ (n+1) * MatrixDistAt K ρ (n+1) s
      = γ * (γ ^ n * ∑ t, MatrixDistAt K ρ n t * K t s) := by
    intro n
    rw [pow_succ, fb_D_succ, fb_vecMul_apply']
    ring
  have hfun : (fun n => γ ^ n * ∑ t, MatrixDistAt K ρ n t * K t s)
      = fun n => ∑ t, K t s * (γ ^ n * MatrixDistAt K ρ n t) := by
    funext n
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  calc ∑' n, γ ^ n * MatrixDistAt K ρ n s
      = γ ^ 0 * MatrixDistAt K ρ 0 s + ∑' n, γ ^ (n+1) * MatrixDistAt K ρ (n+1) s :=
          (hsum s).tsum_eq_zero_add
    _ = ρ s + ∑' n, γ * (γ ^ n * ∑ t, MatrixDistAt K ρ n t * K t s) := by
          rw [pow_zero, one_mul, fb_D_zero]
          congr 1
          exact tsum_congr hstep
    _ = ρ s + γ * ∑' n, γ ^ n * ∑ t, MatrixDistAt K ρ n t * K t s := by
          rw [tsum_mul_left]
    _ = ρ s + γ * ∑ t, (∑' n, γ ^ n * MatrixDistAt K ρ n t) * K t s := by
          congr 2
          rw [hfun, Summable.tsum_finsetSum (fun t _ => Summable.mul_left (K t s) (hsum t))]
          exact Finset.sum_congr rfl fun t _ => by rw [tsum_mul_left]; ring

lemma fb_occ_dot (K : Matrix S S ℝ) (ρ w : S → ℝ)
    (hK : ∀ s t, 0 ≤ K s t) (hKrow : ∀ t, ∑ s, K t s = 1) (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∑ s, ρ s = 1)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∑ s, (∑' n, γ ^ n * MatrixDistAt K ρ n s) * w s
      = ∑' n, γ ^ n * ∑ s, MatrixDistAt K ρ n s * w s := by
  have hsum : ∀ t, Summable (fun n => γ ^ n * MatrixDistAt K ρ n t) :=
    fun t => fb_D_summable K ρ hK hKrow hρ0 hρ1 γ hγ0.le hγ1 t
  have hinter := Summable.tsum_finsetSum (s := Finset.univ)
      (f := fun s n => w s * (γ ^ n * MatrixDistAt K ρ n s))
      (fun s _ => Summable.mul_left (w s) (hsum s))
  calc ∑ s, (∑' n, γ ^ n * MatrixDistAt K ρ n s) * w s
      = ∑ s, ∑' n, w s * (γ ^ n * MatrixDistAt K ρ n s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [mul_comm, tsum_mul_left]
    _ = ∑' n, ∑ s, w s * (γ ^ n * MatrixDistAt K ρ n s) := by
          simpa using hinter.symm
    _ = ∑' n, γ ^ n * ∑ s, MatrixDistAt K ρ n s * w s := by
          apply tsum_congr
          intro n
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring

lemma fb_algebra (K : Matrix S S ℝ) (ρ w V occ : S → ℝ) (γ : ℝ)
    (hocc : ∀ s, occ s = ρ s + γ * ∑ t, occ t * K t s)
    (hV : ∀ s, V s = w s + γ * ∑ t, K s t * V t) :
    ∑ s, ρ s * V s = ∑ s, occ s * w s := by
  have hρ : ∀ s, ρ s = occ s - γ * ∑ t, occ t * K t s := fun s => by linarith [hocc s]
  have hw : ∀ s, w s = V s - γ * ∑ t, K s t * V t := fun s => by linarith [hV s]
  have hmid : ∑ s, (∑ t, occ t * K t s) * V s = ∑ s, occ s * ∑ t, K s t * V t := by
    calc ∑ s, (∑ t, occ t * K t s) * V s
        = ∑ s, ∑ t, (occ t * K t s) * V s := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ t, ∑ s, (occ t * K t s) * V s := Finset.sum_comm
      _ = ∑ t, occ t * ∑ s, K t s * V s := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s, occ s * ∑ t, K s t * V t := by
            exact Finset.sum_congr rfl fun s _ => rfl
  have h1 : ∑ s, ρ s * V s = ∑ s, occ s * V s - γ * ∑ s, occ s * ∑ t, K s t * V t := by
    calc ∑ s, ρ s * V s
        = ∑ s, (occ s - γ * ∑ t, occ t * K t s) * V s := by
            exact Finset.sum_congr rfl fun s _ => by rw [hρ s]
      _ = ∑ s, occ s * V s - γ * ∑ s, (∑ t, occ t * K t s) * V s := by
            have hp : ∀ s, (occ s - γ * ∑ t, occ t * K t s) * V s
                = occ s * V s - γ * ((∑ t, occ t * K t s) * V s) := fun s => by ring
            simp only [hp]
            rw [Finset.sum_sub_distrib]
            congr 1
            rw [Finset.mul_sum]
      _ = ∑ s, occ s * V s - γ * ∑ s, occ s * ∑ t, K s t * V t := by
            rw [hmid]
  have h2 : ∑ s, occ s * w s = ∑ s, occ s * V s - γ * ∑ s, occ s * ∑ t, K s t * V t := by
    calc ∑ s, occ s * w s
        = ∑ s, occ s * (V s - γ * ∑ t, K s t * V t) := by
            exact Finset.sum_congr rfl fun s _ => by rw [hw s]
      _ = ∑ s, occ s * V s - γ * ∑ s, occ s * ∑ t, K s t * V t := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ => ?_
            ring
  rw [h1, h2]

lemma fb_objective_eq (K : Matrix S S ℝ) (ρ r c V : S → ℝ) (γ α : ℝ)
    (hK : ∀ s t, 0 ≤ K s t) (hKrow : ∀ t, ∑ s, K t s = 1)
    (hρ0 : ∀ s, 0 ≤ ρ s) (hρ1 : ∑ s, ρ s = 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hV : ∀ s, V s = (r s - α * c s) + γ * ∑ t, K s t * V t) :
    MatrixDiscountedReturn γ K ρ r - α * (1 / (1 - γ)) * ∑ s, MatrixOccupancy γ K ρ s * c s
      = ∑ s, ρ s * V s := by
  have hocc : ∀ s, (∑' n, γ ^ n * MatrixDistAt K ρ n s)
      = ρ s + γ * ∑ t, (∑' n, γ ^ n * MatrixDistAt K ρ n t) * K t s :=
    fun s => fb_occ_eq K ρ hK hKrow hρ0 hρ1 γ hγ0 hγ1 s
  have hdotr := fb_occ_dot K ρ r hK hKrow hρ0 hρ1 γ hγ0 hγ1
  have hpen : ∑ s, MatrixOccupancy γ K ρ s * c s
      = (1 - γ) * ∑ s, (∑' n, γ ^ n * MatrixDistAt K ρ n s) * c s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [MatrixOccupancy]
    ring
  have h1γ : (1 : ℝ) - γ ≠ 0 := by linarith
  have hret : MatrixDiscountedReturn γ K ρ r
      = ∑' n, γ ^ n * ∑ s, MatrixDistAt K ρ n s * r s := rfl
  calc MatrixDiscountedReturn γ K ρ r - α * (1 / (1 - γ)) * ∑ s, MatrixOccupancy γ K ρ s * c s
      = (∑' n, γ ^ n * ∑ s, MatrixDistAt K ρ n s * r s)
          - α * (1 / (1 - γ)) * ((1 - γ) * ∑ s, (∑' n, γ ^ n * MatrixDistAt K ρ n s) * c s) := by
          rw [hret, hpen]
    _ = (∑ s, (∑' n, γ ^ n * MatrixDistAt K ρ n s) * r s)
          - α * (∑ s, (∑' n, γ ^ n * MatrixDistAt K ρ n s) * c s) := by
          rw [mul_assoc]
          have h2 : (1 / (1 - γ)) * ((1 - γ) * ∑ s, (∑' n, γ ^ n * MatrixDistAt K ρ n s) * c s)
              = ∑ s, (∑' n, γ ^ n * MatrixDistAt K ρ n s) * c s := by
            rw [← mul_assoc, one_div, inv_mul_cancel₀ h1γ, one_mul]
          rw [h2, ← hdotr]
    _ = ∑ s, (∑' n, γ ^ n * MatrixDistAt K ρ n s) * (r s - α * c s) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s, ρ s * V s :=
          (fb_algebra K ρ (fun s => r s - α * c s) V _ γ hocc hV).symm

theorem solution : Audit.A4360.claim_1 := by
  intro S A _ _ _ _ _ M β πstar ρ γ α
  intro hβ hβpos hρ0 hρ1 hγ0 hγ1 hex QhatOf hQ
  have key : ∀ π : S → A → ℝ, IsPolicyFamily π →
      ∑ s, ρ s * PolicyExp (π s) (QhatOf π s) = CQLPenalizedObjectiveMatrix M π β ρ γ α := by
    intro π hπ
    have hK : ∀ s t, 0 ≤ PolicyKernelMatrix M π s t := fb_K_nonneg M π hπ
    have hKrow : ∀ t, ∑ s, PolicyKernelMatrix M π t s = 1 := fb_K_row M π hπ
    have hV : ∀ s, (∑ a, π s a * QhatOf π s a)
        = ((∑ a, π s a * M.reward s a) - α * (∑ a, π s a * ((π s a - β s a) / β s a)))
          + γ * ∑ t, PolicyKernelMatrix M π s t * (∑ a, π t a * QhatOf π t a) :=
      fun s => fb_V_eq M π β (QhatOf π) γ α (fun s a => hQ π hπ s a) s
    have hmain := fb_objective_eq (PolicyKernelMatrix M π) ρ
      (fun s => ∑ a, π s a * M.reward s a) (CQLStatePenalty π β)
      (fun s => ∑ a, π s a * QhatOf π s a) γ α hK hKrow hρ0 hρ1 hγ0 hγ1 hV
    calc ∑ s, ρ s * PolicyExp (π s) (QhatOf π s)
        = ∑ s, ρ s * (∑ a, π s a * QhatOf π s a) := rfl
      _ = CQLPenalizedObjectiveMatrix M π β ρ γ α := hmain.symm
  constructor
  · intro h
    exact ⟨h.1, fun q hq => by dsimp only; rw [← key q hq, ← key πstar h.1]; exact h.2 q hq⟩
  · intro h
    exact ⟨h.1, fun q hq => by dsimp only; rw [key q hq, key πstar h.1]; exact h.2 q hq⟩

end Sub.S7393
