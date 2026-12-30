import Mathlib
import Audit.A2670
import Audit.A2670s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2670s6

open Audit.A2670 Audit.A2670s6
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {i j k : ℕ}

private def crit (β μ : ℝ) (D G N : E) : Prop :=
  (∀ W, objN β μ G D N ≤ objN β μ G D W) ↔ N = centerPoint β μ D G

private def tcrit (β μ : ℝ) (D G N : Tensor3 i j k) : Prop :=
  let F := fun W => β * frobNorm3 W ^ 2 + inner3 G (D - W) + μ / 2 * frobNorm3 (D - W) ^ 2
  (∀ W, F N ≤ F W) ↔ N = (1 / (μ + 2 * β)) • (μ • D + G)

private theorem coord (β μ : ℝ) (D G N : E) (e : E ≃ₗ[ℝ] Tensor3 i j k)
    (hi : ∀ x y, inner3 (e x) (e y) = inner ℝ x y) :
    tcrit β μ (e D) (e G) (e N) ↔ crit β μ D G N := by
  have hnorm (x : E) : frobNorm3 (e x)^2 = ‖x‖^2 := by
    rw [frobNorm3, hi, real_inner_self_eq_norm_sq,Real.sq_sqrt (sq_nonneg _)]
  unfold tcrit crit
  dsimp only
  apply iff_congr
  · rw [e.surjective.forall]
    simp only [← map_sub, hi, hnorm,objN]
  · rw [← map_smul,← map_add,← map_smul, e.injective.eq_iff, one_div]
    rfl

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

private noncomputable def line [FiniteDimensional ℝ E] :
    E ≃ₗ[ℝ] Tensor3 (Module.finrank ℝ E) 1 1 :=
  let n := Module.finrank ℝ E
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Tensor3 n 1 1 :=
    { toFun := fun x i _ _ => x i
      invFun := fun a => WithLp.toLp 2 fun i => a i 0 0
      left_inv := fun _ => rfl
      right_inv := by
        intro a
        funext i j k
        rw [Subsingleton.elim j 0,Subsingleton.elim k 0]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (stdOrthonormalBasis ℝ E).repr.toLinearEquiv.trans e

private theorem lineInner [FiniteDimensional ℝ E] (x y : E) :
    inner3 (line x) (line y) = inner ℝ x y := by
  rw [← (stdOrthonormalBasis ℝ E).repr.inner_map_map x y,PiLp.inner_apply]
  simp only [inner3,Fintype.sum_unique,Real.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

private theorem finiteCrit (h : Audit.A2670.claim_6)
    [FiniteDimensional ℝ E] (β μ : ℝ) (hb : 0 ≤ β) (hm : 0 < μ) (D G N : E) :
    crit β μ D G N := by
  apply (coord β μ D G N line lineInner).mp
  have z := (h (Module.finrank ℝ E) 1 1 β μ hb hm (line D) 0 0 (line G) (line N)).2
  simpa only [sub_zero, tcrit] using z

-- A candidate, its data and its multiplier generate a finite-dimensional test space.
private theorem generalCrit (h : Audit.A2670.claim_6) (β μ : ℝ) (hb : 0 ≤ β)
    (hm : 0 < μ) (D G N : E) : crit β μ D G N := by
  let U := Submodule.span ℝ ({D, G, N} : Set E)
  letI : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (by simp)
  let d : U := ⟨D, Submodule.subset_span (by simp)⟩
  let g : U := ⟨G, Submodule.subset_span (by simp)⟩
  let n : U := ⟨N, Submodule.subset_span (by simp)⟩
  constructor
  · intro hmin
    exact congrArg (fun z : U => (z : E))
      ((finiteCrit h β μ hb hm d g n).mp (fun z => hmin z))
  · rintro rfl W
    let V := Submodule.span ℝ ({D, G, W} : Set E)
    letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (by simp)
    let x : V := ⟨D, Submodule.subset_span (by simp)⟩
    let y : V := ⟨G, Submodule.subset_span (by simp)⟩
    let z : V := ⟨W, Submodule.subset_span (by simp)⟩
    exact (finiteCrit h β μ hb hm x y _).mpr rfl z

private theorem complete (β μ : ℝ) (hb : 0 ≤ β) (hm : 0 < μ) (D G N : E) :
    objN β μ G D N = completedObj β μ G D N + constTerm β μ G D := by
  have hc : (μ + 2 * β) * inner ℝ N (centerPoint β μ D G) =
      μ * inner ℝ D N + inner ℝ G N := by
    have hp : 0 < μ + 2 * β := by positivity
    rw [real_inner_comm (centerPoint β μ D G) N, centerPoint, real_inner_smul_left, inner_add_left,
      real_inner_smul_left, mul_inv_cancel_left₀ hp.ne']
  unfold objN completedObj constTerm
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  linarith

private theorem shift (β μ : ℝ) (hb : 0 ≤ β) (hm : 0 < μ) (D G N : E) :
    (∀ W : E, objN β μ G D N ≤ objN β μ G D W) ↔
      (∀ W : E, completedObj β μ G D N ≤ completedObj β μ G D W) := by
  simp_rw [complete β μ hb hm, add_le_add_iff_right]

private theorem boxCrit (h : Audit.A2670s6.claim_1) (β μ : ℝ) (hb : 0 ≤ β)
    (hm : 0 < μ) (D G N : Tensor3 i j k) :
    tcrit β μ D G N ∧
    let F := fun W => β * frobNorm3 W ^ 2 + inner3 G (D - W) + μ / 2 * frobNorm3 (D - W) ^ 2
    let U := (1 / (μ + 2 * β)) • (μ • D + G)
    let H := fun W => (β + μ / 2) * frobNorm3 (W - U) ^ 2
    (∀ W, F N ≤ F W) ↔ (∀ W, H N ≤ H W) := by
  let X := EuclideanSpace ℝ (ix i j k)
  let e : X ≃ₗ[ℝ] Tensor3 i j k := box
  obtain ⟨d,rfl⟩ := e.surjective D
  obtain ⟨g,rfl⟩ := e.surjective G
  obtain ⟨n,rfl⟩ := e.surjective N
  have a := h X 0 d (fun _ => 0) (fun _ => 0) (fun _ => g) (fun _ => g) β μ hm hb
  simp only [sub_zero] at a
  have hnorm (x : X) : frobNorm3 (e x)^2 = ‖x‖^2 := by
    rw [frobNorm3,boxInner,real_inner_self_eq_norm_sq,Real.sq_sqrt (sq_nonneg _)]
  constructor
  · apply (coord β μ d g n e boxInner).mpr
    exact ⟨a.2.2.2.1 n,fun he => he.symm ▸ a.2.2.1⟩
  · dsimp only
    rw [e.surjective.forall,e.surjective.forall]
    have hi (x y : X) : inner3 (e x) (e y) = inner ℝ x y := boxInner x y
    simp only [← map_smul,← map_add,← map_sub,hi,hnorm,one_div]
    exact a.2.1 n

theorem solution : Audit.A2670.claim_6 ↔ Audit.A2670s6.claim_1 := by
  constructor
  · intro h F _ _ t Y X S G M β μ hm hb
    let D := Y - X (t+1) - S (t+1)
    exact ⟨complete β μ hb hm D (G t), shift β μ hb hm D (G t),
      (generalCrit h β μ hb hm D (G t) _).mpr rfl,
      fun x => (generalCrit h β μ hb hm D (G t) x).mp, ⟨_,rfl⟩⟩
  · intro h l m n β μ hb hm Y X S G N
    have c := boxCrit h β μ hb hm (Y-X-S) G N
    exact ⟨c.2,c.1⟩

end Sub.S2670s6
