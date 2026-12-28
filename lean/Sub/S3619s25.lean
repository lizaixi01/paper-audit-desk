import Mathlib
import Audit.A3619
import Audit.A3619s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s25

open Audit.A3619 Audit.A3619s25

private def bestPoint {E : Type} [NormedAddCommGroup E] (X : Set E) (u v : E) : Prop :=
  v ∈ X ∧ ∀ z ∈ X, ‖u-v‖ ≤ ‖u-z‖

private theorem nearest {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {u v : E} (h : bestPoint X u v) :
    ‖u - v‖ = ⨅ w : X, ‖u - w.val‖ := by
  have : Nonempty X := ⟨⟨v,h.1⟩⟩
  apply le_antisymm (le_ciInf (f := fun w : X => ‖u - w.val‖) fun w => h.2 w.val w.property)
  apply ciInf_le (f := fun w : X => ‖u - w.val‖) _ ⟨v,h.1⟩
  exact ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩

private theorem best {n} {S : Set (EuclideanSpace ℝ (Fin n))} (ne : S.Nonempty)
    (cl : IsClosed S) (cv : Convex ℝ S) (u : EuclideanSpace ℝ (Fin n)) :
    bestPoint S u (proj n S ne cl cv u) := by
  obtain ⟨hv,eq⟩ := Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex ne cl.isComplete cv u)
  refine ⟨hv,fun z hz => ?_⟩
  unfold proj
  rw [eq]
  apply ciInf_le (f := fun w : S => ‖u - w.val‖) _ ⟨z,hz⟩
  exact ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩

private theorem uniq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (cv : Convex ℝ X) {u v w : E} (a : bestPoint X u v) (b : bestPoint X u w) :
    v = w := by
  have av := (norm_eq_iInf_iff_real_inner_le_zero cv a.1).mp (nearest a) w b.1
  have bw := (norm_eq_iInf_iff_real_inner_le_zero cv b.1).mp (nearest b) v a.1
  have neg : inner ℝ (v-w) (v-w) ≤ 0 := by
    have eq : v-w = (u-w) - (u-v) := by abel
    calc
      _ = inner ℝ ((u-w) - (u-v)) (v-w) := by rw [← eq]
      _ ≤ 0 := by
        rw [inner_sub_left]
        rw [← neg_sub v w,inner_neg_right] at av
        linarith
  rw [real_inner_self_eq_norm_sq] at neg
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v-w)]))

private abbrev U (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev W (n : ℕ) := Fin n → ℝ
private noncomputable def L (n : ℕ) : U n ≃L[ℝ] W n := EuclideanSpace.equiv _ _
private noncomputable def R (n : ℕ) := (L n).symm

private theorem LR {n} (x : W n) : L n (R n x) = x := (L n).apply_symm_apply x
private theorem RL {n} (x : U n) : R n (L n x) = x := (L n).symm_apply_apply x

private theorem mulL {n} (x y : U n) : claimDot (L n x) (L n y) = inner ℝ x y := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  rfl

private theorem mulR {n} (x y : W n) : inner ℝ (R n x) (R n y) = claimDot x y := by
  rw [← mulL,LR,LR]

private theorem normL {n} (x : U n) : claimNorm (L n x) = ‖x‖ := by
  unfold claimNorm
  rw [mulL,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

private theorem normR {n} (x : W n) : ‖R n x‖ = claimNorm x := by
  rw [← normL,LR]

private theorem gradL {n} {f : W n → ℝ} {x d : W n} :
    claimSubgradient f x d ↔ IsSubgradient (fun u => f (L n u)) (R n x) (R n d) := by
  constructor
  · intro h z
    have eq := h (L n z)
    have sd : z - R n x = R n (L n z - x) := by rw [map_sub,RL]
    simpa only [LR,sd,mulR] using eq
  · intro h z
    have eq := h (R n z)
    simp only [LR,← map_sub,mulR] at eq
    exact eq

private theorem gradR {n} {f : U n → ℝ} {x d : U n} :
    IsSubgradient f x d ↔ claimSubgradient (fun u => f (R n u)) (L n x) (L n d) := by
  rw [gradL]
  simp only [RL]

private theorem projectL {n} {S : Set (W n)} {x p : W n} (h : claimProjection S x p) :
    bestPoint ((L n) ⁻¹' S) (R n x) (R n p) := by
  refine ⟨by simpa only [Set.mem_preimage,LR] using h.1,?_⟩
  intro y hy
  have hle := h.2 (L n y) hy
  rw [← map_sub,normR,← show R n (L n y) = y from RL y,← map_sub,normR]
  exact hle

private theorem projectR {n} {S : Set (U n)} {x p : U n} (h : bestPoint S x p) :
    claimProjection ((R n) ⁻¹' S) (L n x) (L n p) := by
  refine ⟨by simpa only [Set.mem_preimage,RL] using h.1,?_⟩
  intro y hy
  have hle := h.2 (R n y) hy
  rw [← map_sub,normL,← show L n (R n y) = y from LR y,← map_sub,normL]
  exact hle

private theorem convexSet {n} {X : Set (W n)} : claimConvexSet X ↔ Convex ℝ X := by
  constructor
  · intro h x hx y hy a b ha hb e
    have hb' : 1 - a = b := by linarith
    simpa only [hb'] using h x hx y hy a ha (by linarith)
  · intro h x hx y hy t ht h1
    exact h hx hy ht (by linarith : 0 ≤ 1-t) (by ring)

private theorem convexFn {n} {f : W n → ℝ} : claimConvexFn f ↔ ConvexOn ℝ Set.univ f := by
  constructor
  · intro h
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb e
    have hb' : 1 - a = b := by linarith
    simpa only [hb',smul_eq_mul] using h x y a ha (by linarith)
  · intro h x y t ht h1
    exact h.2 (Set.mem_univ x) (Set.mem_univ y) ht (by linarith : 0 ≤ 1-t) (by ring)

private theorem mixL {m n} (s : Fin m → U n) :
    L n (∑ j, (1/(m:ℝ)) • s j) = claimAverage (fun j => L n (s j)) := by
  rw [← Finset.smul_sum,map_smul,map_sum]
  ext i
  simp [claimAverage,Finset.sum_apply]

private theorem mixR {m n} (s : Fin m → W n) :
    (∑ j, (1/(m:ℝ)) • R n (s j)) = R n (claimAverage s) := by
  apply (L n).injective
  rw [mixL,LR]
  simp only [LR]

theorem solution : Audit.A3619.claim_25 ↔ Audit.A3619s25.claim_1 := by
  constructor
  · rintro H n m hm X cv cl ⟨z,δ,hδ,inside,ball⟩ ⟨B,p,bounded⟩ f cf x x0 d α ha div sq sub stepX
    let Y := fun i => (L n) ⁻¹' X i
    let F := fun i (u : U n) => f i (L n u)
    let V := fun k (_ : Fin m) => R n (claimAverage (fun j => x j k))
    let s := fun k i => R n (x i k)
    have ini (i) : s 0 i ∈ Y i := by simpa only [s,Y,Set.mem_preimage,LR] using x0 i
    have ne (i) : (Y i).Nonempty := ⟨_,ini i⟩
    have closed (i) : IsClosed (Y i) := (cl i).preimage (L n).continuous
    have convex (i) : Convex ℝ (Y i) :=
      ((convexSet.mp (cv i)).linear_preimage (L n).toLinearEquiv.toLinearMap)
    have hF (i) : ConvexOn ℝ Set.univ (F i) :=
      (convexFn.mp (cf i)).comp_linearMap (L n).toLinearEquiv.toLinearMap
    have interior (u) (hu : ‖u - R n z‖ ≤ δ) (i) : u ∈ Y i := by
      apply ball (L n u) _ i
      rw [← show L n (R n z) = z from LR z,← map_sub,normL]
      exact hu
    have ht (i) (u) (mem : u ∈ Y i) : ‖u‖ ≤ B := by
      rw [← normL]
      exact bounded i _ mem
    have iter (k i) : s (k+1) i = proj n (Y i) (ne i) (closed i) (convex i)
        (V k i - α k • R n (d i k)) := by
      have hp := projectL (stepX i k)
      rw [map_sub,map_smul] at hp
      exact uniq (convex i) hp (best (ne i) (closed i) (convex i) _)
    obtain ⟨w,⟨hw,mn⟩,lim⟩ := H n m hm Y ne closed convex F (fun _ _ _ => 1/(m:ℝ)) α s V
      (fun k i => R n (d i k)) hF ⟨R n z,δ,hδ,interior⟩ ⟨B,p,ht⟩ (fun _ _ _ => rfl)
      ha ini (fun k _ => (mixR (fun j => x j k)).symm) (fun k i => gradL.mp (sub i k)) iter
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => (ha k).le)).mpr div) sq
    refine ⟨L n w,⟨fun i => Set.mem_iInter.mp hw i,?_⟩,?_⟩
    · intro v hv
      have hv' : R n v ∈ ⋂ i, Y i := Set.mem_iInter.mpr fun i => by
        simpa only [Y,Set.mem_preimage,LR] using hv i
      simpa only [F,LR] using mn (R n v) hv'
    · intro i
      have ht' := tendsto_iff_norm_sub_tendsto_zero.mp (lim i)
      simpa only [s,← normL,map_sub,LR] using ht'
  · rintro H n m hm X ne cl cv f a α x v d cf ⟨z,δ,hδ,ball⟩ ⟨B,p,bounded⟩ ha hp ini hv sub stepX div sq
    let Y := fun i => (R n) ⁻¹' X i
    let F := fun i (u : W n) => f i (R n u)
    let s := fun i k => L n (x k i)
    have convex (i) : claimConvexSet (Y i) :=
      convexSet.mpr ((cv i).linear_preimage (R n).toLinearEquiv.toLinearMap)
    have closed (i) : IsClosed (Y i) := (cl i).preimage (R n).continuous
    have hF (i) : claimConvexFn (F i) :=
      convexFn.mpr ((cf i).comp_linearMap (R n).toLinearEquiv.toLinearMap)
    have int (u) (hu : claimNorm (u-L n z) ≤ δ) : u ∈ claimInter Y := by
      apply ball (R n u)
      rw [← show R n (L n z) = z from RL z,← map_sub,normR]
      exact hu
    have ht (i) (u) (mem : u ∈ Y i) : claimNorm u ≤ B := by
      rw [← normR]
      exact bounded i _ mem
    have avgEq (k i) : claimAverage (fun j => s j k) = L n (v k i) := by
      rw [hv]
      simp only [ha]
      exact (mixL (x k)).symm
    have hg (i k) : claimSubgradient (F i) (claimAverage (fun j => s j k)) (L n (d k i)) := by
      rw [avgEq k i]
      exact gradR.mp (sub k i)
    have iter (i k) : claimProjection (Y i)
        (claimAverage (fun j => s j k) - α k • L n (d k i)) (s i (k+1)) := by
      have he := best (ne i) (cl i) (cv i) (v k i - α k • d k i)
      rw [← stepX k i] at he
      rw [avgEq k i,← map_smul,← map_sub]
      exact projectR he
    obtain ⟨w,⟨hw,mn⟩,lim⟩ := H n m hm Y convex closed
      ⟨L n z,δ,hδ,int _ (by simp [claimNorm,claimDot,hδ.le]),int⟩ ⟨B,p,ht⟩ F hF s
      (fun i => by simpa only [s,Y,Set.mem_preimage,RL] using ini i)
      (fun i k => L n (d k i)) α hp
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => (hp k).le)).mp div) sq hg iter
    refine ⟨R n w,⟨Set.mem_iInter.mpr (fun i => hw i),?_⟩,?_⟩
    · intro u hu
      have hu' : L n u ∈ claimInter Y := fun i => by
        simpa only [Y,Set.mem_preimage,RL] using Set.mem_iInter.mp hu i
      simpa only [F,RL] using mn (L n u) hu'
    · intro i
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa only [s,← normR,map_sub,RL] using lim i

end Sub.S3619s25
