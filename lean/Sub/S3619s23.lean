import Mathlib
import Audit.A3619
import Audit.A3619s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3619s23

open Audit.A3619 Audit.A3619s23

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

private theorem mulL {n} (x y : U n) : dot (L n x) (L n y) = inner ℝ x y := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  rfl

private theorem mulR {n} (x y : W n) : inner ℝ (R n x) (R n y) = dot x y := by
  rw [← mulL,LR,LR]

private theorem normL {n} (x : U n) : Audit.A3619s23.eNorm (L n x) = ‖x‖ := by
  change Real.sqrt (dot (L n x) (L n x)) = ‖x‖
  rw [mulL,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

private theorem normR {n} (x : W n) : ‖R n x‖ = Audit.A3619s23.eNorm x := by
  rw [← normL,LR]

private theorem gradL {n} {f : W n → ℝ} {x d : W n} :
    isSubgrad f x d ↔ IsSubgradient (fun u => f (L n u)) (R n x) (R n d) := by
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
    IsSubgradient f x d ↔ isSubgrad (fun u => f (R n u)) (L n x) (L n d) := by
  rw [gradL]
  simp only [RL]

private theorem projectL {n} {S : Set (W n)} {x p : W n} (h : isProj S x p) :
    bestPoint ((L n) ⁻¹' S) (R n x) (R n p) := by
  refine ⟨by simpa only [Set.mem_preimage,LR] using h.1,?_⟩
  intro y hy
  have hle := h.2 (L n y) hy
  unfold eDist at hle
  rw [← map_sub,normR,← show R n (L n y) = y from RL y,← map_sub,normR]
  exact hle

private theorem projectR {n} {S : Set (U n)} {x p : U n} (h : bestPoint S x p) :
    isProj ((R n) ⁻¹' S) (L n x) (L n p) := by
  refine ⟨by simpa only [Set.mem_preimage,RL] using h.1,?_⟩
  intro y hy
  have hle := h.2 (R n y) hy
  unfold eDist
  rw [← map_sub,normL,← show L n (R n y) = y from LR y,← map_sub,normL]
  exact hle

private def flipW {m} (a : ℕ → Fin m → Fin m → ℝ) : Fin m → Fin m → ℕ → ℝ :=
  fun i j k => a k i j

private theorem edges {m} (a : ℕ → Fin m → Fin m → ℝ) :
    infEdge a = infOften (flipW a) := by
  funext j i
  apply propext
  constructor
  · intro h N
    obtain ⟨k,hk,hN⟩ := h.exists_gt N
    exact ⟨k,hN.le,hk⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨k,hN,hk⟩ := h (N+1)
    exact ⟨k,hk,hN⟩

theorem solution : Audit.A3619.claim_23 ↔ Audit.A3619s23.claim_1 := by
  constructor
  · rintro H n m _ hm X f a α x d _ cf ⟨η,p,t,wr⟩ ⟨row,col⟩ g
      ⟨B,pos,bd⟩ ⟨S,ne,⟨cl,cv⟩,eq⟩ ⟨M,mp,bound⟩ ha ini sub hx sq i
    let Y := (L n) ⁻¹' S
    let F := fun j (u : U n) => f j (L n u)
    let b := fun k j l => a j l k
    let s := fun k j => R n (x j k)
    let v := fun k j => R n (mix a x j k)
    let y := fun k => R n (average x k)
    have ini' (j) : s 0 j ∈ Y := by
      simpa only [s,Y,Set.mem_preimage,LR,eq] using ini j
    have non : Y.Nonempty := ⟨_,ini' i⟩
    have closed : IsClosed Y := cl.preimage (L n).continuous
    have convex : Convex ℝ Y := cv.linear_preimage (L n).toLinearEquiv.toLinearMap
    have hF (j) : ConvexOn ℝ Set.univ (F j) :=
      ConvexOn.comp_linearMap (cf j) (L n).toLinearEquiv.toLinearMap
    have hM (j) (u) (mem : u ∈ Y) (d') (hs : IsSubgradient (F j) u d') : ‖d'‖ ≤ M := by
      rw [← normL]
      apply bound j (L n u)
      · rw [eq];exact mem
      · apply gradL.mpr
        rw [RL,RL]
        exact hs
    have iter (k j) : s (k+1) j = proj n Y non closed convex
        (v k j - α k • R n (d j k)) := by
      have hp := projectL (hx j k)
      rw [eq,map_sub,map_smul] at hp
      exact uniq convex hp (best non closed convex _)
    have out := H n m hm Y non closed convex F b α s v (fun k j => R n (d j k)) y
      hF ⟨M,mp,hM⟩ ⟨η,p,t,fun k j => (wr j j k).1,fun k j l => (wr j l k).2⟩
      (fun k j => (row j k).1) (fun k j => (row j k).2) (fun k j => col j k)
      (by rw [edges];exact g) ⟨B,pos,by
        rw [edges]
        intro j l h k
        obtain ⟨r,lo,hi,hv⟩ := bd j l h k
        exact ⟨r,lo,by omega,hv⟩⟩ ha ini'
      (by intros; simp [v,mix,map_sum,map_smul];rfl)
      (fun k j => gradL.mp (sub j k)) iter
      (by intro k; simp [y,average,avg,s,map_sum,map_smul]) sq i
    simpa only [s,y,← map_sub,normR] using out
  · rintro H n m hm X ne cl cv f a α x v d y cf ⟨M,p,bound⟩ ⟨η,hη,t,l,u⟩ nn r c g
      ⟨B,pos,bd⟩ ha ini hv sub hx hy sq i
    by_cases hd : n = 0
    · subst n
      have eq : (fun k => α (k+1) * ‖x (k+1) i - y (k+1)‖) = fun _ => (0:ℝ) := by
        funext k
        simp [Subsingleton.elim (x (k+1) i) (y (k+1))]
      rw [eq]
      exact summable_zero
    let Y := (R n) ⁻¹' X
    let F := fun i (u : W n) => f i (R n u)
    let s := fun j k => L n (x k j)
    have ini' (j) : s j 0 ∈ Y := by simpa only [s,Y,Set.mem_preimage,RL] using ini j
    have non : Y.Nonempty := ⟨_,ini' i⟩
    have cc : isClosedConvex Y :=
      ⟨cl.preimage (R n).continuous,cv.linear_preimage (R n).toLinearEquiv.toLinearMap⟩
    have hF (j) : convexFunc (F j) := (cf j).comp_linearMap (R n).toLinearEquiv.toLinearMap
    have hM (j) (z g') (mem : z ∈ Y) (hs : isSubgrad (F j) z g') : Audit.A3619s23.eNorm g' ≤ M := by
      rw [← normR]
      apply bound j (R n z) mem
      apply gradR.mpr
      rw [LR,LR]
      exact hs
    have est (j k) : mix (flipW a) s j k = L n (v k j) := by
      rw [hv,map_sum]
      simp only [map_smul]
      rfl
    have avgEq (k) : average s k = L n (y k) := by
      rw [hy]
      simp [average,s,avg,map_smul,map_sum]
    have hg (j k) : isSubgrad (F j) (mix (flipW a) s j k) (L n (d k j)) := by
      rw [est]
      exact gradR.mp (sub k j)
    have iter (j k) : isProj Y (mix (flipW a) s j k - α k • L n (d k j)) (s j (k+1)) := by
      have he := best ne cl cv (v k j - α k • d k j)
      rw [← hx k j] at he
      rw [est,← map_smul,← map_sub]
      exact projectR he
    rw [edges] at g bd
    have out := H n m (Nat.pos_of_ne_zero hd) hm (fun _ => Y) F (flipW a) α s
      (fun j k => L n (d k j)) (fun _ => ⟨non,cc⟩) hF
      ⟨η,hη,t,fun j l' k => ⟨l k j,u k j l'⟩⟩
      ⟨fun j k => ⟨nn k j,r k j⟩,fun j k => c k j⟩ g ⟨B,pos,by
        intro j l' h k
        obtain ⟨r',lo,hi,hv'⟩ := bd j l' h k
        exact ⟨r',lo,by omega,hv'⟩⟩
      ⟨Y,non,cc,fun _ => rfl⟩ ⟨M,p,hM⟩ ha ini' hg iter sq i
    simp only [avgEq] at out
    simpa only [s,← map_sub,normL] using out

end Sub.S3619s23
