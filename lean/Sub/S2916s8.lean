import Mathlib
import Audit.A2916
import Audit.A2916s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s8

open Audit.A2916 Finset
open scoped Classical

private def headAt {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) (f : Fin (k-1) → Fin n)
    (j : Fin k) : Fin n :=
  if h : j.val = 0 then i else f ⟨j.val-1,by omega⟩

private theorem atPos {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) (f : Fin (k-1) → Fin n)
    (a : Fin (k-1)) :
    headAt hk i f ⟨a.val+1,by omega⟩ = f a := by
  simp [headAt]

private theorem headSet {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) (f : Fin (k-1) → Fin n) :
    univ.image (headAt hk i f) = insert i (univ.image f) := by
  ext v
  rw [mem_insert,mem_image,mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    unfold headAt
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨_,mem_univ _,rfl⟩
  · rintro (rfl|⟨a,_,rfl⟩)
    · exact ⟨⟨0,hk⟩,mem_univ _,by simp [headAt]⟩
    · exact ⟨_,mem_univ _,atPos hk i f a⟩


private theorem hom {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n) (x : Fin n → ℝ)
    (i : Fin n) (c : ℝ) :
    tensorApply hk T (c • x) i = c ^ (k-1) * tensorApply hk T x i := by
  unfold tensorApply
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  simp only [Pi.smul_apply, smul_eq_mul,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin]
  ring

private theorem topAtTwo {k n : ℕ} (hk : 1 ≤ k) (T : Tensor k n) :
    largestHEigenvalue hk T = 2 ↔
      IsHEigenvalue hk T 2 ∧ ∀ b, IsHEigenvalue hk T b → b ≤ 2 := by
  let S := {r : ℝ | IsHEigenvalue hk T r}
  change sSup S = 2 ↔ _
  constructor
  · intro h
    let B := Metric.sphere (0 : Fin n → ℝ) 1
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    let F (i : Fin n) (p : ℝ × B) :=
      tensorApply hk (fun j => p.1 * idTensor k n j - T j) p.2.val i
    let D := ⋂ i, {p | F i p = 0}
    have closeD : IsClosed D := by
      apply isClosed_iInter
      intro i
      apply isClosed_eq _ continuous_const
      unfold F tensorApply
      apply continuous_finsetSum
      intro f _
      apply Continuous.mul
      · exact (continuous_fst.mul continuous_const).sub continuous_const
      refine continuous_finsetProd (f := fun j (a : ℝ × B) => a.2.val (f j)) univ ?_
      intro j _
      exact (continuous_apply (f j)).comp (continuous_subtype_val.comp continuous_snd)
    have imageD : S = Prod.fst '' D := by
      ext r
      constructor
      · rintro ⟨x,hx,eq⟩
        have mem : ‖x‖⁻¹ • x ∈ B := by
          simpa [B,Metric.mem_sphere] using norm_smul_inv_norm (𝕜 := ℝ) hx
        refine ⟨(r,⟨_,mem⟩),Set.mem_iInter.mpr ?_,rfl⟩
        intro i
        change tensorApply hk (fun j => r * idTensor k n j - T j) (‖x‖⁻¹ • x) i = 0
        rw [hom,eq,mul_zero]
      · rintro ⟨⟨a,x⟩,mem,rfl⟩
        refine ⟨x.val,?_,fun i => Set.mem_iInter.mp mem i⟩
        have hx := x.property
        intro z
        simp [B,Metric.mem_sphere,z] at hx
    have cls : IsClosed S := imageD.symm ▸ isClosedMap_fst_of_compactSpace D closeD
    have ne : S.Nonempty := by
      by_contra contra
      rw [Set.not_nonempty_iff_eq_empty.mp contra, Real.sSup_empty] at h
      norm_num at h
    have bd : BddAbove S := by
      by_contra contra
      rw [Real.sSup_of_not_bddAbove contra] at h
      norm_num at h
    exact ⟨h ▸ cls.csSup_mem ne bd,fun b hb => h ▸ le_csSup bd (show b ∈ S from hb)⟩
  · exact fun ⟨m,p⟩ => IsGreatest.csSup_eq (s := S) (a := 2) ⟨m,fun {_} => p _⟩

open Audit.A2916s8 hiding tensorApply

private def codeV (k : ℕ) : Option (Fin (k-1) × Fin k) ≃ Vertex k where
  toFun u := match u with
    | none => Sum.inr ()
    | some x => Sum.inl x
  invFun u := match u with
    | Sum.inl x => some x
    | Sum.inr _ => none
  left_inv u := by cases u <;> rfl
  right_inv v := by cases v <;> rfl

private theorem center {k : ℕ} (z : Fin k) (hz : z.val = 0) :
    centralEdge k = insert (Sum.inr ()) (univ.image (fun j : Fin (k-1) => Sum.inl (j,z))) := by
  rw [centralEdge,union_singleton]
  apply congrArg (insert (Sum.inr ()))
  ext v
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,s⟩,hs,rfl⟩
    have eq : s = z := Fin.ext (hs.trans hz.symm)
    subst s
    exact ⟨i,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨(j,z),hz,rfl⟩

private theorem uniformSun {k : ℕ} (hk : 3 ≤ k) :
    ∀ e ∈ sunflowerEdges k, e.card = k := by
  intro e m
  let z : Fin k := ⟨0,by omega⟩
  rw [sunflowerEdges,union_singleton,mem_insert] at m
  rcases m with rfl | m
  · rw [center z rfl,card_insert_of_notMem (by simp),
      card_image_of_injective _ (by intro a b he;simpa using he),
      card_univ,Fintype.card_fin]
    omega
  · obtain ⟨j,_,rfl⟩ := mem_image.mp m
    rw [groupEdge,card_image_of_injective _ (by intro a b he;simpa using he),
      card_univ,Fintype.card_fin]

private theorem asSun {k n : ℕ} (G : KUniformHypergraph k n) :
    G.IsSunflower ↔ ∃ p : Vertex k ≃ Fin n, G.edges = (sunflowerEdges k).image (image p) := by
  let z : Fin k := ⟨0,by have := G.hk;omega⟩
  constructor
  · rintro ⟨f,h⟩
    refine ⟨(codeV k).symm.trans f,?_⟩
    rw [h]
    simp only [sunflowerEdges,union_singleton,center z rfl,image_insert,image_image,
      Function.comp_def,groupEdge]
    rfl
  · rintro ⟨p,h⟩
    refine ⟨(codeV k).trans p,?_⟩
    rw [h]
    simp only [sunflowerEdges,union_singleton,center z rfl,image_insert,image_image,
      Function.comp_def,groupEdge]
    rfl

private theorem existsSun {k : ℕ} (hk : 3 ≤ k) :
    ∃ (n : ℕ) (G : KUniformHypergraph k n), G.IsSunflower := by
  let n := Fintype.card (Vertex k)
  let p : Vertex k ≃ Fin n := Fintype.equivFin _
  let E := (sunflowerEdges k).image (image p)
  have size : ∀ e ∈ E, e.card = k := by
    intro e m
    obtain ⟨a,ma,rfl⟩ := mem_image.mp m
    rw [card_image_of_injective _ p.injective]
    exact uniformSun hk a ma
  have he : E.Nonempty :=
    ⟨(centralEdge k).image p,mem_image_of_mem _ (by simp [sunflowerEdges])⟩
  obtain ⟨e,me⟩ := he
  have hn : k ≤ n := by
    rw [← size e me]
    exact card_le_univ e |>.trans_eq (Fintype.card_fin _)
  let G : KUniformHypergraph k n := ⟨E,hk,hn,size,⟨e,me⟩⟩
  exact ⟨n,G,(asSun G).mpr ⟨p,rfl⟩⟩

private theorem degreeSun {k n : ℕ} (G : KUniformHypergraph k n)
    (p : Vertex k ≃ Fin n) (he : G.edges = (sunflowerEdges k).image (image p))
    (i : Vertex k) : G.degree (p i) = vertexDegree k i := by
  unfold KUniformHypergraph.degree KUniformHypergraph.incidentEdges vertexDegree
  rw [he,filter_image,card_image_of_injective _ (image_injective p.injective)]
  apply congrArg card
  ext a
  have m : p i ∈ a.image p ↔ i ∈ a := by
    rw [mem_image]
    exact ⟨fun ⟨j,hj,h⟩ => p.injective h ▸ hj,fun h => ⟨_,h,rfl⟩⟩
  rw [mem_filter,mem_filter,m]

private theorem rowSun {k n : ℕ} (G : KUniformHypergraph k n)
    (p : Vertex k ≃ Fin n) (he : G.edges = (sunflowerEdges k).image (image p))
    (hk : 1 ≤ k) (r : ℝ) (i : Vertex k) (f : Fin (k-1) → Vertex k) :
    let a := headAt hk (p i) (p ∘ f)
    r * idTensor k n a - laplacianTensor G a =
    r * identEntry k i f - lapEntry k i f := by
  have cond : (∀ a b, headAt hk (p i) (p ∘ f) a = headAt hk (p i) (p ∘ f) b) ↔
      ∀ j, f j = i := by
    constructor
    · intro e j
      apply p.injective
      change (p ∘ f) j = _
      rw [← atPos hk (p i) (p ∘ f) j, e _ ⟨0,hk⟩]
      simp [headAt]
    · intro e a b
      simp [headAt,e]
  have carrier : insert (p i) (univ.image (p ∘ f)) ∈ G.edges ↔
      insert i (univ.image f) ∈ sunflowerEdges k := by
    rw [he,image_comp,← image_insert,mem_image]
    exact ⟨fun ⟨e,m,h⟩ => (image_injective p.injective h) ▸ m,fun m => ⟨_,m,rfl⟩⟩
  have d : G.degree (headAt hk (p i) (p ∘ f) ⟨0,hk⟩) = vertexDegree k i := by
    simpa [headAt] using degreeSun G p he i
  dsimp only
  unfold idTensor laplacianTensor degTensor adjTensor identEntry lapEntry diagEntry adjEntry
  simp only [cond,headSet,d,carrier]

private theorem valueSun {k n : ℕ} (G : KUniformHypergraph k n)
    (p : Vertex k ≃ Fin n) (he : G.edges = (sunflowerEdges k).image (image p))
    (hk : 1 ≤ k) (r : ℝ) :
    IsHEigenvalue hk (laplacianTensor G) r ↔ isHEigenvalue k r := by
  have transfer (x : Fin n → ℝ) (i : Vertex k) :
      tensorApply hk (fun a => r * idTensor k n a - laplacianTensor G a) x (p i) =
      Audit.A2916s8.tensorApply k (fun j f => r * identEntry k j f - lapEntry k j f)
        (x ∘ p) i := by
    symm
    unfold tensorApply Audit.A2916s8.tensorApply
    apply Fintype.sum_bijective _ ((Equiv.refl (Fin (k-1))).arrowCongr p).bijective
    intro f
    change (r * identEntry k i f - lapEntry k i f) * (∏ j,x (p (f j))) =
      (r * idTensor k n (headAt hk (p i) (p ∘ f)) -
        laplacianTensor G (headAt hk (p i) (p ∘ f))) * ∏ j,x (p (f j))
    rw [rowSun G p he hk r i f]
  constructor
  · rintro ⟨x,nx,ex⟩
    obtain ⟨a,na⟩ := Function.ne_iff.mp nx
    obtain ⟨j,rfl⟩ := p.surjective a
    exact ⟨x ∘ p,⟨j,na⟩,fun i => (transfer x i).symm.trans (ex (p i))⟩
  · rintro ⟨x,⟨j,nj⟩,ex⟩
    have inv : (x ∘ p.symm) ∘ p = x := by funext i; simp
    refine ⟨x ∘ p.symm,Function.ne_iff.mpr ⟨p j,by simpa using nj⟩,?_⟩
    intro i
    obtain ⟨a,rfl⟩ := p.surjective i
    rw [transfer,inv]
    exact ex a

private theorem equivalentSun {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 ≤ k) (hs : G.IsSunflower) :
    largestHEigenvalue hk (laplacianTensor G) = 2 ↔ isLargestHEigenvalue k 2 := by
  obtain ⟨p,he⟩ := (asSun G).mp hs
  simp only [topAtTwo,valueSun G p he,isLargestHEigenvalue]

theorem solution : Audit.A2916.claim_8 ↔ Audit.A2916s8.claim_1 := by
  constructor
  · intro h k odd hk
    obtain ⟨n,G,hs⟩ := existsSun hk
    exact (equivalentSun G _ hs).mp (h G odd hs)
  · intro h k n G odd hs
    exact (equivalentSun G _ hs).mpr (h k odd G.hk)

end Sub.S2916s8
