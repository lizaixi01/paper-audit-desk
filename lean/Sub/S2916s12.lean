import Mathlib
import Audit.A2916
import Audit.A2916s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s12

open Audit.A2916 Audit.A2916s12 Finset
open scoped Classical

private def headAt {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) (f : Fin (k-1) → Fin n)
    (j : Fin k) : Fin n :=
  if h : j.val = 0 then i else f ⟨j.val-1,by omega⟩

private theorem atPos {k n : ℕ} (hk : 1 ≤ k) (i : Fin n) (f : Fin (k-1) → Fin n)
    (a : Fin (k-1)) :
    headAt hk i f ⟨a.val+1,by omega⟩ = f a := by
  simp [headAt]

private theorem scalarPart {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 ≤ k) (i : Fin n) (x : Fin n → ℝ) (r : ℝ) :
    tensorApply hk (fun j => r * idTensor k n j - degTensor G j) x i =
      r * x i ^ (k-1) - (G.degree i : ℝ) * x i ^ (k-1) := by
  let a : Fin (k-1) → Fin n := fun _ => i
  unfold tensorApply
  change (∑ f, (r * idTensor k n (headAt hk i f) - degTensor G (headAt hk i f)) *
    ∏ j, x (f j)) = _
  rw [Finset.sum_eq_single a]
  · have h : headAt hk i a = fun _ => i := by
      funext j
      simp [headAt,a]
    simp [h,idTensor,degTensor,a,sub_mul]
  · intro f _ ne
    have bad : ¬∀ b c, headAt hk i f b = headAt hk i f c := by
      intro all
      apply ne
      funext j
      rw [← atPos hk i f j,all _ ⟨0,hk⟩]
      simp [headAt,a]
    simp [idTensor,degTensor,bad]
  · simp

private theorem intervals {m r : ℕ} (s : Fin r)
    (a : Fin (m+1) → Fin (r*m+1)) (ha : ∀ j, (a j).val = s.val*m+j.val) :
    univ.image a = hyperEdge m r s := by
  ext t
  simp only [mem_image,mem_univ,true_and,hyperEdge,mem_filter]
  constructor
  · rintro ⟨j,rfl⟩
    rw [ha]
    omega
  · rintro ⟨u,v⟩
    refine ⟨⟨t.val - s.val*m, by omega⟩,Fin.ext ?_⟩
    rw [ha]
    exact Nat.add_sub_of_le u

private theorem pathShape {m n r : ℕ} (G : KUniformHypergraph (m+1) n) (hr : 0 < r) :
    G.IsHyperpath r ↔ IsHyperpath m r G.edges := by
  let edgeIx (s : Fin r) (j : Fin (m+1)) : Fin (r*m+1) :=
    ⟨s.val*m+j.val, by have := Nat.mul_le_mul_right m s.isLt;rw [Nat.succ_mul] at this;omega⟩
  have edgesEq : univ.image (fun s => univ.image (edgeIx s)) = hyperEdges m r := by
    apply image_congr
    intro s _
    exact intervals s (edgeIx s) (fun _ => rfl)
  constructor
  · rintro ⟨_,f,he⟩
    refine ⟨f.symm,?_⟩
    rw [he,← edgesEq,image_image]
    apply image_congr
    intro s _
    simp only [Function.comp_apply,image_image]
    apply image_congr
    intro j _
    exact f.symm_apply_apply (edgeIx s j)
  · rintro ⟨f,he⟩
    refine ⟨hr,f.symm,?_⟩
    apply image_injective (image_injective f.injective)
    rw [he,← edgesEq,image_image]
    apply image_congr
    intro s _
    simp only [Function.comp_apply,image_image]
    apply image_congr
    intro j _
    exact (f.apply_symm_apply (edgeIx s j)).symm

private theorem diag {m n : ℕ} (G : KUniformHypergraph (m+1) n)
    (a : Fin (m+1) → Fin n) : diagEntry m n G.edges a = degTensor G a := by
  unfold diagEntry degTensor
  split
  · rename_i h
    rw [sum_eq_single (a 0)]
    · rw [if_pos (fun j => h j 0)]
      rfl
    · intro b _ ne
      exact if_neg (fun e => ne (e 0).symm)
    · simp
  · rename_i h
    exact sum_eq_zero (fun b _ => if_neg (fun e => h (fun i j => (e i).trans (e j).symm)))

private theorem action {m n : ℕ} (G : KUniformHypergraph (m+1) n)
    (x : Fin n → ℝ) (i : Fin n) :
    tensorAct m n (lapEntry m n G.edges) x i =
    tensorApply (by omega) (laplacianTensor G) x i := by
  unfold tensorAct tensorApply
  apply sum_congr rfl
  intro g _
  let p := (Fin.cons i g : Fin (m+1) → Fin n)
  have ep : (fun j : Fin (m+1) => if h : j.val = 0 then i else g ⟨j.val-1,by omega⟩) = p := by
    funext j
    cases j using Fin.cases with
    | zero => simp [p]
    | succ j => simp [p]
  rw [ep]
  unfold lapEntry laplacianTensor
  rw [diag]
  rfl

private theorem asPath {m n : ℕ} (G : KUniformHypergraph (m+1) n)
    (hk : 1 ≤ m+1) (b : ℝ) :
    IsHEigenvalue hk (laplacianTensor G) b ↔ IsHEigenvalueLap m n G.edges b := by
  apply exists_congr
  intro x
  unfold IsHEigenpair
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [action]
  have expand : tensorApply hk (fun j => b * idTensor (m+1) n j - laplacianTensor G j) x i =
      tensorApply hk (fun j => b * idTensor (m+1) n j - degTensor G j) x i -
      tensorApply hk (fun j => 0 * idTensor (m+1) n j - degTensor G j) x i -
      tensorApply hk (laplacianTensor G) x i := by
    unfold tensorApply
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro f _
    ring
  rw [expand, scalarPart,scalarPart,Nat.add_sub_cancel]
  constructor <;> intro h <;> linarith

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

theorem solution : Audit.A2916.claim_12 ↔ Audit.A2916s12.claim_1 := by
  constructor
  · intro h m r n E hm odd hr hn _ he hu shape
    let G : KUniformHypergraph (m+1) n := ⟨E,by omega,hn,hu,he⟩
    obtain ⟨a,b⟩ := (topAtTwo _ _).mp (h G r odd hr ((pathShape G (by omega)).mpr shape))
    exact ⟨(asPath G _ _).mp a,fun y hy => b _ ((asPath G _ _).mpr hy)⟩
  · intro h k n G r odd hr shape
    have hk := G.hk
    have hn := G.hn
    cases k with
    | zero => omega
    | succ m =>
      obtain ⟨a,b⟩ := h m r n G.edges (by omega) odd hr hn (by omega) G.nonempty_edges
        G.uniform ((pathShape G (by omega)).mp shape)
      apply (topAtTwo _ _).mpr
      exact ⟨(asPath G _ _).mpr a,fun y hy => b _ ((asPath G _ _).mp hy)⟩

end Sub.S2916s12
