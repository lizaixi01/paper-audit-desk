import Mathlib
import Audit.A2916
import Audit.A2916s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s7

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


private theorem flat {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k)
    (i : Fin n) (f : Fin (k-1) → Fin n) :
    degTensor G (headAt hk i f) =
      if ∀ j, f j = i then (G.degree i : ℝ) else 0 := by
  by_cases z : ∀ j, f j = i
  · have eq : headAt hk i f = fun _ => i := by funext j; simp [headAt,z]
    simp [degTensor,eq,z]
  · have ne : ¬∀ b c,headAt hk i f b = headAt hk i f c := by
      intro a
      apply z
      intro j
      rw [← atPos hk i f j,a _ ⟨0,hk⟩]
      simp [headAt]
    simp [degTensor,z,ne]

private theorem fixed {k n : ℕ} (G : KUniformHypergraph k n) (T : Tensor k n)
    (hk : 1 ≤ k) (b : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair hk T b x ↔ x ≠ 0 ∧ ∀ i, b * x i ^ (k-1) = tensorApply hk T x i := by
  unfold IsHEigenpair
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  have expand : tensorApply hk (fun j => b * idTensor k n j - T j) x i =
      tensorApply hk (fun j => b * idTensor k n j - degTensor G j) x i -
      tensorApply hk (fun j => 0 * idTensor k n j - degTensor G j) x i -
      tensorApply hk T x i := by
    unfold tensorApply
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro f _
    ring
  rw [expand,scalarPart,scalarPart]
  constructor <;> intro h <;> linarith

open Audit.A2916s7 hiding laplacianTensor IsHEigenvalue

private theorem shapeSun {k n : ℕ} (G : KUniformHypergraph k n) :
    G.IsSunflower ↔ IsSunflower k n G.edges := by
  let z : Fin k := ⟨0,by have := G.hk;omega⟩
  constructor
  · rintro ⟨f,he⟩
    refine ⟨z,f,f.bijective,?_⟩
    simp only [union_singleton]
    exact he
  · rintro ⟨s,v,b,he⟩
    let σ := Equiv.swap z s
    let e := Equiv.optionCongr ((Equiv.refl (Fin (k-1))).prodCongr σ)
    let p := e.trans (Equiv.ofBijective v b)
    have mid (j : Fin (k-1)) : p (some (j,z)) = v (some (j,s)) := by
      change v (some (j,σ z)) = _
      rw [show σ z = s from Equiv.swap_apply_left _ _]
    have side (j : Fin (k-1)) :
        univ.image (fun i => p (some (j,i))) = univ.image (fun i => v (some (j,i))) := by
      ext u
      rw [mem_image,mem_image]
      constructor
      · rintro ⟨i,_,rfl⟩
        exact ⟨σ i,mem_univ _,rfl⟩
      · rintro ⟨i,_,rfl⟩
        refine ⟨σ.symm i,mem_univ _,?_⟩
        change v (some (j,σ (σ.symm i))) = _
        rw [σ.apply_symm_apply]
    refine ⟨p,?_⟩
    rw [he]
    simp only [union_singleton,side,mid]
    rfl

private theorem sunValue {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k) :
    largestHEigenvalue hk (laplacianTensor G) =
      largestH (Audit.A2916s7.laplacianTensor k n G.edges) := by
  unfold largestHEigenvalue largestH
  apply congrArg sSup
  ext b
  change IsHEigenvalue _ _ b ↔ Audit.A2916s7.IsHEigenvalue _ b
  apply exists_congr
  intro x
  rw [fixed G]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply iff_of_eq
  apply congrArg (fun t => b * x i ^ (k-1) = t)
  unfold tensorApply tAction
  apply sum_congr rfl
  intro f _
  apply congrArg (fun t => t * ∏ j, x (f j))
  change laplacianTensor G (headAt hk i f) = _
  unfold laplacianTensor Audit.A2916s7.laplacianTensor degreeTensor adjacencyTensor adjTensor
  rw [flat,headSet]
  rfl

theorem solution : Audit.A2916.claim_7 ↔ Audit.A2916s7.claim_1 := by
  constructor
  · intro a k hk ev n hn E hu he hs
    let G : KUniformHypergraph k n := ⟨E,hk,hn,hu,he⟩
    obtain ⟨⟨_,b⟩,⟨l,u,q⟩,only⟩ := a G ev ((shapeSun G).mpr hs)
    refine ⟨b,_,⟨l,u⟩,q,(sunValue G _).symm,?_⟩
    exact fun t ht => only t ht.1 ht.2
  · intro a k n G ev hs
    obtain ⟨b,v,⟨l,u⟩,q,w,only⟩ :=
      a k G.hk ev n G.hn G.edges G.uniform G.nonempty_edges ((shapeSun G).mp hs)
    rw [sunValue,w]
    exact ⟨⟨ev,b⟩,⟨l,u,q⟩,fun t lo hi => only t ⟨lo,hi⟩⟩

end Sub.S2916s7
