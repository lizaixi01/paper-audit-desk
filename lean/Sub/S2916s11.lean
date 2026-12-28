import Mathlib
import Audit.A2916
import Audit.A2916s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s11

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

private theorem weigh {m n : ℕ} (s : Finset (Fin n)) (num : s.card = m)
    (x : Fin n → ℝ) :
    (∑ f : Fin m → Fin n with univ.image f = s,
      1 / (m.factorial : ℝ) * ∏ j, x (f j)) = ∏ u ∈ s, x u := by
  let p : Fin m ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,num])).symm
  let t (a : Fin m ≃ s) (i : Fin m) := (a i).val
  have eq : (∑ a : Fin m ≃ s, (1 / (m.factorial : ℝ)) * ∏ u ∈ s, x u) =
      ∏ u ∈ s, x u := by
    rw [sum_const,card_univ,Fintype.card_equiv p,Fintype.card_fin,nsmul_eq_mul]
    have nonzero : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [← eq]
  symm
  refine Finset.sum_bij (fun a _ => t a) ?_ ?_ ?_ ?_
  · intro a _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    ext u
    rw [mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact (a i).property
    · intro h
      exact ⟨a.symm ⟨u,h⟩,mem_univ _,by simp [t]⟩
  · intro a _ b _ h
    apply Equiv.ext
    intro j
    exact Subtype.ext (congrFun h j)
  · intro f hf
    have img := (mem_filter.mp hf).2
    let g : Fin m → s := fun j => ⟨f j,by rw [← img]; exact mem_image_of_mem _ (mem_univ _)⟩
    have onto : Function.Surjective g := by
      rintro ⟨u,h⟩
      rw [← img] at h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact ⟨i,Subtype.ext hi⟩
    have bij := (Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨onto,by rw [Fintype.card_fin,Fintype.card_coe,num]⟩
    exact ⟨Equiv.ofBijective g bij,mem_univ _,rfl⟩
  · intro a _
    have h := (a.prod_comp (fun u => x u.val)).trans (prod_coe_sort s x)
    exact congrArg (fun v : ℝ => 1 / (m.factorial : ℝ) * v) h.symm

private theorem contribution {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 ≤ k) (i : Fin n) (x : Fin n → ℝ) :
    tensorApply hk (adjTensor G) x i =
      ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ u ∈ e.erase i, x u := by
  let tag (f : Fin (k-1) → Fin n) := insert i (univ.image f)
  let val (f : Fin (k-1) → Fin n) :=
    1 / ((k-1).factorial : ℝ) * ∏ j, x (f j)
  let E := G.edges.filter (fun e => i ∈ e)
  have regroup : tensorApply hk (adjTensor G) x i =
      ∑ f with tag f ∈ E, val f := by
    rw [sum_filter]
    unfold tensorApply
    apply Finset.sum_congr rfl
    intro f _
    change adjTensor G (headAt hk i f) * _ = _
    simp only [adjTensor,headSet,E,mem_filter,tag,mem_insert_self,and_true,val]
    split <;> simp_all only [zero_mul]
  rw [regroup,← sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨mem,hi⟩ := mem_filter.mp he
  have num : (e.erase i).card = k-1 := by rw [card_erase_of_mem hi,G.uniform _ mem]
  have sel : (univ.filter (fun f => tag f = e)) =
      univ.filter (fun f : Fin (k-1) → Fin n => univ.image f = e.erase i) := by
    ext f
    simp only [mem_filter,mem_univ,true_and,tag]
    constructor
    · intro eq
      apply Eq.symm
      apply eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨ne,mem⟩ := mem_erase.mp ha
        rw [← eq] at mem
        exact (mem_insert.mp mem).resolve_left ne
      · exact card_image_le.trans (by rw [card_univ,Fintype.card_fin,num])
    · intro eq
      rw [eq,insert_erase hi]
  rw [sel]
  exact weigh _ num x

private theorem vectorEq {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 ≤ k) (r : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair hk (laplacianTensor G) r x ↔
      x ≠ 0 ∧ ∀ i, r * x i ^ (k-1) =
        (G.degree i : ℝ) * x i ^ (k-1) -
          ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ u ∈ e.erase i, x u := by
  unfold IsHEigenpair
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  have expand : tensorApply hk (fun j => r * idTensor k n j - laplacianTensor G j) x i =
      tensorApply hk (fun j => r * idTensor k n j - degTensor G j) x i +
      tensorApply hk (adjTensor G) x i := by
    unfold tensorApply
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro f _
    unfold laplacianTensor
    ring
  rw [expand, scalarPart, contribution]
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

open Audit.A2916s11

private theorem cycleShape {k n : ℕ} (G : KUniformHypergraph k n) (r : ℕ) :
    G.IsHypercycle r ↔ isHypercycle k r n G.edges := by
  constructor
  · rintro ⟨hr,f,e⟩
    refine ⟨hr,by have := G.hk; omega,f,f.bijective,?_⟩
    simpa only [union_singleton,Equiv.ofBijective_apply] using e
  · rintro ⟨hr,hk,f,hf,e⟩
    refine ⟨hr,Equiv.ofBijective f hf,?_⟩
    simpa only [union_singleton,Equiv.ofBijective_apply] using e

private theorem asCycle {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k) (r : ℝ) :
    IsHEigenvalue hk (laplacianTensor G) r ↔ isHEigenvalue k n G.edges r := by
  apply exists_congr
  intro x
  rw [vectorEq,Function.ne_iff]
  rfl

theorem solution : Audit.A2916.claim_11 ↔ Audit.A2916s11.claim_1 := by
  constructor
  · intro h k r n E hk odd hr hn he hu shape
    let G : KUniformHypergraph k n := ⟨E,hk,hn,hu,he⟩
    obtain ⟨a,b⟩ := (topAtTwo _ _).mp (h G r odd hr ((cycleShape G r).mpr shape))
    exact ⟨(asCycle G _ _).mp a,fun y hy => b _ ((asCycle G _ _).mpr hy)⟩
  · intro h k n G r odd hr shape
    obtain ⟨a,b⟩ := h k r n G.edges G.hk odd hr G.hn G.nonempty_edges G.uniform
      ((cycleShape G r).mp shape)
    apply (topAtTwo _ _).mpr
    exact ⟨(asCycle G _ _).mpr a,fun y hy => b _ ((asCycle G _ _).mp hy)⟩

end Sub.S2916s11
