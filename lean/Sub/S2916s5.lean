import Mathlib
import Audit.A2916
import Audit.A2916s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s5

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

open Audit.A2916s5

private def other {k n : ℕ} (G : KUniformHypergraph k n) : Hyp n k :=
  ⟨G.edges,G.uniform,G.nonempty_edges⟩

private theorem eqValue {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k) (r : ℝ) :
    IsHEigenvalue hk (laplacianTensor G) r ↔ isHL (other G) r :=
  exists_congr (fun x => vectorEq G hk r x)

private theorem topEq {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k) :
    largestHEigenvalue hk (laplacianTensor G) = lamL (other G) := by
  unfold largestHEigenvalue lamL
  apply congrArg sSup
  ext r
  exact eqValue G hk r

private theorem signEq {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 ≤ k) (r : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair hk (signlessLaplacianTensor G) r x ↔
      x ≠ 0 ∧ ∀ i, r * x i ^ (k-1) =
        (G.degree i : ℝ) * x i ^ (k-1) +
          ∑ e ∈ G.edges.filter (fun e => i ∈ e), ∏ u ∈ e.erase i, x u := by
  unfold IsHEigenpair
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  have expand : tensorApply hk (fun j => r * idTensor k n j - signlessLaplacianTensor G j) x i =
      tensorApply hk (fun j => r * idTensor k n j - degTensor G j) x i -
      tensorApply hk (adjTensor G) x i := by
    unfold tensorApply
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro f _
    unfold signlessLaplacianTensor
    ring
  rw [expand, scalarPart, contribution]
  constructor <;> intro h <;> linarith
private theorem eqQ {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k) (r : ℝ) :
    IsHEigenvalue hk (signlessLaplacianTensor G) r ↔ isHQ (other G) r :=
  exists_congr (fun x => signEq G hk r x)

private theorem topQ {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k) :
    largestHEigenvalue hk (signlessLaplacianTensor G) = lamQ (other G) := by
  unfold largestHEigenvalue lamQ
  apply congrArg sSup
  ext r
  exact eqQ G hk r


theorem solution : Audit.A2916.claim_5 ↔ Audit.A2916s5.claim_1 := by
  constructor
  · intro h n k hk hn he T p
    let G : KUniformHypergraph k n := ⟨T.edges,hk,hn,T.uniform,T.nontriv⟩
    obtain ⟨⟨_,b⟩,v⟩ := h G he p
    rw [topEq,topQ] at v
    refine ⟨?_,v⟩
    rcases b with b | ⟨s,t,d,u,o⟩
    · exact .inl b
    · exact .inr ⟨s,t,u,d,o⟩
  · intro h k n G he p
    obtain ⟨b,v⟩ := h n k G.hk G.hn he (other G) p
    rw [topEq,topQ]
    refine ⟨⟨he,?_⟩,v⟩
    rcases b with b | ⟨s,t,u,d,o⟩
    · exact .inl b
    · exact .inr ⟨s,t,d,u,o⟩

end Sub.S2916s5
