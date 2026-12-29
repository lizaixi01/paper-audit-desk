import Mathlib
import Audit.A2916
import Audit.A2916s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s9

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
open Audit.A2916s9

private theorem power {k n : ℕ} (G : KUniformHypergraph k n) :
    G.IsPowerHypergraph ↔ IsPowerHypergraph k G.edges := by
  constructor
  · rintro ⟨V,U,f,hu,hf,ds,_,g⟩
    refine ⟨U,f,fun e m => (hu e m).2,fun e m => (hf e m).2,?_,ds,?_,g⟩
    · intro e m
      exact Disjoint.mono_left (hu e m).1 (hf e m).1.symm
    · intro e m v hv s hs u
      exact disjoint_left.mp (hf e m).1 hv ((hu s hs).1 u)
  · rintro ⟨U,f,hu,hf,_,ds,away,g⟩
    let V := univ.filter (fun v => ¬ ∃ e ∈ U,v ∈ f e)
    refine ⟨V,U,f,?_,?_,ds,?_,g⟩
    · intro e m
      refine ⟨?_,hu e m⟩
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rintro ⟨a,u,w⟩
      exact away a u i w e m hi
    · intro e m
      exact ⟨disjoint_left.mpr (fun i a b => (mem_filter.mp b).2 ⟨e,m,a⟩),hf e m⟩
    · intro i
      by_cases hi : ∃ e ∈ U,i ∈ f e
      · exact Or.inr hi
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hi⟩)

private theorem eigen {k n : ℕ} (G : KUniformHypergraph k n) (hk : 1 ≤ k)
    (b : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair hk (laplacianTensor G) b x ↔ IsHEigenvector k G.edges b x := by
  rw [vectorEq]
  unfold IsHEigenvector
  have remove (e : Finset (Fin n)) (i : Fin n) : e \ {i} = e.erase i := by
    ext v
    simp [and_comm]
  simp only [remove]
  rfl

theorem solution : Audit.A2916.claim_9 ↔ Audit.A2916s9.claim_1 := by
  constructor
  · intro a k n E b x hk hn he hu hp odd pair ne e m
    let G : KUniformHypergraph k n := ⟨E,hk,hn,hu,he⟩
    have p := a G odd ((power G).mpr hp) b x ((eigen G _ _ _).mpr pair) ne e m
    constructor
    · intro _ i s mi vi only ms vs nx
      apply p.1 i mi _ s ms vs nx
      intro v mv
      exact ⟨only v mv,fun e => e.symm ▸ vi⟩
    · intro _ i j s diff mi mj vi vj only ms vs nx
      apply p.2 i mi j mj diff _ s ms vs nx
      intro v mv
      refine ⟨only v mv,?_⟩
      rintro (rfl|rfl)
      · exact vi
      · exact vj
  · intro a k n G odd hp b x pair ne e m
    have p := a k n G.edges b x G.hk G.hn G.nonempty_edges G.uniform ((power G).mp hp) odd
      ((eigen G _ _ _).mp pair) ne e m
    constructor
    · intro i mi h s ms vs nx
      have vi := (h i mi).mpr rfl
      exact p.1 ⟨i,mi,vi,fun v mv => (h v mv).mp,s,ms,vs,nx⟩ i s mi vi
        (fun v mv => (h v mv).mp) ms vs nx
    · intro i mi j mj diff h s ms vs nx
      have vi := (h i mi).mpr (.inl rfl)
      have vj := (h j mj).mpr (.inr rfl)
      exact p.2 ⟨i,j,diff,mi,mj,vi,vj,fun v mv => (h v mv).mp,s,ms,vs,nx⟩ i j s diff mi mj
        vi vj (fun v mv => (h v mv).mp) ms vs nx

end Sub.S2916s9
