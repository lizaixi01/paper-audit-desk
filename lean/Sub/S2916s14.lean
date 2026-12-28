import Mathlib
import Audit.A2916
import Audit.A2916s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2916s14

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

open Audit.A2916s14

private theorem toStar {k n d : ℕ} (G : KUniformHypergraph k n)
    (hd : 2 ≤ d) (h : Fin n) (hs : IsHyperstar k d G.edges h) :
    G.IsHyperstar d h := by
  obtain ⟨num,all,pairs,leaf,_⟩ := hs
  let a : Fin d ≃ G.edges := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,num])).symm
  refine ⟨by omega, fun i => (a i).val.erase h, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨uk,hi⟩ := all _ (a i).property
    exact ⟨notMem_erase _ _,by rw [card_erase_of_mem hi,uk]⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro u ui uj
    have dif : (a i).val ≠ (a j).val := fun eq => ne (a.injective (Subtype.ext eq))
    have m := mem_inter.mpr ⟨(mem_erase.mp ui).2,(mem_erase.mp uj).2⟩
    rw [pairs _ (a i).property _ (a j).property dif] at m
    exact (mem_erase.mp ui).1 (mem_singleton.mp m)
  · intro v
    by_cases z : v = h
    · exact Or.inl z
    have card := leaf v z
    unfold deg at card
    obtain ⟨e,he⟩ := card_pos.mp (by rw [card];decide :
      0 < (G.edges.filter fun e => v ∈ e).card)
    obtain ⟨u,b⟩ := mem_filter.mp he
    refine Or.inr ⟨a.symm ⟨e,u⟩,?_⟩
    simp only [a.apply_symm_apply]
    exact mem_erase.mpr ⟨z,b⟩
  · ext e
    rw [mem_image]
    constructor
    · intro he
      refine ⟨a.symm ⟨e,he⟩,mem_univ _,?_⟩
      simp only [a.apply_symm_apply]
      exact insert_erase (all e he).2
    · rintro ⟨i,_,rfl⟩
      rw [insert_erase (all _ (a i).property).2]
      exact (a i).property

private theorem fromStar {k n d : ℕ} (G : KUniformHypergraph k n)
    (h : Fin n) (hs : G.IsHyperstar d h) :
    IsHyperstar k d G.edges h := by
  obtain ⟨_,L,lc,ds,cover,he⟩ := hs
  let t := fun i => insert h (L i)
  have hits : ∀ {i j : Fin d} {v}, v ∈ L i → v ∈ L j → i = j := by
    intro i j v vi vj
    by_contra ne
    exact disjoint_left.mp (ds i j ne) vi vj
  have inj : Function.Injective t := by
    intro i j e
    have a : L i = L j := by
      have z := congrArg (fun s : Finset (Fin n) => s.erase h) e
      simpa only [t,erase_insert (lc i).1,erase_insert (lc j).1] using z
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (L i).card by rw [(lc i).2];have := G.hk;omega)
    exact hits hv (a ▸ hv)
  have ct : G.edges.card = d := by
    rw [he,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have inc : ∀ e ∈ G.edges, h ∈ e := by
    rw [he]
    intro e m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact mem_insert_self _ _
  refine ⟨ct,fun e he => ⟨G.uniform e he,inc e he⟩,?_,?_,?_⟩
  · intro a ha b hb diff
    rw [he] at ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    ext v
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun ⟨u,w⟩ => u.elim id (fun vi => w.elim id (fun vj =>
      False.elim (diff (congrArg t (hits vi vj))))),fun e => ⟨Or.inl e,Or.inl e⟩⟩
  · intro v ne
    obtain ⟨i,vi⟩ := (cover v).resolve_left ne
    unfold deg
    apply card_eq_one.mpr
    refine ⟨t i,?_⟩
    ext a
    rw [mem_filter,mem_singleton,he]
    constructor
    · rintro ⟨u,w⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp u
      exact congrArg t (hits ((mem_insert.mp w).resolve_left ne) vi)
    · rintro rfl
      exact ⟨mem_image_of_mem _ (mem_univ i),mem_insert_of_mem vi⟩
  · unfold deg
    rw [filter_true_of_mem inc,ct]

private theorem memI {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Finset (Fin n)) (i : Fin n) :
    σ i ∈ e.image σ ↔ i ∈ e := by
  constructor
  · intro h
    obtain ⟨j,m,eq⟩ := mem_image.mp h
    exact σ.injective eq ▸ m
  · exact mem_image_of_mem _

private theorem incidentI {n : ℕ} (σ : Equiv.Perm (Fin n)) (E : Finset (Finset (Fin n))) (i : Fin n) :
    (E.image (image σ)).filter (fun e => σ i ∈ e) =
    (E.filter (fun e => i ∈ e)).image (image σ) := by
  rw [filter_image]
  apply congrArg (image (image σ))
  ext e
  rw [mem_filter,mem_filter,memI]

private theorem degI {n : ℕ} (σ : Equiv.Perm (Fin n)) (E : Finset (Finset (Fin n))) (i : Fin n) :
    deg (E.image (image σ)) (σ i) = deg E i := by
  unfold deg
  rw [incidentI,card_image_of_injective _ (image_injective σ.injective)]

private theorem starI {k n d : ℕ} (σ : Equiv.Perm (Fin n)) (E : Finset (Finset (Fin n)))
    (h : Fin n) (hs : IsHyperstar k d E h) :
    IsHyperstar k d (E.image (image σ)) (σ h) := by
  obtain ⟨a,b,c,e,f⟩ := hs
  refine ⟨(card_image_of_injective _ (image_injective σ.injective)).trans a,?_,?_,?_,
    (degI σ E h).trans f⟩
  · intro g hg
    obtain ⟨j,m,rfl⟩ := mem_image.mp hg
    rw [card_image_of_injective _ σ.injective,memI]
    exact b j m
  · intro g hg u hu diff
    obtain ⟨j,m,rfl⟩ := mem_image.mp hg
    obtain ⟨l,o,rfl⟩ := mem_image.mp hu
    have ne : j ≠ l := fun z => diff (congrArg (image σ) z)
    rw [← image_inter _ _ σ.injective,c j m l o ne,image_singleton]
  · intro v ne
    obtain ⟨j,rfl⟩ := σ.surjective v
    exact (degI σ E j).trans (e j (fun a => ne (congrArg σ a)))

private theorem sumI {n : ℕ} (σ : Equiv.Perm (Fin n)) (E : Finset (Finset (Fin n)))
    (x : Fin n → ℝ) (h : Fin n) :
    (∑ e ∈ E.image (image σ), ∏ s ∈ e.erase (σ h), (x ∘ σ.symm) s) =
    ∑ e ∈ E, ∏ s ∈ e.erase h, x s := by
  rw [sum_image (image_injective σ.injective).injOn]
  apply sum_congr rfl
  intro g _
  rw [← image_erase σ.injective,prod_image σ.injective.injOn]
  simp

private theorem lapI {k n : ℕ} (σ : Equiv.Perm (Fin n)) (E : Finset (Finset (Fin n)))
    (x : Fin n → ℝ) (b : ℝ) :
    lapEq k (E.image (image σ)) b (x ∘ σ.symm) ↔ lapEq k E b x := by
  unfold lapEq
  rw [← σ.forall_congr_right]
  apply forall_congr'
  intro i
  rw [degI,incidentI,sumI,Function.comp_apply,σ.symm_apply_apply]

private theorem nzI {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    x ∘ σ.symm ≠ 0 ↔ x ≠ 0 := by
  rw [Function.ne_iff,Function.ne_iff]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨σ.symm i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨σ i,by simpa using hi⟩

private theorem pairEq {k n : ℕ} (G : KUniformHypergraph k n)
    (hk : 1 ≤ k) (b : ℝ) (x : Fin n → ℝ) :
    IsHEigenpair hk (laplacianTensor G) b x ↔ x ≠ 0 ∧ lapEq k G.edges b x :=
  vectorEq G hk b x

theorem solution : Audit.A2916.claim_14 ↔ Audit.A2916s14.claim_1 := by
  constructor
  · intro a k n d E h b x hk hn hd hz hu he pair ne
    have pos : E.Nonempty := card_pos.mp (by rw [he.1];omega)
    let G : KUniformHypergraph k n := ⟨E,hk,hn,hu,pos⟩
    have p := a G d h hd (toStar G hd h he) b x ((pairEq G _ _ _).mpr pair) ne
    have avoid (i : Fin n) (hi : 1 ≤ i.val) : i ≠ h := by
      intro eq
      subst i
      omega
    exact ⟨fun i j hi hj => p.1 i j (avoid i hi) (avoid j hj),
      fun i j hi hj => p.2 i j (avoid i hi) (avoid j hj)⟩
  · intro a k n G d h hd hs b x pair ne
    let o : Fin n := ⟨0,by have := G.hk; have := G.hn;omega⟩
    let σ := Equiv.swap h o
    have eq : σ h = o := Equiv.swap_apply_left _ _
    have t := starI σ G.edges h (fromStar G h hs)
    obtain ⟨nx,lp⟩ := (pairEq G _ _ _).mp pair
    have p := a k n d _ (σ h) b (x ∘ σ.symm) G.hk G.hn hd
      (by rw [eq]) (fun e he => (t.2.1 e he).1) t
      ⟨(nzI σ x).mpr nx,(lapI σ G.edges x b).mpr lp⟩ ne
    have pos (i : Fin n) (hi : i ≠ h) : 1 ≤ (σ i).val := by
      have diff : (σ i).val ≠ (σ h).val := fun z => hi (σ.injective (Fin.ext z))
      rw [eq] at diff
      change (σ i).val ≠ 0 at diff
      omega
    constructor
    · rintro i j hi hj ⟨e,m,ui,uj⟩
      have v := p.1 (σ i) (σ j) (pos i hi) (pos j hj)
        ⟨e.image σ,mem_image_of_mem _ m,mem_image_of_mem _ ui,mem_image_of_mem _ uj⟩
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using v
    · intro i j hi hj
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using
        p.2 (σ i) (σ j) (pos i hi) (pos j hj)

end Sub.S2916s14
