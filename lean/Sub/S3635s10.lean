import Mathlib
import Audit.A3635
import Audit.A3635s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3635s10

open Finset Audit.A3635 Audit.A3635s10

private def links {X : Type} (p : X ↪ ℕ) (G : SimpleGraph X) (K : RH) :=
  ∀ x y, G.Adj x y ↔ ∃ e ∈ K, e.1 = {p x,p y}

private theorem encode {X : Type} [Fintype X] (p : X ↪ ℕ) (G : SimpleGraph X) :
    ∃ K, rgraph (univ.map p) K ∧ links p G K := by
  classical
  let K := (univ.filter fun z : X × X => G.Adj z.1 z.2).image
    (fun z => (({p z.1,p z.2} : RV),0))
  have el {e : RE} (he : e ∈ K) : ∃ x y, G.Adj x y ∧ e = ({p x,p y},0) := by
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp he
    exact ⟨x,y,(mem_filter.mp hp).2,rfl⟩
  have size : runif K 2 := by
    intro e he
    obtain ⟨x,y,h,rfl⟩ := el he
    exact card_pair (p.injective.ne h.ne)
  have inj : Set.InjOn Prod.fst (K : Set RE) := by
    intro a ha b hb eq
    obtain ⟨x,y,_,rfl⟩ := el ha
    obtain ⟨u,v,_,rfl⟩ := el hb
    exact Prod.ext eq rfl
  refine ⟨K,⟨⟨⟨?_,?_⟩,inj⟩,size⟩,?_⟩
  · intro e he
    obtain ⟨x,y,_,rfl⟩ := el he
    intro n hn
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with rfl|rfl <;> exact mem_map_of_mem _ (mem_univ _)
  · intro e he d hd hn
    by_contra! lt
    have a : e.1 ∩ d.1 = e.1 :=
      eq_of_subset_of_card_le inter_subset_left (by rw [size _ he];omega)
    have b : e.1 ∩ d.1 = d.1 :=
      eq_of_subset_of_card_le inter_subset_right (by rw [size _ hd];omega)
    exact hn (inj he hd (a.symm.trans b))
  · intro x y
    constructor
    · intro h
      exact ⟨_,mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩,rfl⟩
    · rintro ⟨e,he,eq⟩
      obtain ⟨a,b,hab,rfl⟩ := el he
      change ({p a,p b} : RV) = {p x,p y} at eq
      have ha : p a ∈ ({p x,p y} : RV) := by rw [← eq];simp
      have hb : p b ∈ ({p x,p y} : RV) := by rw [← eq];simp
      simp only [mem_insert,mem_singleton,p.injective.eq_iff] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact (hab.ne rfl).elim
      · exact hab
      · exact hab.symm
      · exact (hab.ne rfl).elim

private theorem decode {X : Type} [Fintype X] (p : X ↪ ℕ) {K}
    (hk : rgraph (univ.map p) K) : ∃ G : SimpleGraph X, links p G K := by
  refine ⟨⟨fun x y => ∃ e ∈ K, e.1 = {p x,p y}, ⟨?_⟩, ⟨?_⟩⟩,fun _ _ => Iff.rfl⟩
  · rintro x y ⟨e,he,eq⟩
    exact ⟨e,he,eq.trans (pair_comm _ _)⟩
  · rintro x ⟨e,he,eq⟩
    have a := hk.2 e he
    simp [eq] at a

private theorem count {X : Type} [Fintype X] {p : X ↪ ℕ} {G : SimpleGraph X} {K : RH}
    (hk : rgraph (univ.map p) K) (rep : links p G K)
    (S T : Finset X) (condition : Disjoint S T ∨ (S.card ≤ 1 ∧ T = univ)) :
    cutEdgeCount G S T = (rcut K (S.map p) (T.map p)).card := by
  classical
  let U : Finset (Σ _ : X, X) := S.sigma (fun x => T.filter fun y => G.Adj x y)
  have mem (z : Σ _ : X, X) : z ∈ U ↔ z.1 ∈ S ∧ z.2 ∈ T ∧ G.Adj z.1 z.2 := by
    simp only [U,mem_sigma,mem_filter]
  have sz : cutEdgeCount G S T = U.card := by
    unfold U
    rw [card_sigma]
    apply sum_congr rfl
    intro x _
    unfold neighborCountIn
    congr 1
  rw [sz]
  have ex (z) (hz : z ∈ U) := (rep z.1 z.2).mp ((mem z).mp hz).2.2
  choose e hem he using ex
  apply card_bij e
  · intro z hz
    obtain ⟨hs,ht,_⟩ := (mem z).mp hz
    apply mem_filter.mpr
    rw [he]
    exact ⟨hem _ _,⟨p z.1,mem_inter.mpr ⟨by simp,mem_map_of_mem _ hs⟩⟩,
      ⟨p z.2,mem_inter.mpr ⟨by simp,mem_map_of_mem _ ht⟩⟩⟩
  · rintro ⟨x,y⟩ hx ⟨a,b⟩ ha eq
    obtain ⟨xs,yt,xy⟩ := (mem _).mp hx
    obtain ⟨as',bt,ab⟩ := (mem _).mp ha
    have q : ({p x,p y} : RV) = {p a,p b} :=
      (he _ hx).symm.trans ((congrArg Prod.fst eq).trans (he _ ha))
    have h : x = a := by
      rcases condition with d|d
      · have m : p x ∈ ({p a,p b} : RV) := by rw [← q];simp
        simp only [mem_insert,mem_singleton,p.injective.eq_iff] at m
        exact m.resolve_right (fun t => disjoint_left.mp d xs (t.symm ▸ bt))
      · exact card_le_one.mp d.1 _ xs _ as'
    subst a
    have m : p y ∈ ({p x,p b} : RV) := by rw [← q];simp
    simp only [mem_insert,mem_singleton,p.injective.eq_iff] at m
    have h' := m.resolve_left xy.ne.symm
    subst b
    rfl
  · intro d hd0
    obtain ⟨hd,⟨a,ha⟩,⟨b,hb⟩⟩ := mem_filter.mp hd0
    obtain ⟨had,has'⟩ := mem_inter.mp ha
    obtain ⟨hbd,hbt⟩ := mem_inter.mp hb
    obtain ⟨x,hx,rfl⟩ := mem_map.mp has'
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hbt
    have existsY : ∃ w ∈ T, p w ∈ d.1 ∧ x ≠ w := by
      by_cases ne : x = y
      · subst y
        rcases condition with dis|⟨_,rfl⟩
        · exact (disjoint_left.mp dis hx hy).elim
        obtain ⟨u,v,huv,hdv⟩ := card_eq_two.mp (hk.2 _ hd)
        have exa : ∃ i ∈ d.1, p x ≠ i := by
          rw [hdv]
          by_cases xu : p x = u
          · exact ⟨v,by simp,xu.symm ▸ huv⟩
          · exact ⟨u,by simp,xu⟩
        obtain ⟨i,hi,hne⟩ := exa
        obtain ⟨w,hw,rfl⟩ := mem_map.mp (hk.1.1.1 _ hd hi)
        exact ⟨w,hw,hi,fun q => hne (congrArg p q)⟩
      · exact ⟨y,hy,hbd,ne⟩
    obtain ⟨w,hw,hw',hne⟩ := existsY
    have eq : d.1 = {p x,p w} := by
      symm
      apply eq_of_subset_of_card_le
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl <;> assumption
      · rw [hk.2 _ hd,card_pair (p.injective.ne hne)]
    have m : (⟨x,w⟩ : Σ _ : X, X) ∈ U :=
      (mem _).mpr ⟨hx,hw,(rep _ _).mpr ⟨d,hd,eq⟩⟩
    exact ⟨_,m,hk.1.2 (hem _ m) hd ((he _ m).trans eq.symm)⟩

private theorem degree {X : Type} [Fintype X] {p : X ↪ ℕ} {G : SimpleGraph X} {K : RH}
    (hk : rgraph (univ.map p) K) (rep : links p G K) (x : X) :
    vertexDegree G x = rdeg K (p x) := by
  classical
  have cc := count hk rep {x} univ (Or.inr ⟨by simp,rfl⟩)
  rw [cutEdgeCount,sum_singleton,map_singleton] at cc
  change neighborCountIn G x univ = _
  rw [cc]
  unfold rcut rdeg
  congr 1
  apply filter_congr
  intro e he
  constructor
  · rintro ⟨⟨i,hi⟩,_⟩
    obtain ⟨hi,eq⟩ := mem_inter.mp hi
    exact mem_singleton.mp eq ▸ hi
  · intro hx
    exact ⟨⟨_,mem_inter.mpr ⟨hx,mem_singleton_self _⟩⟩,
      ⟨_,mem_inter.mpr ⟨hx,mem_map_of_mem _ (mem_univ _)⟩⟩⟩

private theorem below {X : Type} [Fintype X] {p : X ↪ ℕ} {K L : RH}
    (hk : rgraph (univ.map p) K) (hl : L ⊆ K) : rgraph (univ.map p) L :=
  ⟨⟨⟨fun _ he => hk.1.1.1 _ (hl he),fun _ he _ hd => hk.1.1.2 _ (hl he) _ (hl hd)⟩,
      fun _ he _ hd => hk.1.2 (hl he) (hl hd)⟩,fun _ he => hk.2 _ (hl he)⟩

private theorem bridge {X : Type} [Fintype X] {p : X ↪ ℕ} {G : SimpleGraph X} {K : RH}
    (hk : rgraph (univ.map p) K) (rep : links p G K)
    (f g : ℕ → ℤ) (a b : X → ℤ) (fa : ∀ v, f (p v) = a v) (gb : ∀ v, g (p v) = b v) :
    ((∀ x ∈ univ.map p, 0 ≤ g x ∧ g x < f x ∧ f x ≤ (rdeg K x : ℤ)) →
      ((∃ L ⊆ K, ∀ w ∈ univ.map p, g w ≤ (rdeg L w : ℤ) ∧ (rdeg L w : ℤ) ≤ f w) ↔
        ∀ S ⊆ univ.map p, ∀ T ⊆ univ.map p, Disjoint S T → ((rcut K S T).card : ℤ) ≤
        (∑ s ∈ S, f s) + (∑ t ∈ T, ((rdeg K t : ℤ) - g t)))) ↔
    ((∀ x, 0 ≤ b x ∧ b x < a x ∧ a x ≤ (vertexDegree G x : ℤ)) →
      ((∃ H : SimpleGraph X, IsGFactor G H a b) ↔ CutCondition G a b)) := by
  classical
  have deg := degree hk rep
  have pre : (∀ x ∈ univ.map p, 0 ≤ g x ∧ g x < f x ∧ f x ≤ (rdeg K x : ℤ)) ↔
      ∀ x, 0 ≤ b x ∧ b x < a x ∧ a x ≤ (vertexDegree G x : ℤ) := by
    constructor
    · intro h x
      have k := h _ (mem_map_of_mem p (mem_univ x))
      rwa [gb,fa,← deg] at k
    · intro h x hx
      obtain ⟨v,_,rfl⟩ := mem_map.mp hx
      rw [gb,fa,← deg]
      exact h v
  have functor (L : RH) (hl : L ⊆ K) (H : SimpleGraph X) (hr : links p H L) :
      (∀ w ∈ univ.map p, g w ≤ (rdeg L w : ℤ) ∧ (rdeg L w : ℤ) ≤ f w) ↔
      ∀ x, b x ≤ (vertexDegree H x : ℤ) ∧ (vertexDegree H x : ℤ) ≤ a x := by
    have d := degree (below hk hl) hr
    constructor
    · intro h x
      have k := h _ (mem_map_of_mem p (mem_univ x))
      rwa [gb,fa,← d] at k
    · intro h x hx
      obtain ⟨v,_,rfl⟩ := mem_map.mp hx
      rw [gb,fa,← d]
      exact h v
  have fact : (∃ L ⊆ K, ∀ w ∈ univ.map p, g w ≤ (rdeg L w : ℤ) ∧ (rdeg L w : ℤ) ≤ f w) ↔
      ∃ H : SimpleGraph X, IsGFactor G H a b := by
    constructor
    · rintro ⟨L,hl,bnd⟩
      obtain ⟨H,hr⟩ := decode p (below hk hl)
      refine ⟨H,?_,(functor L hl H hr).mp bnd⟩
      intro x y hxy
      obtain ⟨e,he,eq⟩ := (hr _ _).mp hxy
      exact (rep _ _).mpr ⟨e,hl he,eq⟩
    · rintro ⟨H,sub,bnd⟩
      let L := K.filter fun e => ∃ x y, H.Adj x y ∧ e.1 = {p x,p y}
      have hl : L ⊆ K := filter_subset _ _
      have hr : links p H L := by
        intro x y
        constructor
        · intro hxy
          obtain ⟨e,he,eq⟩ := (rep _ _).mp (sub _ _ hxy)
          exact ⟨e,mem_filter.mpr ⟨he,x,y,hxy,eq⟩,eq⟩
        · rintro ⟨e,he,eq⟩
          obtain ⟨_,u,v,huv,euv⟩ := mem_filter.mp he
          have q := euv.symm.trans eq
          have hu : p u ∈ ({p x,p y} : RV) := by rw [← q];simp
          have hv : p v ∈ ({p x,p y} : RV) := by rw [← q];simp
          simp only [mem_insert,mem_singleton,p.injective.eq_iff] at hu hv
          rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
          · exact (huv.ne rfl).elim
          · exact huv
          · exact huv.symm
          · exact (huv.ne rfl).elim
      exact ⟨L,hl,(functor L hl H hr).mpr bnd⟩
  have cut : (∀ S ⊆ univ.map p, ∀ T ⊆ univ.map p, Disjoint S T → ((rcut K S T).card : ℤ) ≤
        (∑ s ∈ S, f s) + (∑ t ∈ T, ((rdeg K t : ℤ) - g t))) ↔ CutCondition G a b := by
    constructor
    · intro h S T hd
      have dis := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ S → x ∉ T from fun x => hd x)
      have z := h _ (map_subset_map.mpr (subset_univ S)) _ (map_subset_map.mpr (subset_univ T))
        ((disjoint_map p).mpr dis)
      rw [← count hk rep S T (Or.inl dis),sum_map,sum_map] at z
      simpa only [fa,gb,← deg] using z
    · intro h S hs T ht hd
      obtain ⟨s,_,rfl⟩ := subset_map_iff.mp hs
      obtain ⟨t,_,rfl⟩ := subset_map_iff.mp ht
      have dis := (disjoint_map p).mp hd
      rw [← count hk rep s t (Or.inl dis),sum_map,sum_map]
      simpa only [fa,gb,← deg] using h s t (fun _ hs' ht' => disjoint_left.mp dis hs' ht')
  rw [pre,fact,cut]

theorem solution : Audit.A3635.claim_10 ↔ Audit.A3635s10.claim_1 := by
  classical
  constructor
  · intro h X inst G a b
    let p := (Fintype.equivFin X).toEmbedding.trans Fin.valEmbedding
    obtain ⟨K,hk,rep⟩ := encode p G
    let f := Function.extend p a (fun _ => 0)
    let g := Function.extend p b (fun _ => 0)
    exact (bridge hk rep f g a b (p.injective.extend_apply _ _) (p.injective.extend_apply _ _)).mp
      (h _ _ hk f g)
  · intro h V K hk f g
    let p := Function.Embedding.subtype (· ∈ V)
    have hv : univ.map p = V := by
      ext i
      exact ⟨fun hi => by obtain ⟨x,_,rfl⟩ := mem_map.mp hi;exact x.property,
        fun hi => mem_map.mpr ⟨⟨i,hi⟩,mem_univ _,rfl⟩⟩
    have hkp : rgraph (univ.map p) K := by rwa [hv]
    obtain ⟨G,rep⟩ := decode p hkp
    have z := (bridge hkp rep f g (f ∘ p) (g ∘ p) (fun _ => rfl) (fun _ => rfl)).mpr
      (h G (f ∘ p) (g ∘ p))
    rwa [hv] at z

end Sub.S3635s10
