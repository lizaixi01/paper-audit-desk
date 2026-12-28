import Mathlib
import Audit.A3635
import Audit.A3635s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3635s26

open Finset Audit.A3635 Audit.A3635s26

private def rep {X : Type} (f : X → ℕ) (s : Set X) (S : EFV) :=
  ∀ i, i ∈ S ↔ ∃ v ∈ s, f v = i

private theorem repExists {X : Type} [Fintype X] (f : X → ℕ) (s : Set X) :
    ∃ S, rep f s S := by
  classical
  exact ⟨s.toFinset.image f, fun i => by simp only [mem_image,Set.mem_toFinset]⟩

private theorem repCard {X : Type} [Fintype X] {f : X → ℕ}
    (hf : Function.Injective f) {s : Set X} {S} (h : rep f s S) : S.card = setCard s := by
  classical
  have e : S = s.toFinset.image f := by
    ext i
    rw [h]
    simp only [mem_image,Set.mem_toFinset]
  rw [e,card_image_of_injective _ hf,Set.toFinset_card]
  unfold setCard
  exact (Nat.card_eq_fintype_card).symm

private theorem cross {X : Type} [Fintype X] {f : X → ℕ}
    (hf : Function.Injective f) {g : SimpleGraph X} {G : EFH}
    (hg : ∀ x y, g.Adj x y ↔ ({f x,f y} : EFV) ∈ G)
    {s t : Set X} {S T} (hs : rep f s S) (ht : rep f t T) :
    segH G S T = crossEdges g s t := by
  classical
  unfold segH crossEdges
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  symm
  apply card_bij (fun p _ => (f p.1,f p.2))
  · intro p hp
    obtain ⟨a,b,c⟩ := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(hs _).mpr ⟨_,a,rfl⟩,(ht _).mpr ⟨_,b,rfl⟩⟩,
      (hg _ _).mp c⟩
  · intro p _ q _ h
    exact Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))
  · rintro ⟨a,b⟩ h
    obtain ⟨hab,hG⟩ := mem_filter.mp h
    obtain ⟨x,hx,rfl⟩ := (hs a).mp (mem_product.mp hab).1
    obtain ⟨y,hy,rfl⟩ := (ht b).mp (mem_product.mp hab).2
    exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hx,hy,(hg x y).mpr hG⟩,rfl⟩

private theorem pull {X : Type} [Fintype X] {f : X → ℕ}
    (hf : Function.Injective f) {w : Set X} {W} (hw : rep f w W)
    {η : ℝ} {S T} (h : cutsE W η S T) :
    ∃ s t : Set X, rep f s S ∧ rep f t T ∧ s ⊆ w ∧ t ⊆ w ∧ Disjoint s t ∧
      η * setCard w ≤ (setCard s : ℝ) ∧ η * setCard w ≤ (setCard t : ℝ) := by
  have sub (A : EFV) (ha : A ⊆ W) :
      rep f {v | f v ∈ A} A ∧ {v | f v ∈ A} ⊆ w := by
    constructor
    · intro i
      constructor
      · intro hi
        obtain ⟨v,_,rfl⟩ := (hw _).mp (ha hi)
        exact ⟨v,hi,rfl⟩
      · rintro ⟨v,hv,rfl⟩
        exact hv
    · intro v hv
      obtain ⟨u,hu,e⟩ := (hw _).mp (ha (show f v ∈ A from hv))
      rwa [← hf e]
  obtain ⟨hs,ht,hd,as',at'⟩ := h
  obtain ⟨rs,ss⟩ := sub S hs
  obtain ⟨rt,st⟩ := sub T ht
  rw [repCard hf hw, repCard hf rs] at as'
  rw [repCard hf hw, repCard hf rt] at at'
  exact ⟨_,_,rs,rt,ss,st,Set.disjoint_left.mpr (fun {_} x y => disjoint_left.mp hd x y),as',at'⟩

private theorem push {X : Type} [Fintype X] {f : X → ℕ}
    (hf : Function.Injective f) {w : Set X} {W} (hw : rep f w W)
    {η : ℝ} {s t : Set X} (ss : s ⊆ w) (st : t ⊆ w) (hd : Disjoint s t)
    (as' : η * setCard w ≤ (setCard s : ℝ)) (at' : η * setCard w ≤ (setCard t : ℝ)) :
    ∃ S T, rep f s S ∧ rep f t T ∧ cutsE W η S T := by
  obtain ⟨S,rs⟩ := repExists f s
  obtain ⟨T,rt⟩ := repExists f t
  refine ⟨S,T,rs,rt,?_,?_,?_,?_,?_⟩
  · intro n hn
    obtain ⟨v,hv,rfl⟩ := (rs _).mp hn
    exact (hw _).mpr ⟨v,ss hv,rfl⟩
  · intro n hn
    obtain ⟨v,hv,rfl⟩ := (rt _).mp hn
    exact (hw _).mpr ⟨v,st hv,rfl⟩
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,hx,rfl⟩ := (rs _).mp hi
    obtain ⟨y,hy,e⟩ := (rt _).mp hj
    exact Set.disjoint_left.mp hd hx (hf e ▸ hy)
  · rwa [repCard hf hw,repCard hf rs]
  · rwa [repCard hf hw,repCard hf rt]

private theorem bridge {X : Type} [Fintype X] {f : X → ℕ}
    (hf : Function.Injective f) {w : Set X} {V W}
    (hv : rep f Set.univ V) (hw : rep f w W)
    {g h : SimpleGraph X} {G H : EFH}
    (hg : ∀ x y, g.Adj x y ↔ ({f x,f y} : EFV) ∈ G)
    (hh : ∀ x y, h.Adj x y ↔ ({f x,f y} : EFV) ∈ H)
    (ρ ξ : ℝ) :
    (ξ*V.card < (W.card : ℝ) → upRegH V G H ρ ξ → upGraphH W H ρ (ξ*V.card/W.card)) ↔
    (ξ * (Fintype.card X : ℝ) < (setCard w : ℝ) → upperRegularEdgeSet g h ρ ξ →
      upperRegularGraph h w ρ (ξ * Fintype.card X / setCard w)) := by
  have e : setCard (Set.univ : Set X) = Fintype.card X := by
    classical
    unfold setCard
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.Set.univ X)
  have ev := (repCard hf hv).trans e
  have ew := repCard hf hw
  have reg : upRegH V G H ρ ξ ↔ upperRegularEdgeSet g h ρ ξ := by
    constructor
    · intro a s t hd hs ht
      rw [← e] at hs ht
      obtain ⟨S,T,rs,rt,cut⟩ := push hf hv (Set.subset_univ s) (Set.subset_univ t) hd hs ht
      have b := a S T cut
      rwa [cross hf hg rs rt,cross hf hh rs rt,repCard hf rs,repCard hf rt] at b
    · intro a S T cut
      obtain ⟨s,t,rs,rt,_,_,hd,hs,ht⟩ := pull hf hv cut
      rw [e] at hs ht
      rw [cross hf hg rs rt,cross hf hh rs rt,repCard hf rs,repCard hf rt]
      exact a s t hd hs ht
  have graph (η : ℝ) : upGraphH W H ρ η ↔ upperRegularGraph h w ρ η := by
    constructor
    · intro a s t ss st hd hs ht
      obtain ⟨S,T,rs,rt,cut⟩ := push hf hw ss st hd hs ht
      have b := a S T cut
      rwa [cross hf hh rs rt,repCard hf rs,repCard hf rt] at b
    · intro a S T cut
      obtain ⟨s,t,rs,rt,ss,st,hd,hs,ht⟩ := pull hf hw cut
      rw [cross hf hh rs rt,repCard hf rs,repCard hf rt]
      exact a s t ss st hd hs ht
  rw [reg,graph,ev,ew]

private theorem build {X : Type} [Fintype X] {f : X → ℕ}
    (hf : Function.Injective f) (g : SimpleGraph X) :
    ∃ G : EFH, (∀ e, e ∈ G ↔ ∃ x y, g.Adj x y ∧ e = {f x,f y}) ∧
      (∀ x y, g.Adj x y ↔ ({f x,f y} : EFV) ∈ G) ∧
      ∀ (s : Set X) (S : EFV), rep f s S → (∀ x y, g.Adj x y → x ∈ s ∧ y ∈ s) → graphH S G := by
  classical
  let G := (univ.filter fun p : X × X => g.Adj p.1 p.2).image
    (fun p => ({f p.1,f p.2} : EFV))
  have hh (e) : e ∈ G ↔ ∃ x y, g.Adj x y ∧ e = {f x,f y} := by
    simp only [G,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨x,y⟩,hx,hy⟩
      exact ⟨x,y,hx,hy.symm⟩
    · rintro ⟨x,y,hx,hy⟩
      exact ⟨⟨x,y⟩,hx,hy.symm⟩
  refine ⟨G,hh,?_,?_⟩
  · intro x y
    constructor
    · exact fun h => (hh _).mpr ⟨x,y,h,rfl⟩
    · intro he
      obtain ⟨a,b,hab,e⟩ := (hh _).mp he
      have ha : f a ∈ ({f x,f y} : EFV) := by rw [e];simp
      have hb : f b ∈ ({f x,f y} : EFV) := by rw [e];simp
      simp only [mem_insert,mem_singleton,hf.eq_iff] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact (hab.ne rfl).elim
      · exact hab
      · exact hab.symm
      · exact (hab.ne rfl).elim
  · intro s S rs sub
    constructor
    · intro e he
      obtain ⟨x,y,hxy,rfl⟩ := (hh _).mp he
      intro n hn
      simp only [mem_insert,mem_singleton] at hn
      obtain ⟨hx,hy⟩ := sub _ _ hxy
      exact (rs _).mpr (hn.elim (fun e => ⟨x,hx,e.symm⟩) (fun e => ⟨y,hy,e.symm⟩))
    · intro e he
      obtain ⟨x,y,hxy,rfl⟩ := (hh _).mp he
      exact card_pair (hf.ne hxy.ne)

theorem solution : Audit.A3635.claim_26 ↔ Audit.A3635s26.claim_1 := by
  classical
  constructor
  · intro a X inst ρ ξ hρ hρ' hξ hξ' g h w sub onw
    let f : X → ℕ := fun x => (Fintype.equivFin X x).val
    have hf : Function.Injective f := fun _ _ e => (Fintype.equivFin X).injective (Fin.ext e)
    obtain ⟨V,hv⟩ := repExists f Set.univ
    obtain ⟨W,hw⟩ := repExists f w
    obtain ⟨G,eg,hg,vg⟩ := build hf g
    obtain ⟨H,eh,hh,wh⟩ := build hf h
    apply (bridge hf hv hw hg hh ρ ξ).mp
    apply a ρ ξ ⟨hρ,hρ'⟩ ⟨hξ,hξ'⟩ V G W H (vg _ _ hv (fun _ _ _ => ⟨trivial,trivial⟩)) (wh _ _ hw onw)
    · intro n hn
      obtain ⟨x,_,rfl⟩ := (hw _).mp hn
      exact (hv _).mpr ⟨x,trivial,rfl⟩
    · intro e he
      obtain ⟨x,y,hxy,rfl⟩ := (eh _).mp he
      exact (hg _ _).mp (sub x y hxy)
  · intro a ρ ξ hρ hξ V G W H vg wh wv sub
    let f : V → ℕ := Subtype.val
    have hf : Function.Injective f := Subtype.val_injective
    have build' (K : EFH) (hc : ∀ e ∈ K, e.card = 2) :
        ∃ g : SimpleGraph V, ∀ x y, g.Adj x y ↔ ({f x,f y} : EFV) ∈ K := by
      refine ⟨⟨fun x y => ({f x,f y} : EFV) ∈ K, ⟨?_⟩, ⟨?_⟩⟩,fun _ _ => Iff.rfl⟩
      · intro x y h
        rwa [pair_comm]
      · intro x h
        have z := hc _ h
        simp at z
    obtain ⟨g,hg⟩ := build' G vg.2
    obtain ⟨h,hh⟩ := build' H wh.2
    let w : Set V := {x | f x ∈ W}
    have hv : rep f Set.univ V := by
      intro i
      exact ⟨fun hi => ⟨⟨i,hi⟩,trivial,rfl⟩,by rintro ⟨x,_,rfl⟩;exact x.property⟩
    have hw : rep f w W := by
      intro i
      exact ⟨fun hi => ⟨⟨i,wv hi⟩,hi,rfl⟩,by rintro ⟨x,hx,rfl⟩;exact hx⟩
    apply (bridge hf hv hw hg hh ρ ξ).mpr
    apply a ρ ξ hρ.1 hρ.2 hξ.1 hξ.2 g h w
    · exact fun x y hxy => (hg x y).mpr (sub ((hh x y).mp hxy))
    · intro x y hxy
      have q := wh.1 _ ((hh x y).mp hxy)
      exact ⟨q (show f x ∈ ({f x,f y} : EFV) by simp),q (show f y ∈ ({f x,f y} : EFV) by simp)⟩

end Sub.S3635s26
