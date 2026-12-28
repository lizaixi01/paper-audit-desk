import Mathlib
import Audit.A3635
import Audit.A3635s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3635s14

open Finset Audit.A3635 Audit.A3635s14

set_option maxHeartbeats 2000000 in
theorem solution : Audit.A3635.claim_14 ↔ Audit.A3635s14.claim_1 := by
  classical
  let Painted {α : Type} [DecidableEq α] (H : Finset (Finset α)) (n : ℕ) : Prop :=
    ∃ c : Finset α → ℕ, ((∀ e ∈ H, ∀ f ∈ H, e ≠ f → ¬Disjoint e f → c e ≠ c f) ∧
      ∀ e ∈ H, c e < n) ∧ ∀ i, (H.filter fun e => c e = i).card ≤ 2
  have paint {α : Type} [DecidableEq α] (H : Finset (Finset α)) (n : ℕ) :
      Painted H n ↔ HasProperEdgeColouringAtMostTwo H n := by
    constructor
    · rintro ⟨c,⟨a,b⟩,d⟩
      let C : {e // e ∈ H} → Fin n := fun e => ⟨c e.val,b _ e.property⟩
      refine ⟨C,?_,?_⟩
      · intro e f ne ov eq
        exact a e.val e.property f.val f.property (fun q => ne (Subtype.ext q))
          (fun q => ov (Finset.disjoint_iff_inter_eq_empty.mp q)) (congrArg Fin.val eq)
      · intro i
        let S := H.attach.filter (fun e => C e = i)
        have h : S.image Subtype.val ⊆ H.filter (fun e => c e = i.val) := by
          intro e he
          obtain ⟨u,hu,rfl⟩ := mem_image.mp he
          exact mem_filter.mpr ⟨u.property, congrArg Fin.val (mem_filter.mp hu).2⟩
        exact (card_image_of_injective S Subtype.val_injective) ▸
          (card_le_card h).trans (d i.val)
    · rintro ⟨c,a,b⟩
      let C (e : Finset α) := if h : e ∈ H then (c ⟨e,h⟩).val else 0
      refine ⟨C,⟨?_,?_⟩,?_⟩
      · intro e he f hf ne nd eq
        simp only [C,dif_pos he,dif_pos hf] at eq
        exact a ⟨e,he⟩ ⟨f,hf⟩ (fun q => ne (congrArg Subtype.val q))
          (fun q => nd (Finset.disjoint_iff_inter_eq_empty.mpr q)) (Fin.ext eq)
      · intro e he
        simpa only [C,dif_pos he] using (c ⟨e,he⟩).isLt
      · intro i
        by_cases hi : i < n
        · let S := H.attach.filter (fun e => c e = (⟨i,hi⟩ : Fin n))
          have sub : H.filter (fun e => C e = i) ⊆ S.image Subtype.val := by
            intro e he
            obtain ⟨m,w⟩ := mem_filter.mp he
            simp only [C,dif_pos m] at w
            exact mem_image.mpr ⟨⟨e,m⟩,mem_filter.mpr ⟨mem_attach _ _,Fin.ext w⟩,rfl⟩
          exact (card_le_card sub).trans (card_image_le.trans (b ⟨i,hi⟩))
        · have h : H.filter (fun e => C e = i) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro e he
            obtain ⟨m,w⟩ := mem_filter.mp he
            simp only [C,dif_pos m] at w
            exact hi (w ▸ (c ⟨e,m⟩).isLt)
          simp [h]
  let P (α : Type) [DecidableEq α] (V : Finset α) : Prop :=
    ∀ H A B : Finset (Finset α), (∀ e ∈ H, e ⊆ V) → IsLinear H →
      Disjoint A B → A ∪ B = H → 4*(A.card+B.card) ≤ A.card+4*V.card →
      (∀ e ∈ A, ∀ f ∈ A, e ≠ f → (e ∩ f) ≠ ∅ → UsefulPair V.card H e f) → Painted H V.card
  have num (a b n : ℕ) :
      ((a:ℚ)+b-n ≤ (a:ℚ)/4) ↔ 4*(a+b) ≤ a+4*n := by
    rw [show ((a:ℚ)+b-n ≤ (a:ℚ)/4) ↔ 4*((a:ℚ)+b) ≤ a+4*n by constructor <;> intro h <;> linarith]
    norm_cast
  have base : Audit.A3635.claim_14 ↔ ∀ V : Finset ℕ, P ℕ V := by
    have nh (H : EFH) (e : EFV) : nbrE H e = edgeNeighbours H e := by
      simp only [nbrE,edgeNeighbours,Finset.disjoint_iff_inter_eq_empty]
      simp only [ne_eq,Finset.inter_comm e]
    have uh (V : EFV) (H : EFH) (e f : EFV) :
        useEF V H e f ↔ UsefulPair V.card H e f := by
      simp only [useEF,UsefulPair,nh,Finset.disjoint_iff_inter_eq_empty,ne_eq]
    constructor
    · intro z V H A B hv hl d u n p
      exact z V H hv hl A B d u n (fun e m f k ne nd =>
        (uh V H e f).mpr (p e m f k ne (fun t => nd (Finset.disjoint_iff_inter_eq_empty.mpr t))))
    · intro z V H hv hl A B d u n p
      exact z V H A B hv hl d u n (fun e m f k ne nd =>
        (uh V H e f).mp (p e m f k ne (fun t => nd (Finset.disjoint_iff_inter_eq_empty.mp t))))
  have any : Audit.A3635s14.claim_1 ↔
      ∀ (α : Type) [Fintype α] [DecidableEq α], P α univ := by
    constructor
    · intro z α ft de H A B _ hl d u n p
      exact (paint H _).mpr (z α (univ : Finset α).card H A B (by simp)
        hl u (Finset.disjoint_iff_inter_eq_empty.mp d) ((num _ _ _).mpr n) p)
    · intro z α ft de n H A B hn hl u d h p
      have q : (univ : Finset α).card = n := by simpa using hn
      apply (paint H n).mp
      rw [← q] at h p ⊢
      exact z α H A B (fun e _ => subset_univ _) hl (Finset.disjoint_iff_inter_eq_empty.mpr d)
        u ((num _ _ _).mp h) p
  have transfer {α β : Type} [DecidableEq α] [DecidableEq β] (V : Finset α) (W : Finset β)
      (f : α → β) (hi : Set.InjOn f ↑V) (hm : ∀ x ∈ V, f x ∈ W) (hn : V.card = W.card)
      (hp : P β W) : P α V := by
    intro H A B ho hl hd hu hnum huse
    have sa : A ⊆ H := hu ▸ Finset.subset_union_left
    have sb : B ⊆ H := hu ▸ Finset.subset_union_right
    let F : Finset α → Finset β := Finset.image f
    have hiF : Set.InjOn F ↑H := by
      intro g mg j mj eq
      exact (image_eq_image_iff_of_injOn hi (ho g mg) (ho j mj)).mp eq
    have hit (g) (mg : g ∈ H) (j) (mj : j ∈ H) : (F g ∩ F j).card = (g ∩ j).card := by
      have hh : Set.InjOn f ↑(g ∪ j) :=
        hi.mono (show (↑(g ∪ j) : Set α) ⊆ V from Finset.union_subset (ho g mg) (ho j mj))
      change (g.image f ∩ j.image f).card = _
      rw [← image_inter_of_injOn g j (by simpa only [Finset.coe_union] using hh)]
      exact card_image_of_injOn (hi.mono (show (↑(g ∩ j) : Set α) ⊆ V from
        (Finset.inter_subset_left).trans (ho g mg)))
    have cs (Z : Finset (Finset α)) (hz : ∀ g ∈ Z, g ∈ H) : (Z.image F).card = Z.card :=
      card_image_of_injOn (hiF.mono (show (Z : Set (Finset α)) ⊆ H from fun _ h => hz _ h))
    have ov (g) (mg : g ∈ H) (j) (mj : j ∈ H) :
        (F g ∩ F j) ≠ ∅ ↔ (g ∩ j) ≠ ∅ := by
      simp only [ne_eq, ← Finset.card_eq_zero,hit g mg j mj]
    have neigh (e) (me : e ∈ H) :
        edgeNeighbours (H.image F) (F e) = (edgeNeighbours H e).image F := by
      ext z
      constructor
      · intro hz
        obtain ⟨m,ne,inter⟩ := mem_filter.mp hz
        obtain ⟨g,mg,rfl⟩ := mem_image.mp m
        exact mem_image.mpr ⟨g,mem_filter.mpr ⟨mg,fun q => ne (congrArg F q),
          (ov g mg e me).mp inter⟩,rfl⟩
      · intro hz
        obtain ⟨g,mg,rfl⟩ := mem_image.mp hz
        obtain ⟨m,ne,inter⟩ := mem_filter.mp mg
        exact mem_filter.mpr ⟨mem_image_of_mem F m,fun q => ne (hiF m me q),(ov g m e me).mpr inter⟩
    have both (g) (mg : g ∈ H) (j) (mj : j ∈ H) :
        (edgeNeighbours (H.image F) (F g) ∩ edgeNeighbours (H.image F) (F j)).card =
        (edgeNeighbours H g ∩ edgeNeighbours H j).card := by
      have gs : edgeNeighbours H g ⊆ H := filter_subset _ _
      have js : edgeNeighbours H j ⊆ H := filter_subset _ _
      have hin : Set.InjOn F ↑(edgeNeighbours H g ∪ edgeNeighbours H j) :=
        hiF.mono (show (↑(edgeNeighbours H g ∪ edgeNeighbours H j) : Set (Finset α)) ⊆ H
          from Finset.union_subset gs js)
      rw [neigh g mg,neigh j mj,← image_inter_of_injOn _ _ (by simpa only [coe_union] using hin)]
      exact cs _ (fun _ h => gs (mem_inter.mp h).1)
    have good : Painted (H.image F) W.card := by
      apply hp (H.image F) (A.image F) (B.image F)
      · intro g mg
        obtain ⟨j,mj,rfl⟩ := mem_image.mp mg
        exact image_subset_iff.mpr (fun v hv => hm v (ho j mj hv))
      · intro g mg j mj hne
        obtain ⟨u,mu,rfl⟩ := mem_image.mp mg
        obtain ⟨v,mv,rfl⟩ := mem_image.mp mj
        rw [hit u mu v mv]
        exact hl u mu v mv (fun h => hne (congrArg F h))
      · apply Finset.disjoint_left.mpr
        intro e me mf
        obtain ⟨u,mu,rfl⟩ := mem_image.mp me
        obtain ⟨v,mv,w⟩ := mem_image.mp mf
        have t : v = u := hiF (sb mv) (sa mu) w
        exact Finset.disjoint_left.mp hd mu (t ▸ mv)
      · rw [← image_union,hu]
      · rwa [cs A (fun _ h => sa h),cs B (fun _ h => sb h),← hn]
      · intro g mg j mj ne inter
        obtain ⟨u,mu,rfl⟩ := mem_image.mp mg
        obtain ⟨v,mv,rfl⟩ := mem_image.mp mj
        have z := (huse u mu v mv (fun q => ne (congrArg F q))
          ((ov u (sa mu) v (sa mv)).mp inter)).2.2
        refine ⟨ne,inter,?_⟩
        rwa [both u (sa mu) v (sa mv),← hn]
    obtain ⟨c,⟨a,b⟩,d⟩ := good
    refine ⟨fun e => c (F e),⟨?_,?_⟩,?_⟩
    · intro e me j mj ne nd
      apply a _ (mem_image_of_mem F me) _ (mem_image_of_mem F mj) (fun t => ne (hiF me mj t))
      exact fun q => nd (Finset.disjoint_iff_inter_eq_empty.mpr (by
        by_contra h
        exact (ov e me j mj).mpr h (Finset.disjoint_iff_inter_eq_empty.mp q)))
    · intro e me
      rw [hn]
      exact b (F e) (mem_image_of_mem F me)
    · intro i
      have y := d i
      rw [Finset.filter_image] at y
      rw [← cs (H.filter fun e => c (F e) = i) (fun _ h => (mem_filter.mp h).1)]
      exact y
  rw [base,any]
  constructor
  · intro h α ft de
    let e := Fintype.equivFin α
    let f : α → ℕ := fun x => (e x).val
    exact transfer univ (range (Fintype.card α)) f (Fin.val_injective.comp e.injective).injOn
      (fun x _ => mem_range.mpr (e x).isLt) (by simp) (h _)
  · intro h V
    by_cases hv : 0 < V.card
    · let f (x : ℕ) : Fin V.card :=
        if h : x ∈ V then (V.orderIsoOfFin rfl).symm ⟨x,h⟩ else ⟨0,hv⟩
      have hf : Set.InjOn f ↑V := by
        intro j hj k hk eq
        change j ∈ V at hj
        change k ∈ V at hk
        simp only [f, dif_pos hj, dif_pos hk] at eq
        exact congrArg Subtype.val ((V.orderIsoOfFin rfl).symm.injective eq)
      exact transfer V univ f hf (fun _ _ => mem_univ _) (by simp) (h (Fin V.card))
    · intro H A B _ _ _ u ht _
      have a : A.card = 0 := by omega
      have b : B.card = 0 := by omega
      rw [Finset.card_eq_zero.mp a,Finset.card_eq_zero.mp b,empty_union] at u
      subst H
      exact ⟨fun _ => 0, by simp⟩

end Sub.S3635s14
