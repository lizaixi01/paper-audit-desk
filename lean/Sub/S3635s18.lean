import Mathlib
import Audit.A3635
import Audit.A3635s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3635s18

open Finset

set_option maxHeartbeats 1100000 in
theorem solution : Audit.A3635.claim_18 ↔ Audit.A3635s18.claim_1 := by
  classical
  let bound (a b t : ℝ) (n r x y : ℕ) : Prop :=
    ((1+a)*(x:ℝ)+(y:ℝ)/(1+b) ≤ n+(1+b)*(n:ℝ)/((r:ℝ)-1-b)) ∧
    ((1-t)*(n:ℝ) ≤ (x:ℝ)+(y:ℝ) → 0 < a →
      (x:ℝ) ≤ (t+(1+b)*(1+b*(r:ℝ))/((r:ℝ)-1-b))*(n:ℝ)/a)
  let P (α : Type) [DecidableEq α] (V : Finset α) : Prop :=
    ∀ (a b t : ℝ) (H : Finset (Finset α)) (e : Finset α) (X Y : Finset (Finset α)),
    0 ≤ a → 0 ≤ b → 0 ≤ t →
    (∀ g ∈ H, g ⊆ V) →
    (∀ g ∈ H, ∀ j ∈ H, g ≠ j → (g ∩ j).card ≤ 1) →
    (∀ g ∈ H, 1+b ≤ (g.card:ℝ)) → e ∈ H →
    (∀ g ∈ X, g ∈ H ∧ g ≠ e ∧ 0 < (e ∩ g).card ∧ (1+a)*(e.card:ℝ) ≤ (g.card:ℝ)) →
    (∀ g ∈ Y, g ∈ H ∧ g ≠ e ∧ 0 < (e ∩ g).card ∧ (e.card:ℝ)/(1+b) ≤ (g.card:ℝ) ∧
      (g.card:ℝ) < (1+a)*(e.card:ℝ)) →
    1+b < (e.card:ℝ) → bound a b t V.card e.card X.card Y.card
  have transfer {α β : Type} [DecidableEq α] [DecidableEq β] (V : Finset α) (W : Finset β)
      (f : α → β) (hi : Set.InjOn f ↑V) (hm : ∀ x ∈ V, f x ∈ W) (hn : V.card = W.card)
      (hp : P β W) : P α V := by
    intro a b t H e X Y ha hb ht ho hl hg he hx hy hr
    let F : Finset α → Finset β := Finset.image f
    have hc (g) (mg : g ∈ H) : (F g).card = g.card :=
      card_image_of_injOn (hi.mono (show (g : Set α) ⊆ V from ho g mg))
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
    rw [hn, ← hc e he, ← cs X (fun g h => (hx g h).1), ← cs Y (fun g h => (hy g h).1)]
    apply hp a b t (H.image F) (F e) (X.image F) (Y.image F) ha hb ht
    · intro g mg
      obtain ⟨j,mj,rfl⟩ := mem_image.mp mg
      exact image_subset_iff.mpr (fun v hv => hm v (ho j mj hv))
    · intro g mg j mj hne
      obtain ⟨u,mu,rfl⟩ := mem_image.mp mg
      obtain ⟨v,mv,rfl⟩ := mem_image.mp mj
      rw [hit u mu v mv]
      exact hl u mu v mv (fun h => hne (congrArg F h))
    · intro g mg
      obtain ⟨j,mj,rfl⟩ := mem_image.mp mg
      rw [hc j mj]
      exact hg j mj
    · exact mem_image_of_mem F he
    · intro g mg
      obtain ⟨j,mj,rfl⟩ := mem_image.mp mg
      obtain ⟨h,hne,hij,hs⟩ := hx j mj
      refine ⟨mem_image_of_mem F h, fun q => hne (hiF h he q), ?_, ?_⟩
      · rwa [hit e he j h]
      · rwa [hc e he, hc j h]
    · intro g mg
      obtain ⟨j,mj,rfl⟩ := mem_image.mp mg
      obtain ⟨h,hne,hij,hs⟩ := hy j mj
      refine ⟨mem_image_of_mem F h, fun q => hne (hiF h he q), ?_, ?_⟩
      · rwa [hit e he j h]
      · rwa [hc e he, hc j h]
    · rwa [hc e he]
  have nz (g j : Finset ℕ) : ¬ Disjoint g j ↔ 0 < (g ∩ j).card := by
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.card_pos, Finset.nonempty_iff_ne_empty]
  constructor
  · intro h n a b t H e X Y ha hb ht hl hg he sx hx sy hy _r _m1 _m2 hr
    have pn : P ℕ (range n) := by
      intro u v w G i I J hu hv hw onG lin large mi hI hJ hi
      apply h u v w hu hv hw (range n) G onG lin large i mi I J
      · exact fun g mg => mem_filter.mpr ⟨(hI g mg).1, (hI g mg).2.1, (nz i g).mpr (hI g mg).2.2.1⟩
      · exact fun g mg => mem_filter.mpr ⟨(hJ g mg).1, (hJ g mg).2.1, (nz i g).mpr (hJ g mg).2.2.1⟩
      · exact fun g mg => (hI g mg).2.2.2
      · exact fun g mg => (hJ g mg).2.2.2.symm
      · exact hi
    have pk := transfer (univ : Finset (Fin n)) (range n) Fin.val Fin.val_injective.injOn
      (fun i _ => mem_range.mpr i.isLt) (by simp) pn
    have ans := pk a b t H e X Y ha hb ht (fun g _ => subset_univ _) hl hg he
      (fun g mg => by
        obtain ⟨hv,hne,hpos⟩ := mem_filter.mp (sx mg)
        exact ⟨hv,hne,hpos,hx g mg⟩)
      (fun g mg => by
        obtain ⟨hv,hne,hpos⟩ := mem_filter.mp (sy mg)
        exact ⟨hv,hne,hpos,hy g mg⟩) hr
    rwa [Finset.card_univ, Fintype.card_fin] at ans
  · intro h a b t ha hb ht V H onH lin large e he _r X Y sx sy hx hy hr
    have pn : P (Fin V.card) univ := by
      intro u v w G i I J hu hv hw _ hl hg mi hI hJ hi
      rw [Finset.card_univ, Fintype.card_fin]
      apply h V.card u v w G i I J hu hv hw hl hg mi
      · exact fun g mg => mem_filter.mpr ⟨(hI g mg).1, (hI g mg).2.1, (hI g mg).2.2.1⟩
      · exact fun g mg => (hI g mg).2.2.2
      · exact fun g mg => mem_filter.mpr ⟨(hJ g mg).1, (hJ g mg).2.1, (hJ g mg).2.2.1⟩
      · exact fun g mg => (hJ g mg).2.2.2
      · exact hi
    have hv : 0 < V.card := by
      have hk : (1:ℝ) + b < e.card := hr
      have hq : 0 < (e.card:ℝ) := by linarith only [hk,hb]
      exact lt_of_lt_of_le (by exact_mod_cast hq) (card_le_card (onH e he))
    let f (x : ℕ) : Fin V.card :=
      if h : x ∈ V then (V.orderIsoOfFin rfl).symm ⟨x,h⟩ else ⟨0,hv⟩
    have hf : Set.InjOn f ↑V := by
      intro j hj k hk eq
      change j ∈ V at hj
      change k ∈ V at hk
      simp only [f, dif_pos hj, dif_pos hk] at eq
      exact congrArg Subtype.val ((V.orderIsoOfFin rfl).symm.injective eq)
    apply transfer V univ f hf (fun _ _ => mem_univ _) (by simp) pn a b t H e X Y ha hb ht onH lin large he
    · intro g mg
      obtain ⟨m,hne,nd⟩ := mem_filter.mp (sx mg)
      exact ⟨m,hne,(nz e g).mp nd,hx g mg⟩
    · intro g mg
      obtain ⟨m,hne,nd⟩ := mem_filter.mp (sy mg)
      exact ⟨m,hne,(nz e g).mp nd,(hy g mg).symm⟩
    · exact hr

end Sub.S3635s18
