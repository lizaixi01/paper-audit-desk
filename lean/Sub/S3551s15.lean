import Mathlib
import Audit.A3551
import Audit.A3551s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3551s15

open Audit.A3551 Audit.A3551s15 Finset
variable {q r p : ℕ}

private theorem edge {e : Finset (Fin q × Fin p)} :
    e ∈ completeQPartiteRGraph q r p ↔ IsEdge r q p e := by
  rw [completeQPartiteRGraph, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hc⟩, hi⟩
    exact ⟨hc, fun _ hx _ hy => card_image_iff.mp (hi.trans hc.symm) hx hy⟩
  · rintro ⟨hc, hi⟩
    exact ⟨⟨subset_univ _, hc⟩, (card_image_iff.mpr (fun _ hx _ hy => hi _ hx _ hy)).trans hc⟩

private theorem toSet {U : Finset (Finset (Fin q × Fin p))}
    (hr : 2 ≤ r) (hq : r < q)
    (h : IsKrqDecomp q r (completeQPartiteRGraph q r p) U) :
    IsDecomposition r q p (↑U) := by
  constructor
  · intro Q hQ
    obtain ⟨hc, hs⟩ := h.1 Q hQ
    refine ⟨hc, ?_⟩
    intro x hx y hy hxy
    have hp : ({x,y} : Finset (Fin q × Fin p)) ⊆ Q := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · simpa only [mem_singleton.mp hz] using hy
    have hl : ({x,y} : Finset (Fin q × Fin p)).card ≤ 2 :=
      (card_insert_le x {y}).trans (by simp)
    obtain ⟨u, hsub, hu, hu'⟩ := exists_subsuperset_card_eq hp (hl.trans hr) (hc.symm ▸ hq.le)
    have huq := hs (mem_powersetCard.mpr ⟨hu, hu'⟩)
    exact (edge.mp huq).2 x (hsub (by simp)) y (hsub (by simp)) hxy
  · intro e he
    apply (existsUnique_congr (p := fun Q => Q ∈ U ∧ e ∈ cliqueEdges r Q) ?_).mp (h.2 e (edge.mpr he))
    intro Q
    simp [cliqueEdges, mem_powersetCard, he.1]

private theorem toFinite {A : Set (Finset (Fin q × Fin p))} [Fintype A]
    (h : IsDecomposition r q p A) :
    IsKrqDecomp q r (completeQPartiteRGraph q r p) A.toFinset := by
  constructor
  · intro Q hQ
    obtain ⟨hc, hi⟩ := h.1 Q (Set.mem_toFinset.mp hQ)
    refine ⟨hc, ?_⟩
    intro e he
    obtain ⟨hs,hc'⟩ := mem_powersetCard.mp he
    exact edge.mpr ⟨hc', fun _ hx _ hy => hi _ (hs hx) _ (hs hy)⟩
  · intro e he
    have hg := edge.mp he
    apply (existsUnique_congr (p := fun Q => Q ∈ A ∧ e ⊆ Q) ?_).mp (h.2 e hg)
    intro Q
    simp [cliqueEdges, mem_powersetCard, hg.1]


private def line [NeZero p] (g : Fin q → Fin p) (b : Fin p) : Finset (Fin q × Fin p) :=
  univ.image fun i => (i,b + g i)

private theorem contains [NeZero p] {g : Fin q → Fin p} {b : Fin p} {x : Fin q × Fin p} :
    x ∈ line g b ↔ x.2 = b + g x.1 := by
  rcases x with ⟨i,t⟩
  simp [line, eq_comm]

private theorem decomp [NeZero p] (g : Fin q → Fin p) :
    IsDecomposition 1 q p (Set.range (line g)) := by
  constructor
  · rintro _ ⟨b,rfl⟩
    constructor
    · unfold line
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      exact fun i j h => congrArg Prod.fst h
    · intro x hx y hy he
      exact Prod.ext he (by rw [contains.mp hx, contains.mp hy, he])
  · intro e he
    obtain ⟨x,rfl⟩ := card_eq_one.mp he.1
    refine ⟨line g (x.2 - g x.1), ⟨⟨_,rfl⟩, singleton_subset_iff.mpr (contains.mpr ?_)⟩, ?_⟩
    · rw [sub_add_cancel]
    · rintro _ ⟨⟨b,rfl⟩,h⟩
      rw [contains.mp (singleton_subset_iff.mp h), add_sub_cancel_right]

private theorem intersects [NeZero p] (g : Fin q ↪ Fin p) (a b : Fin p) :
    ((line (fun _ : Fin q => 0) a) ∩ (line g b)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  have hxy : x.2 = y.2 := (contains.mp (mem_inter.mp hx).1).trans (contains.mp (mem_inter.mp hy).1).symm
  apply Prod.ext _ hxy
  apply g.injective
  exact add_left_cancel (((contains.mp (mem_inter.mp hx).2).symm.trans hxy).trans
    (contains.mp (mem_inter.mp hy).2))

private theorem disj [NeZero p] (g : Fin q → Fin p) {b c : Fin p} (D : Finset (Fin q × Fin p))
    (h : line g b ≠ line g c) : (line g b \ D) ∩ (line g c \ D) = ∅ := by
  apply disjoint_iff_inter_eq_empty.mp
  apply disjoint_left.mpr
  intro x hx hy
  apply h
  exact congrArg (line g) (add_right_cancel ((contains.mp (mem_sdiff.mp hx).1).symm.trans
    (contains.mp (mem_sdiff.mp hy).1)))

theorem solution : Audit.A3551.claim_15 ↔ Audit.A3551s15.claim_1 := by
  classical
  constructor
  · intro h q r p hr hq hp hlo hhi
    rcases hr.eq_or_lt with hr | h2
    · subst r
      letI : NeZero p := ⟨hp.ne_zero⟩
      have hqp : q ≤ p := (show q ≤ 8*q by omega).trans
        (Nat.lt_two_pow_self.le.trans hlo.le)
      let g := Fin.castLEEmb hqp
      refine ⟨_, _, decomp (fun _ : Fin q => (0 : Fin p)), decomp g, ?_, ?_⟩
      · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
        exact intersects g a b
      · rintro D _ _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ hbc _ _
        exact disj g D hbc
    · obtain ⟨U,V,hU,hV,hc,hd⟩ := h q r p hr hq hp hlo hhi
      refine ⟨↑U,↑V,toSet h2 hq hU,toSet h2 hq hV,?_,?_⟩
      · exact fun a ha b hb => hc a ha b hb
      · exact fun a ha b hb c hc hn he hf =>
          disjoint_iff_inter_eq_empty.mp (hd a ha b hb c hc hn he hf)
  · intro h q r p hr hq hp hlo hhi
    obtain ⟨U,V,hU,hV,hc,hd⟩ := h q r p hr hq hp hlo hhi
    refine ⟨U.toFinset, V.toFinset, toFinite hU, toFinite hV, ?_, ?_⟩
    · exact fun a ha b hb => hc a (Set.mem_toFinset.mp ha) b (Set.mem_toFinset.mp hb)
    · exact fun a ha b hb c hc hn he hf => disjoint_iff_inter_eq_empty.mpr
        (hd a (Set.mem_toFinset.mp ha) b (Set.mem_toFinset.mp hb) c (Set.mem_toFinset.mp hc) hn he hf)

end Sub.S3551s15
