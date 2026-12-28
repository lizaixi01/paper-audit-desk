import Mathlib
import Audit.A3805
import Audit.A3805s86

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3805s86

open Audit.A3805 Audit.A3805s86 Finset

private theorem complete_card (a b : ℕ) :
    indep (completeK a b) univ = 2 ^ a + 2 ^ b - 1 := by
  classical
  let L := leftCopy (Fin a) (Fin b)
  let R := rightCopy (Fin a) (Fin b)
  have hL (x : Fin a) : Sum.inl x ∈ L := mem_map.mpr ⟨x,mem_univ _,rfl⟩
  have hR (y : Fin b) : Sum.inr y ∈ R := mem_map.mpr ⟨y,mem_univ _,rfl⟩
  have h0 : L ∩ R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzl,hzr⟩ := mem_inter.mp hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hzl
    obtain ⟨j,_,h⟩ := mem_map.mp hzr
    cases h
  have h (S : Finset (Fin a ⊕ Fin b)) : stableIn (completeK a b) S ↔ S ⊆ L ∨ S ⊆ R := by
    constructor
    · intro st
      by_cases hsl : S ⊆ L
      · exact Or.inl hsl
      obtain ⟨z,hz,hn⟩ := not_subset.mp hsl
      right
      intro w hw
      cases z with
      | inl x => exact (hn (hL x)).elim
      | inr y =>
        cases w with
        | inl x => exact (st _ hw _ hz True.intro).elim
        | inr t => exact hR t
    · rintro (hl|hr) x hx y hy
      · obtain ⟨i,_,rfl⟩ := mem_map.mp (hl hx)
        obtain ⟨j,_,rfl⟩ := mem_map.mp (hl hy)
        exact id
      · obtain ⟨i,_,rfl⟩ := mem_map.mp (hr hx)
        obtain ⟨j,_,rfl⟩ := mem_map.mp (hr hy)
        exact id
  unfold indep
  have hfilter : (univ.powerset.filter (stableIn (completeK a b))) = L.powerset ∪ R.powerset := by
    ext S
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_union, h]
  rw [hfilter]
  have t := card_union_add_card_inter L.powerset R.powerset
  rw [← powerset_inter_eq_inter, h0, card_powerset, card_empty, pow_zero, card_powerset, card_powerset] at t
  have hl : L.card = a := by simp [L,leftCopy]
  have hr : R.card = b := by simp [R,rightCopy]
  rw [hl,hr] at t
  omega

private theorem sameFilter {A : Type} {s : Finset A} {p : A → Prop} {i j : DecidablePred p} :
    (@Finset.filter A p i s).card = (@Finset.filter A p j s).card := by
  have h : i = j := Subsingleton.elim _ _
  subst j
  rfl

private theorem d_deg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    deg G univ u = degreeOf G u := by
  unfold deg nb degreeOf
  exact sameFilter

private theorem d_indep {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : indep G univ = indepCount G := by
  unfold indep indepCount
  exact sameFilter

private theorem ordered_prod {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V → V → ℝ) (w : Finset V → ℝ)
    (hw : ∀ i j, G.Adj i j → z i j = w {i,j}) :
    onEdges G univ z =
      ∏ S ∈ (univ.powerset.filter fun S : Finset V =>
        S.card = 2 ∧ ∃ u ∈ S, ∃ v ∈ S, G.Adj u v), w S := by
  classical
  let T (i : V) := (nb G univ i).filter (earlier i)
  have hm (i j : V) :
      (⟨i,j⟩ : Σ _ : V, V) ∈ univ.sigma (fun i => T i) ↔ G.Adj i j ∧ earlier i j := by
    simp only [T, nb, mem_sigma, mem_univ, true_and, mem_filter]
  have hp : onEdges G univ z =
      ∏ a ∈ univ.sigma (fun i => T i), z a.1 a.2 := by
    rw [prod_sigma]
    rfl
  rw [hp]
  apply prod_bij (fun a _ => {a.1, a.2})
  · rintro ⟨i,j⟩ h
    have hij := ((hm i j).mp h).1
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      card_pair_eq_two_iff.mpr hij.ne,i,by simp,j,by simp,hij⟩
  · rintro ⟨i,j⟩ h ⟨x,y⟩ k e
    have ij := ((hm i j).mp h).2
    have xy := ((hm x y).mp k).2
    change ({i,j} : Finset V) = {x,y} at e
    have hi : i = x ∨ i = y := by
      simpa only [mem_insert, mem_singleton] using (show i ∈ ({x,y} : Finset V) from by rw [← e]; simp)
    have hj : j = x ∨ j = y := by
      simpa only [mem_insert, mem_singleton] using (show j ∈ ({x,y} : Finset V) from by rw [← e]; simp)
    unfold earlier at ij xy
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | rfl | exact (lt_irrefl _ ij).elim | exact (lt_asymm ij xy).elim
  · intro S hs
    obtain ⟨hc,i,hi,j,hj,hij⟩ := (mem_filter.mp hs).2
    have hp : ({i,j} : Finset V) = S := by
      apply eq_of_subset_of_card_le
      · exact insert_subset hi (singleton_subset_iff.mpr hj)
      · rw [hc, card_pair_eq_two_iff.mpr hij.ne]
    rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne hij.ne) with ht|ht
    · exact ⟨⟨i,j⟩,(hm i j).mpr ⟨hij,ht⟩, hp⟩
    · exact ⟨⟨j,i⟩,(hm j i).mpr ⟨hij.symm,ht⟩,(pair_comm j i).trans hp⟩
  · rintro ⟨i,j⟩ h
    exact hw i j ((hm i j).mp h).1

private theorem edgeFormula {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    onEdges G univ (fun i j =>
      (indep (completeK (deg G univ i) (deg G univ j)) univ : ℝ) ^
       (1 / ((deg G univ i : ℝ) * deg G univ j))) = edgeProduct G := by
  unfold edgeProduct
  apply ordered_prod
  intro i j h
  simp only [complete_card, d_deg, sum_pair h.ne, prod_pair h.ne]
  rfl

theorem solution : Audit.A3805.claim_86 ↔ Audit.A3805s86.claim_1 := by
  constructor
  · intro h V _ _ G _ hd hu
    rw [← d_indep, ← edgeFormula]
    apply h V G
    · intro i _
      rw [d_deg]
      exact Nat.pos_of_ne_zero (hd i)
    · intro i
      rw [d_deg]
      exact hu i
  · intro h V _ _ G hd hu
    classical
    rw [d_indep, edgeFormula]
    apply h V G
    · intro i
      rw [← d_deg]
      exact (hd i (mem_univ i)).ne'
    · intro i
      rw [← d_deg]
      exact hu i

end Sub.S3805s86
