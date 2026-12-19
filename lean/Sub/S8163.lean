import Mathlib
import Audit.A3276

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8163

open Audit.A3276

open Finset

-- Deleting one arbitrary vertex from N(u) still leaves a total dominating set.
-- Otherwise the complementary graph has an isolating set of size at most two.
private lemma after_delete {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h : 3 ≤ iota Gᶜ) (u a z : α) :
    ∃ v ∈ (nbIn G univ u).erase a, G.Adj z v := by
  classical
  have hsmall : ({u,z} : Finset α).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  have hn : ¬ IsolSet Gᶜ {u,z} := fun hi => by
    have := iota_le Gᶜ hi
    omega
  unfold IsolSet IndepOn at hn
  push Not at hn
  obtain ⟨v,hv,w,hw,e⟩ := hn
  have hadj (b : α) (hb : b ∈ rem Gᶜ {u,z}) (c : α) (hc : c ∈ ({u,z} : Finset α)) :
      G.Adj c b := by
    have hh := mt mem_nbh.mpr (mem_rem.mp hb)
    by_contra hcb
    have hne : b ≠ c := by rintro rfl; exact hh (Or.inl hc)
    exact hh (Or.inr ⟨c,hc,(G.compl_adj b c).mpr ⟨hne,fun e' => hcb e'.symm⟩⟩)
  obtain ⟨b,hb,hne⟩ : ∃ b ∈ rem Gᶜ {u,z}, b ≠ a := by
    by_cases he : v = a
    · exact ⟨w,hw,he ▸ e.ne.symm⟩
    exact ⟨v,hv,he⟩
  exact ⟨b,mem_erase.mpr ⟨hne,mem_nbIn.mpr ⟨mem_univ _,hadj b hb u (by simp)⟩⟩,
    hadj b hb z (by simp)⟩

theorem prove_claim_6 : Audit.A3276.claim_6 := by
  classical
  rintro α _ _ G D _ ⟨u,hu⟩ h
  let N := nbIn G univ u
  have hN : N.card = D := hu
  obtain ⟨w,hw,_⟩ := after_delete G h u u u
  have hwN : w ∈ N := (mem_erase.mp hw).2
  let covers (X : Finset α) := ∀ z : α, ∃ v ∈ X, G.Adj z v
  let candidates := (N.erase w).powerset.filter covers
  have hc : candidates.Nonempty :=
    ⟨N.erase w,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),after_delete G h u w⟩⟩
  obtain ⟨X,hX,hmin⟩ := exists_min_image candidates Finset.card hc
  obtain ⟨hXN,hcov⟩ := mem_filter.mp hX
  have hs : X ⊆ N.erase w := mem_powerset.mp hXN
  have hwX : w ∉ X := fun hm => (mem_erase.mp (hs hm)).1 rfl
  have hXN' : X ⊆ N := hs.trans (erase_subset _ _)
  have hG : iota G ≤ X.card := by
    apply iota_le
    intro z hz
    exact False.elim (mem_rem.mp hz (mem_nbh.mpr (Or.inr (hcov z))))
  obtain ⟨x,hx,hwx⟩ := hcov w
  have hnot : ¬ covers (X.erase x) := by
    intro he
    have hm := hmin (X.erase x) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset x X).trans hs),he⟩)
    exact (not_lt.mpr hm) (card_erase_lt_of_mem hx)
  unfold covers at hnot
  push Not at hnot
  obtain ⟨y,hy⟩ := hnot
  -- The complementary set leaves at most w and x.  These two are adjacent in G.
  let S := insert u (insert y ((N \ X).erase w))
  have only (z : α) (hz : z ∈ rem Gᶜ S) : z = w ∨ z = x := by
    have hh := mt mem_nbh.mpr (mem_rem.mp hz)
    have nz : z ∉ S := fun he => hh (Or.inl he)
    have adj (b : α) (hb : b ∈ S) : G.Adj b z := by
      by_contra hn
      have hne : z ≠ b := by rintro rfl; exact nz hb
      exact hh (Or.inr ⟨b,hb,(G.compl_adj z b).mpr ⟨hne,fun he => hn he.symm⟩⟩)
    have hzn : z ∈ N := mem_nbIn.mpr ⟨mem_univ _,adj u (by simp [S])⟩
    by_cases hm : z ∈ X
    · exact Or.inr (by
        by_contra hn
        exact hy z (mem_erase.mpr ⟨hn,hm⟩) (adj y (by simp [S])))
    exact Or.inl (by
      by_contra hn
      exact nz (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
        ⟨hn,mem_sdiff.mpr ⟨hzn,hm⟩⟩))))
  have hi : IsolSet Gᶜ S := by
    intro a ha b hb he
    obtain ⟨hne,hna⟩ := (G.compl_adj a b).mp he
    rcases only a ha with rfl | rfl <;> rcases only b hb with rfl | rfl
    · exact hne rfl
    · exact hna hwx
    · exact hna hwx.symm
    · exact hne rfl
  have hcard : S.card ≤ ((N \ X).erase w).card + 1 + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
  have hw' : w ∈ N \ X := mem_sdiff.mpr ⟨hwN,hwX⟩
  have ht := card_pos.mpr (show (N \ X).Nonempty from ⟨w,hw'⟩)
  rw [card_erase_of_mem hw',card_sdiff_of_subset hXN',hN] at hcard
  rw [card_sdiff_of_subset hXN',hN] at ht
  have := iota_le Gᶜ hi
  omega

end Sub.S8163
