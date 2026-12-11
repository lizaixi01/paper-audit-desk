import Mathlib
import Audit.A1674

set_option autoImplicit false

namespace Sub.S2199

private lemma reach_neighbor_of_walk {V : Type*} {G : SimpleGraph V} {v : V} :
    ∀ {x : V}, G.Walk x v →
      ∀ (hx : x ≠ v), ∃ (u : {y : V // y ≠ v}), G.Adj u.1 v ∧
        (G.induce {y : V | y ≠ v}).Reachable ⟨x, hx⟩ u
  | _, .nil, hx => absurd rfl hx
  | x, .cons hadj p', hx => by
    rename_i y
    by_cases hy : y = v
    · subst hy
      exact ⟨⟨x, hx⟩, hadj, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨u, huv, hreach⟩ := reach_neighbor_of_walk p' hy
      exact ⟨u, huv, SimpleGraph.Reachable.trans
        (SimpleGraph.Adj.reachable (show (G.induce {z : V | z ≠ v}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj))
        hreach⟩

theorem solution : Audit.A1674.claim_4 := by
  intro D hD W B _ _ _ _ hw G v
  classical
  let G0 := Audit.A1674.cgGraph G
  let H := G0.induce {x : W ⊕ B | x ≠ v}
  haveI hne : Nonempty {x : W ⊕ B | x ≠ v} := by
    obtain ⟨w₀⟩ := hw
    by_cases hwv : (Sum.inl w₀ : W ⊕ B) = v
    · exact ⟨⟨Sum.inr (G.edge 0 w₀), by simp [← hwv]⟩⟩
    · exact ⟨⟨Sum.inl w₀, hwv⟩⟩
  refine ⟨fun x y => ?_⟩
  let C : Finset (W ⊕ B) :=
    Finset.univ.filter (fun z => ∃ hz : z ≠ v, H.Reachable x ⟨z, hz⟩)
  have hmem_of_reach : ∀ {z : W ⊕ B} (hz : z ≠ v), H.Reachable x ⟨z, hz⟩ → z ∈ C :=
    fun hz hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hr⟩
  have hreach_of_mem : ∀ {z : W ⊕ B}, z ∈ C → ∃ hz : z ≠ v, H.Reachable x ⟨z, hz⟩ := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2
  have hclosed : ∀ {a b : W ⊕ B}, a ∈ C → b ≠ v → G0.Adj a b → b ∈ C := by
    intro a b ha hbv hab
    obtain ⟨ha_ne, hax⟩ := hreach_of_mem ha
    exact hmem_of_reach hbv (hax.trans (SimpleGraph.Adj.reachable
      (show H.Adj ⟨a, ha_ne⟩ ⟨b, hbv⟩ from hab)))
  obtain ⟨px⟩ := G.conn x.1 v
  obtain ⟨u₀, hu₀v, hxu₀⟩ := reach_neighbor_of_walk px x.2
  have hu₀C : u₀.1 ∈ C := hmem_of_reach u₀.2 hxu₀
  have hall_nbr : ∀ z : W ⊕ B, G0.Adj z v → z ∈ C := by
    rcases v with vw | vb
    · let WC : Finset W := Finset.univ.filter (fun w => Sum.inl w ∈ C)
      let BC : Finset B := Finset.univ.filter (fun b => Sum.inr b ∈ C)
      have hvw_not : vw ∉ WC := by
        intro hmem
        obtain ⟨hne_vw, _⟩ := hreach_of_mem (Finset.mem_filter.mp hmem).2
        exact hne_vw rfl
      have hcard_c : ∀ c : Fin (D + 1),
          (G.edge c vw ∈ BC → BC.card = WC.card + 1) ∧
          (G.edge c vw ∉ BC → BC.card = WC.card) := by
        intro c
        have himg_sub : WC.image (G.edge c) ⊆ BC := by
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨w, hw, rfl⟩
          have hwC : Sum.inl w ∈ C := (Finset.mem_filter.mp hw).2
          have hadj : G0.Adj (Sum.inl w) (Sum.inr (G.edge c w)) := by
            simp [G0, Audit.A1674.cgGraph]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclosed hwC (by simp) hadj⟩
        have hb_cases : ∀ b ∈ BC, b = G.edge c vw ∨ b ∈ WC.image (G.edge c) := by
          intro b hb
          by_cases hbv : b = G.edge c vw
          · exact Or.inl hbv
          · right
            refine Finset.mem_image.mpr ⟨(G.edge c).symm b, ?_, by simp⟩
            have hne_vw : (G.edge c).symm b ≠ vw := fun h => hbv (by simp [← h])
            have hadj : G0.Adj (Sum.inr b) (Sum.inl ((G.edge c).symm b)) := by
              simp [G0, Audit.A1674.cgGraph]
              exact ⟨c, by simp⟩
            have hbC : Sum.inr b ∈ C := (Finset.mem_filter.mp hb).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hclosed hbC (fun h => hne_vw (Sum.inl.inj h)) hadj⟩
        have hnot_img : G.edge c vw ∉ WC.image (G.edge c) := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨w, hw, heq⟩
          exact hvw_not ((G.edge c).injective heq ▸ hw)
        have himg_card : (WC.image (G.edge c)).card = WC.card :=
          Finset.card_image_of_injective _ (G.edge c).injective
        constructor
        · intro hmem
          have hEq : BC = insert (G.edge c vw) (WC.image (G.edge c)) := by
            ext b
            constructor
            · intro hb
              rcases hb_cases b hb with rfl | hb'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem hb'
            · intro hb
              rcases Finset.mem_insert.mp hb with rfl | hb'
              · exact hmem
              · exact himg_sub hb'
          rw [hEq, Finset.card_insert_of_notMem hnot_img, himg_card]
        · intro hnot
          have hEq : BC = WC.image (G.edge c) := by
            ext b
            constructor
            · intro hb
              rcases hb_cases b hb with rfl | hb'
              · exact absurd hb hnot
              · exact hb'
            · exact fun hb => himg_sub hb
          rw [hEq, himg_card]
      have hc0 : ∃ c₀ : Fin (D + 1), G.edge c₀ vw ∈ BC := by
        rcases u₀ with ⟨wu | bu, hu_ne⟩
        · simp [G0, Audit.A1674.cgGraph] at hu₀v
        · simp [G0, Audit.A1674.cgGraph] at hu₀v
          obtain ⟨c₀, hc₀⟩ := hu₀v
          exact ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀ ▸ hu₀C⟩⟩
      obtain ⟨c₀, hc₀⟩ := hc0
      have hcard_eq : BC.card = WC.card + 1 := (hcard_c c₀).1 hc₀
      intro z hz
      rcases z with zw | zb
      · simp [G0, Audit.A1674.cgGraph] at hz
      · simp [G0, Audit.A1674.cgGraph] at hz
        obtain ⟨c, rfl⟩ := hz
        by_contra hzC
        have hnotBC : G.edge c vw ∉ BC := fun hm => hzC (Finset.mem_filter.mp hm).2
        have hcard_false := (hcard_c c).2 hnotBC
        omega
    · let WC : Finset W := Finset.univ.filter (fun w => Sum.inl w ∈ C)
      let BC : Finset B := Finset.univ.filter (fun b => Sum.inr b ∈ C)
      have hvb_not : vb ∉ BC := by
        intro hmem
        obtain ⟨hne_vb, _⟩ := hreach_of_mem (Finset.mem_filter.mp hmem).2
        exact hne_vb rfl
      have hcard_c : ∀ c : Fin (D + 1),
          ((G.edge c).symm vb ∈ WC → WC.card = BC.card + 1) ∧
          ((G.edge c).symm vb ∉ WC → WC.card = BC.card) := by
        intro c
        have himg_sub : BC.image (G.edge c).symm ⊆ WC := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
          have hbC : Sum.inr b ∈ C := (Finset.mem_filter.mp hb).2
          have hadj : G0.Adj (Sum.inr b) (Sum.inl ((G.edge c).symm b)) := by
            simp [G0, Audit.A1674.cgGraph]
            exact ⟨c, by simp⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclosed hbC (by simp) hadj⟩
        have hw_cases : ∀ w ∈ WC, w = (G.edge c).symm vb ∨ w ∈ BC.image (G.edge c).symm := by
          intro w hw
          by_cases hwv : w = (G.edge c).symm vb
          · exact Or.inl hwv
          · right
            refine Finset.mem_image.mpr ⟨G.edge c w, ?_, by simp⟩
            have hne_vb : G.edge c w ≠ vb := fun h => hwv (by simp [← h])
            have hadj : G0.Adj (Sum.inl w) (Sum.inr (G.edge c w)) := by
              simp [G0, Audit.A1674.cgGraph]
            have hwC : Sum.inl w ∈ C := (Finset.mem_filter.mp hw).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hclosed hwC (fun h => hne_vb (Sum.inr.inj h)) hadj⟩
        have hnot_img : (G.edge c).symm vb ∉ BC.image (G.edge c).symm := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨b, hb, heq⟩
          exact hvb_not ((G.edge c).symm.injective heq ▸ hb)
        have himg_card : (BC.image (G.edge c).symm).card = BC.card :=
          Finset.card_image_of_injective _ (G.edge c).symm.injective
        constructor
        · intro hmem
          have hEq : WC = insert ((G.edge c).symm vb) (BC.image (G.edge c).symm) := by
            ext w
            constructor
            · intro hw
              rcases hw_cases w hw with rfl | hw'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem hw'
            · intro hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact hmem
              · exact himg_sub hw'
          rw [hEq, Finset.card_insert_of_notMem hnot_img, himg_card]
        · intro hnot
          have hEq : WC = BC.image (G.edge c).symm := by
            ext w
            constructor
            · intro hw
              rcases hw_cases w hw with rfl | hw'
              · exact absurd hw (fun _ => hnot hw)
              · exact hw'
            · exact fun hw => himg_sub hw
          rw [hEq, himg_card]
      have hc0 : ∃ c₀ : Fin (D + 1), (G.edge c₀).symm vb ∈ WC := by
        rcases u₀ with ⟨wu | bu, hu_ne⟩
        · simp [G0, Audit.A1674.cgGraph] at hu₀v
          obtain ⟨c₀, hc₀⟩ := hu₀v
          have hwu : wu = (G.edge c₀).symm vb := by simp [← hc₀]
          exact ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu ▸ hu₀C⟩⟩
        · simp [G0, Audit.A1674.cgGraph] at hu₀v
      obtain ⟨c₀, hc₀⟩ := hc0
      have hcard_eq : WC.card = BC.card + 1 := (hcard_c c₀).1 hc₀
      intro z hz
      rcases z with zw | zb
      · simp [G0, Audit.A1674.cgGraph] at hz
        obtain ⟨c, hc⟩ := hz
        have hzw : zw = (G.edge c).symm vb := by simp [← hc]
        rw [hzw]
        by_contra hzC
        have hnotWC : (G.edge c).symm vb ∉ WC := fun hm => hzC (Finset.mem_filter.mp hm).2
        have hcard_false := (hcard_c c).2 hnotWC
        omega
      · simp [G0, Audit.A1674.cgGraph] at hz
  obtain ⟨py⟩ := G.conn y.1 v
  obtain ⟨u₁, hu₁v, hyu₁⟩ := reach_neighbor_of_walk py y.2
  obtain ⟨_, hxu₁⟩ := hreach_of_mem (hall_nbr u₁.1 hu₁v)
  exact hxu₁.trans hyu₁.symm

end Sub.S2199
