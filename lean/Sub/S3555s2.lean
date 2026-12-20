import Mathlib
import Audit.A3555
import Audit.A3555s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3555s2

set_option maxHeartbeats 100000 in
theorem partition_refine {X : Type} (k : ℕ) (R : Fin k → Set X)
    (hc : ∀ x : X, ∃ i, x ∈ R i) :
    ∃ T : Finset (Set X), T.card ≤ k ∧
      (∀ r ∈ T, r.Nonempty) ∧ (∀ x : X, ∃ r ∈ T, x ∈ r) ∧
      (∀ r ∈ T, ∀ r' ∈ T, r ≠ r' → Disjoint r r') ∧
      (∀ r ∈ T, ∃ i, r ⊆ R i) := by
  classical
  let idx : X → Fin k := fun x => Classical.choose (hc x)
  let part : Fin k → Set X := fun i => {x | idx x = i}
  let T := (Finset.univ.image part).filter Set.Nonempty
  have hidx (x : X) : x ∈ R (idx x) := Classical.choose_spec (hc x)
  have hpart (r : Set X) (hr : r ∈ T) : ∃ i, part i = r := by
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
    exact ⟨i,he⟩
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · exact (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans_eq (by rw [Finset.card_univ,Fintype.card_fin]))
  · intro r hr
    exact (Finset.mem_filter.mp hr).2
  · intro x
    refine ⟨part (idx x),?_,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨idx x,Finset.mem_univ _,rfl⟩,⟨x,rfl⟩⟩
  · intro r hr r' hr' hne
    obtain ⟨i,rfl⟩ := hpart r hr
    obtain ⟨j,rfl⟩ := hpart r' hr'
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hne (congrArg part (hi.symm.trans hj))
  · intro r hr
    obtain ⟨i,rfl⟩ := hpart r hr
    refine ⟨i,?_⟩
    intro x hx
    change idx x = i at hx
    exact hx ▸ hidx x

set_option maxHeartbeats 100000 in
theorem convex_bridge {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (e : X ≃ₗ[ℝ] Y) (S : Finset X) (x : X) :
    e x ∈ convexHull ℝ (↑(S.map e.toEquiv.toEmbedding) : Set Y) ↔ x ∈ convexHull ℝ (S : Set X) := by
  rw [Finset.coe_map]
  have he := e.toLinearMap.image_convexHull (S : Set X)
  change e '' convexHull ℝ (S : Set X) = convexHull ℝ (e '' (S : Set X)) at he
  change e x ∈ convexHull ℝ (e '' (S : Set X)) ↔ _
  rw [← he]
  constructor
  · rintro ⟨y,hy,hyx⟩
    exact (e.injective hyx) ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

set_option maxHeartbeats 100000 in
def coordinates (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ _

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3555.claim_2 ↔ Audit.A3555s2.claim_1 := by
  unfold Audit.A3555.claim_2 Audit.A3555s2.claim_1
  classical
  constructor
  · intro H d n hn P hP
    by_cases hd : d = 0
    · subst d
      refine ⟨{Set.univ},?_,?_,?_,?_,?_⟩
      · norm_num [Finset.card_singleton]
      · intro r hr
        rcases Finset.mem_singleton.mp hr with rfl
        exact ⟨0,Set.mem_univ _⟩
      · intro q
        exact ⟨Set.univ,Finset.mem_singleton_self _,Set.mem_univ _⟩
      · intro r hr r' hr' hne
        rcases Finset.mem_singleton.mp hr with rfl
        rcases Finset.mem_singleton.mp hr' with rfl
        exact absurd rfl hne
      · intro r hr q hq q' hq' S hSP hSc
        rw [Subsingleton.elim q q']
    · let e := coordinates d
      let P' : Finset (Fin d → ℝ) := P.map e.toEquiv.toEmbedding
      have hP' : P'.card = n := (Finset.card_map _).trans hP
      obtain ⟨k,R,hk,hcov,hs⟩ := H d n (by omega) hn P' hP'
      let Q : Fin k → Set (EuclideanSpace ℝ (Fin d)) := fun i => e ⁻¹' R i
      have hQ (q : EuclideanSpace ℝ (Fin d)) : ∃ i, q ∈ Q i := hcov (e q)
      obtain ⟨T,hT,hne,hTc,hdis,hsub⟩ := partition_refine k Q hQ
      refine ⟨T,hT.trans hk,hne,hTc,hdis,?_⟩
      intro r hr q hq q' hq' S hSP hSc
      obtain ⟨i,hi⟩ := hsub r hr
      let S' := S.map e.toEquiv.toEmbedding
      have hm : S' ∈ P'.powersetCard (d+1) := by
        apply Finset.mem_powersetCard.mpr
        exact ⟨Finset.map_subset_map.mpr hSP,(Finset.card_map _).trans hSc⟩
      exact (convex_bridge e S q).symm.trans ((hs i (e q) (e q') (hi hq) (hi hq') S' hm).trans (convex_bridge e S q'))
  · intro H d n hd hn P hP
    let e := (coordinates d).symm
    let P' : Finset (EuclideanSpace ℝ (Fin d)) := P.map e.toEquiv.toEmbedding
    have hP' : P'.card = n := (Finset.card_map _).trans hP
    obtain ⟨T,hT,hne,hcov,hdis,hs⟩ := H d n hn P' hP'
    let f : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let R : Fin T.card → Set (Fin d → ℝ) := fun i => e ⁻¹' (f i).val
    refine ⟨T.card,R,hT,?_,?_⟩
    · intro x
      obtain ⟨r,hr,hx⟩ := hcov (e x)
      obtain ⟨i,hi⟩ := f.surjective ⟨r,hr⟩
      refine ⟨i,?_⟩
      change e x ∈ (f i).val
      rw [hi]
      exact hx
    · intro i x y hx hy S hS
      obtain ⟨hSP,hSc⟩ := Finset.mem_powersetCard.mp hS
      let S' := S.map e.toEquiv.toEmbedding
      have hm : S' ⊆ P' := Finset.map_subset_map.mpr hSP
      have hSc' : S'.card = d+1 := (Finset.card_map _).trans hSc
      exact (convex_bridge e S x).symm.trans ((hs (f i).val (f i).property (e x) hx (e y) hy S' hm hSc').trans (convex_bridge e S y))

end Sub.S3555s2
