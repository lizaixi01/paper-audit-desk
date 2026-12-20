import Mathlib
import Audit.A3054
import Audit.A3054s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3054s2

set_option maxHeartbeats 100000 in
private theorem pathBridge3054 {V : Type} [Fintype V] (G : SimpleGraph V) :
    Audit.A3054.IsInducedFree G Audit.A3054.path4 ↔ Audit.A3054s2.threeEdgePathFree G := by
  classical
  unfold Audit.A3054.IsInducedFree Audit.A3054s2.threeEdgePathFree
  have hh : Audit.A3054.HasInducedSubgraph G Audit.A3054.path4 ↔
      ∃ X : Finset V, Audit.A3054s2.isThreeEdgePath (G.induce (X : Set V)) := by
    constructor
    · rintro ⟨f,hf⟩
      let X := Finset.univ.map f
      let w : Fin 4 → (X : Set V) := fun i => ⟨f i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
      have wi : Function.Injective w := fun i j h => f.injective (congrArg Subtype.val h)
      have wa (i j : Fin 4) : (G.induce (X : Set V)).Adj (w i) (w j) ↔ Audit.A3054.path4.Adj i j :=
        hf i j
      refine ⟨X,w 0,w 1,w 2,w 3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · exact fun h => (by norm_num : (0:Fin 4) ≠ 1) (wi h)
      · exact fun h => (by norm_num : (0:Fin 4) ≠ 2) (wi h)
      · exact fun h => (by norm_num : (0:Fin 4) ≠ 3) (wi h)
      · exact fun h => (by norm_num : (1:Fin 4) ≠ 2) (wi h)
      · exact fun h => (by norm_num : (1:Fin 4) ≠ 3) (wi h)
      · exact fun h => (by norm_num : (2:Fin 4) ≠ 3) (wi h)
      · exact (wa 0 1).mpr (by norm_num [Audit.A3054.path4])
      · exact (wa 1 2).mpr (by norm_num [Audit.A3054.path4])
      · exact (wa 2 3).mpr (by norm_num [Audit.A3054.path4])
      · exact fun h => (by norm_num [Audit.A3054.path4] : ¬ Audit.A3054.path4.Adj 0 2) ((wa 0 2).mp h)
      · exact fun h => (by norm_num [Audit.A3054.path4] : ¬ Audit.A3054.path4.Adj 0 3) ((wa 0 3).mp h)
      · exact fun h => (by norm_num [Audit.A3054.path4] : ¬ Audit.A3054.path4.Adj 1 3) ((wa 1 3).mp h)
      · intro x
        obtain ⟨i,_,hi⟩ := Finset.mem_map.mp (show x.val ∈ X from x.prop)
        have hx : x = w i := Subtype.ext hi.symm
        fin_cases i
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (Or.inl hx))
        · exact Or.inr (Or.inr (Or.inr hx))
    · rintro ⟨X,a,b,c,d,hab,hac,had,hbc,hbd,hcd,eab,ebc,ecd,nac,nad,nbd,_⟩
      let w : Fin 4 → (X : Set V) := ![a,b,c,d]
      have wi : Function.Injective w := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [w,hab,hac,had,hbc,hbd,hcd,Ne.symm hab,Ne.symm hac,Ne.symm had,Ne.symm hbc,Ne.symm hbd,Ne.symm hcd]
      have nca : ¬ (G.induce (X : Set V)).Adj c a := fun h => nac h.symm
      have nda : ¬ (G.induce (X : Set V)).Adj d a := fun h => nad h.symm
      have ndb : ¬ (G.induce (X : Set V)).Adj d b := fun h => nbd h.symm
      have wa (i j : Fin 4) : (G.induce (X : Set V)).Adj (w i) (w j) ↔ Audit.A3054.path4.Adj i j := by
        fin_cases i <;> fin_cases j <;>
          norm_num [w,Audit.A3054.path4,eab,ebc,ecd,eab.symm,ebc.symm,ecd.symm,nac,nad,nbd,nca,nda,ndb]
        all_goals first | exact eab | exact ebc | exact ecd | exact eab.symm | exact ebc.symm | exact ecd.symm | exact nac | exact nad | exact nbd | exact nca | exact nda | exact ndb
      refine ⟨⟨fun i => (w i).val,fun i j eq => wi (Subtype.ext eq)⟩,?_⟩
      exact wa
  rw [hh]
  exact not_exists

set_option maxHeartbeats 100000 in
private theorem freeIso3054 {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Audit.A3054.IsInducedFree G Audit.A3054.path4 ↔ Audit.A3054.IsInducedFree H Audit.A3054.path4 := by
  unfold Audit.A3054.IsInducedFree
  apply not_congr
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f.trans e.toEquiv.toEmbedding,fun i j => e.map_adj_iff.trans (hf i j)⟩
  · rintro ⟨f,hf⟩
    exact ⟨f.trans e.symm.toEquiv.toEmbedding,fun i j => e.symm.map_adj_iff.trans (hf i j)⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3054.claim_2 ↔ Audit.A3054s2.claim_1 := by
  unfold Audit.A3054.claim_2 Audit.A3054s2.claim_1
  constructor
  · intro h V _ G hn hf
    let f := (Fintype.equivFin V).symm
    let H := G.comap f
    let e : H ≃g G := SimpleGraph.Iso.comap f G
    have hfree := (freeIso3054 e).mpr ((pathBridge3054 G).mpr hf)
    have hc : Hᶜ = Gᶜ.comap f := by
      ext i j
      simp only [H,SimpleGraph.compl_adj,SimpleGraph.comap_adj,f.injective.ne_iff]
    have e' : Hᶜ ≃g Gᶜ := hc ▸ SimpleGraph.Iso.comap f Gᶜ
    have hh := h (Fintype.card V) H hn hfree
    rw [e.connected_iff,e'.connected_iff] at hh
    exact hh
  · intro h n G hn hf
    exact h (Fin n) G (by simpa only [Fintype.card_fin] using hn) ((pathBridge3054 G).mp hf)

end Sub.S3054s2
