import Mathlib
import Audit.A3465
import Audit.A3465s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3465s7

open Audit.A3465 Audit.A3465s7

set_option maxHeartbeats 100000 in
theorem path_bridge {V : Type} (G : SimpleGraph V) (u w : V) (L : ℕ) :
    (∃ p : G.Walk u w, p.IsPath ∧ p.length = L) ↔ HasPathOfLength G u w L := by
  constructor
  · rintro ⟨p,hp,hl⟩
    let f : Fin (L+1) → V := fun i => p.getVert i.val
    refine ⟨f,?_,?_,?_,?_⟩
    · intro i j he
      apply Fin.ext
      exact hp.getVert_injOn (show i.val ≤ p.length by omega) (show j.val ≤ p.length by omega) he
    · exact p.getVert_zero
    · change p.getVert L = w
      rw [← hl,p.getVert_length]
    · intro i
      have hi : i.val < p.length := hl.symm ▸ i.isLt
      exact p.adj_getVert_succ hi
  · rintro ⟨f,hf,hu,hw,ha⟩
    let l := List.ofFn f
    have hn : l ≠ [] := by
      intro h
      have ht : l.length = L+1 := List.length_ofFn
      rw [h] at ht
      simp at ht
    have hc : l.IsChain G.Adj := List.isChain_ofFn.mpr (fun i hi => ha ⟨i,by omega⟩)
    let p := SimpleGraph.Walk.ofSupport (G := G) l hn hc
    have hhead : l.head hn = u := by
      change (List.ofFn f).head hn = u
      simpa [List.ofFn_succ] using hu
    have hlast : l.getLast hn = w := by
      change (List.ofFn f).getLast hn = w
      rw [List.getLast_ofFn_succ]
      exact hw
    let q := p.copy hhead hlast
    refine ⟨q,?_,?_⟩
    · apply SimpleGraph.Walk.IsPath.mk'
      rw [SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_ofSupport]
      exact List.nodup_ofFn_ofInjective hf
    · rw [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_ofSupport]
      simp only [l,List.length_ofFn,Nat.add_sub_cancel]

set_option maxHeartbeats 100000 in
theorem partition_bridge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (U W : Finset V) :
    (Disjoint U W ∧ U ∪ W = Finset.univ ∧
      ∀ x y : V, G.Adj x y → (x ∈ U ∧ y ∈ W) ∨ (x ∈ W ∧ y ∈ U)) ↔ IsBipartition G U W := by
  constructor
  · rintro ⟨hd,hu,h⟩
    refine ⟨fun x hx hy => Finset.disjoint_left.mp hd hx hy,?_,h⟩
    intro x
    exact Finset.mem_union.mp (hu.symm ▸ Finset.mem_univ x)
  · rintro ⟨hd,hu,h⟩
    refine ⟨Finset.disjoint_left.mpr (fun x hx hy => hd x hx hy),?_,h⟩
    ext x
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    exact hu x

set_option maxHeartbeats 100000 in
theorem density_bridge {V : Type} [DecidableEq V] (G : SimpleGraph V) (U W : Finset V) :
    pairDensity G U W = edgeDensity G U W := rfl

set_option maxHeartbeats 100000 in
theorem regular_bridge {V : Type} [DecidableEq V] (G : SimpleGraph V) (U W : Finset V) (ε : ℝ) (he : 0<ε) :
    isEpsRegular G ε U W ↔ EpsilonRegular G U W ε := by
  constructor
  · intro h
    exact ⟨h.2.1,h.2.2.1,fun X Y hX hY hx hy => h.2.2.2 X hX Y hY hx hy⟩
  · intro h
    exact ⟨he,h.1,h.2.1,fun X hX Y hY hx hy => h.2.2 X Y hX hY hx hy⟩

set_option maxHeartbeats 100000 in
theorem degree_bridge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = vertexDegree G v := by
  rw [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,vertexDegree]
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3465.claim_7 ↔ Audit.A3465s7.claim_1 := by
  unfold Audit.A3465.claim_7 Audit.A3465s7.claim_1
  constructor
  · intro h β hb hb'
    obtain ⟨n0,hn0⟩ := h β hb hb'
    refine ⟨n0,?_⟩
    intro n hn ε he he' V _ _ G U W hu hw hp hr hd ℓ hl hl' u w hu' hw' hdu hdw
    classical
    obtain ⟨hdis,hunion,hadj⟩ := (partition_bridge G U W).mpr hp
    have hv := hn0 n hn V G U W ε hdis hunion hadj hu hw he he' ((regular_bridge G U W ε he).mpr hr) (by rwa [density_bridge]) ℓ hl hl' u hu' w hw'
    rw [degree_bridge,degree_bridge] at hv
    exact (path_bridge G u w _).mp (hv hdu hdw)
  · intro h β hb hb'
    obtain ⟨n0,hn0⟩ := h β hb hb'
    refine ⟨n0,?_⟩
    intro n hn V _ _ G _ U W ε hdis hunion hadj hu hw he he' hr hd ℓ hl hl' u hu' w hw' hdu hdw
    have hp := (partition_bridge G U W).mp ⟨hdis,hunion,hadj⟩
    have hv := hn0 n hn ε he he' V G U W hu hw hp ((regular_bridge G U W ε he).mp hr) (by rwa [← density_bridge]) ℓ hl hl' u w hu' hw'
    rw [← degree_bridge,← degree_bridge] at hv
    exact (path_bridge G u w _).mpr (hv hdu hdw)

end Sub.S3465s7
