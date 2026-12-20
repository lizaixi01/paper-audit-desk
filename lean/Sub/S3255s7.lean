import Mathlib
import Audit.A3255
import Audit.A3255s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3255s7

set_option maxHeartbeats 100000 in
private theorem cross7 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    Audit.A3255.crossEdges G S T = Audit.A3255s7.eBetween G S T := by
  classical
  unfold Audit.A3255.crossEdges Audit.A3255s7.eBetween
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and,and_assoc]

set_option maxHeartbeats 100000 in
private theorem deg7 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Finset V) :
    Audit.A3255.degIn G v S = Audit.A3255s7.crossDeg G v S := by
  classical
  unfold Audit.A3255.degIn Audit.A3255s7.crossDeg
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

set_option maxHeartbeats 100000 in
private theorem vert7 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Audit.A3255s7.vertexDeg G v = G.degree v := by
  classical
  unfold Audit.A3255s7.vertexDeg SimpleGraph.degree
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,G.neighborFinset_eq_filter]

set_option maxHeartbeats 100000 in
private theorem half7 (x y : ℕ) : 2*x ≤ y ↔ (x:ℚ) ≤ (y:ℚ)/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<2),mul_comm (x:ℚ) 2]
  exact_mod_cast (Iff.rfl : 2*x ≤ y ↔ 2*x ≤ y)

set_option maxHeartbeats 100000 in
private theorem betweenMap7 {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : G ≃g H) (S T : Finset V) :
    Audit.A3255s7.eBetween H (S.map f.toEquiv.toEmbedding) (T.map f.toEquiv.toEmbedding) =
      Audit.A3255s7.eBetween G S T := by
  classical
  unfold Audit.A3255s7.eBetween
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (f.toEquiv.prodCongr f.toEquiv)
  intro p
  simp only [Equiv.prodCongr_apply,Finset.mem_map,Equiv.toEmbedding_apply,f.map_adj_iff]
  constructor
  · rintro ⟨h1,h2,ha⟩
    exact ⟨⟨p.1,h1,rfl⟩,⟨p.2,h2,rfl⟩,f.map_adj_iff.mpr ha⟩
  · rintro ⟨⟨a,ha,he⟩,⟨b,hb,hf⟩,hc⟩
    exact ⟨(f.injective he) ▸ ha,(f.injective hf) ▸ hb,f.map_adj_iff.mp hc⟩

set_option maxHeartbeats 100000 in
private theorem degMap7 {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : G ≃g H) (v : V) (T : Finset V) :
    Audit.A3255s7.crossDeg H (f v) (T.map f.toEquiv.toEmbedding) =
      Audit.A3255s7.crossDeg G v T := by
  classical
  unfold Audit.A3255s7.crossDeg
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv f.toEquiv
  intro p
  simp only [Finset.mem_map,Equiv.toEmbedding_apply,f.map_adj_iff]
  constructor
  · rintro ⟨hp,ha⟩
    exact ⟨⟨p,hp,rfl⟩,f.map_adj_iff.mpr ha⟩
  · rintro ⟨⟨a,ha,he⟩,hb⟩
    exact ⟨(f.injective he) ▸ ha,f.map_adj_iff.mp hb⟩

set_option maxHeartbeats 100000 in
private theorem vertMap7 {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : G ≃g H) (v : V) :
    Audit.A3255s7.vertexDeg H (f v) = Audit.A3255s7.vertexDeg G v := by
  unfold Audit.A3255s7.vertexDeg
  symm
  exact Nat.card_congr (Equiv.subtypeEquiv f.toEquiv (fun _ => f.map_adj_iff.symm))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3255.claim_7 ↔ Audit.A3255s7.claim_1 := by
  unfold Audit.A3255.claim_7 Audit.A3255s7.claim_1
  constructor
  · intro h n G hn hreg A B hab hcov hA hB
    classical
    have hreg' : G.IsRegularOfDegree (Fintype.card (Fin n)/2-1) := by
      intro v
      rw [Fintype.card_fin,← vert7]
      exact hreg v
    obtain ⟨hx,ha,hb⟩ := h (Fin n) G (by simpa only [Fintype.card_fin] using hn) hreg' A B hab hcov
      (by simpa only [Fintype.card_fin] using hA) (by simpa only [Fintype.card_fin] using hB)
    simp only [cross7,deg7] at hx ha hb
    exact ⟨hx,fun v hv => (half7 _ _).mp (ha v hv),fun v hv => (half7 _ _).mp (hb v hv)⟩
  · intro h V _ _ G _ hn hreg A B hab hcov hA hB
    classical
    let f := Fintype.equivFin V
    let H : SimpleGraph (Fin (Fintype.card V)) := G.comap f.symm
    let e : G ≃g H := (SimpleGraph.Iso.comap f.symm G).symm
    let A' := A.map e.toEquiv.toEmbedding
    let B' := B.map e.toEquiv.toEmbedding
    have hreg' : ∀ v, Audit.A3255s7.vertexDeg H v = Fintype.card V / 2 - 1 := by
      intro v
      obtain ⟨w,rfl⟩ := e.surjective v
      rw [vertMap7 G H e,vert7]
      exact hreg w
    have hab' : Disjoint A' B' := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hy
      exact Finset.disjoint_left.mp hab hu ((e.injective he) ▸ hv)
    have hcov' : A' ∪ B' = Finset.univ := by
      unfold A' B'
      rw [← Finset.map_union,hcov,Finset.map_univ_equiv]
    obtain ⟨hx,ha,hb⟩ := h (Fintype.card V) H hn hreg' A' B' hab' hcov'
      (by simpa only [A',Finset.card_map] using hA)
      (by simpa only [B',Finset.card_map] using hB)
    simp only [cross7,deg7]
    refine ⟨?_,?_,?_⟩
    · intro X hX
      have hx' := hx (X.map e.toEquiv.toEmbedding) (Finset.map_subset_map.mpr hX)
      simp only [A',B',← Finset.map_sdiff,betweenMap7 G H e,Finset.card_map] at hx'
      exact hx'
    · intro v hv
      have hh := ha (e v) (Finset.mem_map.mpr ⟨v,hv,rfl⟩)
      simp only [A',B',degMap7 G H e,betweenMap7 G H e] at hh
      exact (half7 _ _).mpr hh
    · intro v hv
      have hh := hb (e v) (Finset.mem_map.mpr ⟨v,hv,rfl⟩)
      simp only [A',B',degMap7 G H e,betweenMap7 G H e] at hh
      exact (half7 _ _).mpr hh

end Sub.S3255s7
