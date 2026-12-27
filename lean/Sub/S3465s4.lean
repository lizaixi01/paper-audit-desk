import Mathlib
import Audit.A3465
import Audit.A3465s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3465s4

open Audit.A3465 Audit.A3465s4

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem count_eq (X Y : Finset V) : fact2EdgeCount G X Y = pairEdges G X Y := by
  unfold fact2EdgeCount pairEdges
  apply congrArg Finset.card
  ext p
  simp

theorem density_eq (X Y : Finset V) : fact2Density G X Y = pairDensity G X Y := by
  unfold fact2Density pairDensity
  rw [count_eq]

theorem reg_eq (ε : ℝ) (U W : Finset V) :
    fact2EpsRegular G ε U W ↔ isEpsRegular G ε U W := by
  simp only [fact2EpsRegular, isEpsRegular, density_eq]
  constructor
  · rintro ⟨he, hu, hw, h⟩
    exact ⟨he, hu, hw, fun X hx Y hy => h X Y hx hy⟩
  · rintro ⟨he, hu, hw, h⟩
    exact ⟨he, hu, hw, fun X Y hx hy => h X hx Y hy⟩

universe u v

theorem dens_map {A : Type u} {B : Type v} (e : A ≃ B)
    (F : SimpleGraph A) (H : SimpleGraph B)
    (he : ∀ a b, F.Adj a b ↔ H.Adj (e a) (e b)) (S T : Finset A) :
    pairDensity H (S.map e.toEmbedding) (T.map e.toEmbedding) = pairDensity F S T := by
  classical
  have hc : pairEdges F S T = pairEdges H (S.map e.toEmbedding) (T.map e.toEmbedding) := by
    unfold pairEdges
    refine Finset.card_bij (fun a _ => (e a.1, e a.2)) ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      simpa only [Finset.mem_filter, Finset.mem_product, Finset.mem_map_equiv,
        e.symm_apply_apply, ← he] using h
    · intro a _ b _ h
      exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
    · rintro ⟨x,y⟩ h
      refine ⟨(e.symm x, e.symm y), ?_, by simp⟩
      simpa only [Finset.mem_filter, Finset.mem_product, Finset.mem_map_equiv,
        he, e.apply_symm_apply] using h
  simp only [pairDensity, Finset.card_map, hc]

theorem regular_map {A : Type u} {B : Type v} (e : A ≃ B)
    (F : SimpleGraph A) (H : SimpleGraph B)
    (he : ∀ a b, F.Adj a b ↔ H.Adj (e a) (e b)) (ε : ℝ) (S T : Finset A) :
    isEpsRegular H ε (S.map e.toEmbedding) (T.map e.toEmbedding) ↔ isEpsRegular F ε S T := by
  have surj (Z : Finset B) : ∃ Z' : Finset A, Z'.map e.toEmbedding = Z := by
    refine ⟨Z.map e.symm.toEmbedding, ?_⟩
    ext z
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, e.apply_symm_apply]
  simp only [isEpsRegular, Finset.map_nonempty, Finset.card_map]
  constructor
  · rintro ⟨a,b,c,h⟩
    refine ⟨a,b,c,?_⟩
    intro X hx Y hy
    simpa only [Finset.card_map, dens_map e F H he] using
      h (X.map e.toEmbedding) (Finset.map_subset_map.mpr hx)
        (Y.map e.toEmbedding) (Finset.map_subset_map.mpr hy)
  · rintro ⟨a,b,c,h⟩
    refine ⟨a,b,c,?_⟩
    intro X hx Y hy
    obtain ⟨X',rfl⟩ := surj X
    obtain ⟨Y',rfl⟩ := surj Y
    simpa only [Finset.card_map, dens_map e F H he] using
      h X' (Finset.map_subset_map.mp hx) Y' (Finset.map_subset_map.mp hy)

def slicing {A : Type*} (F : SimpleGraph A) : Prop :=
  ∀ (ε γ : ℝ) (U W X Y : Finset A),
    isEpsRegular F ε U W → ε < γ → X ⊆ U → Y ⊆ W →
    γ * (U.card : ℝ) ≤ (X.card : ℝ) →
    γ * (W.card : ℝ) ≤ (Y.card : ℝ) →
    isEpsRegular F (max (ε / γ) (2 * ε)) X Y ∧
    |pairDensity F U W - pairDensity F X Y| ≤ ε

theorem slice_transport {A : Type u} {B : Type v} (e : A ≃ B) (F : SimpleGraph A)
    (h : slicing (F.comap e.symm)) : slicing F := by
  have rel (a b : A) : F.Adj a b ↔ (F.comap e.symm).Adj (e a) (e b) := by
    simp only [SimpleGraph.comap_adj, e.symm_apply_apply]
  intro ε γ U W X Y
  simpa only [regular_map e F _ rel, Finset.map_subset_map, Finset.card_map, dens_map e F _ rel] using
    h ε γ (U.map e.toEmbedding) (W.map e.toEmbedding) (X.map e.toEmbedding) (Y.map e.toEmbedding)

theorem solution : Audit.A3465.claim_4 ↔ Audit.A3465s4.claim_1.{u} := by
  classical
  constructor
  · intro h W f F a ε γ U T X Y
    have hs : slicing F := slice_transport (Fintype.equivFin W) F (h _ _)
    simp only [reg_eq, density_eq]
    exact fun hr hx hy hg => hs ε γ U T X Y hr hg hx hy
  · intro h A f d F
    let e : A ≃ ULift.{u} A := Equiv.ulift.symm
    apply slice_transport e F
    intro ε γ U T X Y hr hg hx hy
    have t := h (F.comap e.symm) ε γ U T X Y
    simp only [reg_eq, density_eq] at t
    exact t hr hx hy hg

end Sub.S3465s4
