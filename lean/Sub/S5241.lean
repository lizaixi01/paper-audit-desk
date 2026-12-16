import Audit.A4401
import Audit.A4401s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5241

open Audit.A4401
open Finset

universe u v

variable {V : Type u} {W : Type v}

def edgesAlong (e : V ≃ W) : Sym2 V ≃ Sym2 W where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv := by intro s; simp [Sym2.map_map]
  right_inv := by intro s; simp [Sym2.map_map]

def pull (e : V ≃ W) (T : Finset (Sym2 W)) : Finset (Sym2 V) :=
  T.map (edgesAlong e).symm.toEmbedding

theorem belongs (e : V ≃ W) (T : Finset (Sym2 W)) (x : Sym2 V) :
    x ∈ pull e T ↔ edgesAlong e x ∈ T := by
  rw [pull,mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  intro h
  exact ⟨_,h,(edgesAlong e).symm_apply_apply _⟩

theorem cut_map (e : V ≃ W) (G : SimpleGraph W) (T : Finset (Sym2 W)) :
    cutGraph (G.comap e) (pull e T) = (cutGraph G T).comap e := by
  ext a b
  simp only [cutGraph,SimpleGraph.deleteEdges_adj,SimpleGraph.comap_adj,mem_coe,belongs]
  rfl

theorem cc_map (e : V ≃ W) [Fintype V] [Fintype W] (G : SimpleGraph W) :
    cc (G.comap e) = cc G := Nat.card_congr (SimpleGraph.Iso.comap e G).connectedComponentEquiv

theorem inGraph (e : V ≃ W) (G : SimpleGraph W) (x : Sym2 V) :
    edgesAlong e x ∈ G.edgeSet ↔ x ∈ (G.comap e).edgeSet :=
  (SimpleGraph.Iso.comap e G).map_mem_edgeSet_iff

theorem good_map (e : V ≃ W) (G : SimpleGraph W) (w : Sym2 W → ℝ)
    (h : ∀ x ∈ G.edgeSet, 0 < w x) :
    ∀ x ∈ (G.comap e).edgeSet, 0 < (w ∘ edgesAlong e) x :=
  fun x hx => h _ ((inGraph e G x).mpr hx)

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem pullSum (e : V ≃ W) (w : Sym2 W → ℝ) (T : Finset (Sym2 W)) :
    ew (w ∘ edgesAlong e) (pull e T) = ew w T := by
  simp [ew,pull]

theorem split_map (e : V ≃ W) (G : SimpleGraph W) (r : ℕ) (T : Finset (Sym2 W)) :
    IsSplit (G.comap e) r (pull e T) ↔ IsSplit G r T := by
  unfold IsSplit
  rw [cut_map,cc_map,cc_map]
  apply and_congr_left'
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := (edgesAlong e).surjective y
    exact (inGraph e G x).mpr (h ((belongs e _ _).mpr hy))
  intro h x hx
  exact (inGraph e G x).mp (h ((belongs e _ _).mp hx))

theorem minimal_map (e : V ≃ W) (G : SimpleGraph W) (w : Sym2 W → ℝ) (r : ℕ) (T : Finset (Sym2 W)) :
    IsMinSplit (w ∘ edgesAlong e) (G.comap e) r (pull e T) ↔ IsMinSplit w G r T := by
  unfold IsMinSplit
  rw [split_map,pullSum]
  apply and_congr_right'
  constructor
  · intro h S hs
    simpa only [pullSum] using h (pull e S) ((split_map e G r S).mpr hs)
  intro h S hs
  let A := S.map (edgesAlong e).toEmbedding
  have a : pull e A = S := by ext x; simp [belongs,A]
  rw [← a] at hs ⊢
  rw [pullSum]
  exact h A ((split_map e G r A).mp hs)


open Audit.A4401s3

theorem Sbridge {n : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ} (hr : 1 ≤ r) (C : Finset (EdgePair n)) :
    Split G r C ↔ IsSplit G r C := and_iff_right hr

theorem Mbridge {n : ℕ} {G : SimpleGraph (Fin n)} {w : EdgePair n → ℝ} {r : ℕ}
    (hr : 1 ≤ r) (C : Finset (EdgePair n)) :
    Minimum G w r C ↔ IsMinSplit w G r C := by
  unfold Minimum IsMinSplit
  simp only [Sbridge hr]
  rfl

theorem transport3 (h : Audit.A4401.claim_3.{u}) : Audit.A4401.claim_3.{v} := by
  intro X _ _ G w pos a k A B ha hk hA hB
  let e : ULift.{u} (Fin (Fintype.card X)) ≃ X :=
    Equiv.ulift.trans (Fintype.equivFin X).symm
  have z := h (G.comap e) (w ∘ edgesAlong e) (good_map e G w pos) a k
    (pull e A) (pull e B) ha hk ((minimal_map e G w a A).mpr hA) ((split_map e G k B).mpr hB)
  simpa only [pullSum] using z

theorem common : Audit.A4401.claim_3.{0} ↔ Audit.A4401s3.claim_1 := by
  constructor
  · intro h n G w pos a k ha hk A B hA hB
    have z := h G w pos a k A B ha hk ((Mbridge ha A).mp hA) ((Sbridge (by omega : 1 ≤ k) B).mp hB)
    rw [ratioF,mul_div_assoc] at z
    exact z
  intro h X _ _ G w pos a k A B ha hk hA hB
  let e := (Fintype.equivFin X).symm
  have z := h _ (G.comap e) (w ∘ edgesAlong e) (good_map e G w pos) a k ha hk
    (pull e A) (pull e B) ((Mbridge ha _).mpr ((minimal_map e G w a A).mpr hA))
    ((Sbridge (by omega : 1 ≤ k) _).mpr ((split_map e G k B).mpr hB))
  change ew _ _ / ew _ _ ≤ _ at z
  rw [pullSum,pullSum] at z
  rw [ratioF,mul_div_assoc]
  exact z

theorem solution : Audit.A4401.claim_3.{u} ↔ Audit.A4401s3.claim_1 :=
  (show Audit.A4401.claim_3.{u} ↔ Audit.A4401.claim_3.{0} from ⟨transport3,transport3⟩).trans common

end Sub.S5241
