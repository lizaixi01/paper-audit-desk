import Audit.A4888
import Audit.A4888s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5450

open Audit.A4888 Finset
open scoped Classical

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

abbrev Flats (V : Type) [AddCommGroup V] [Module ℝ V] := AffineSubspace ℝ V

noncomputable def liftFlat (e : V ≃ₗ[ℝ] W) : Flats V ↪ Flats W where
  toFun H := H.map e.toAffineMap
  inj' := by
    intro A B h
    change A.map e.toAffineMap = B.map e.toAffineMap at h
    ext x
    have a := AffineSubspace.mem_map_iff_mem_of_injective
      (s := A) (x := x) (f := e.toAffineMap) e.injective
    have b := AffineSubspace.mem_map_iff_mem_of_injective
      (s := B) (x := x) (f := e.toAffineMap) e.injective
    rw [← a, ← b, h]

theorem onLine (e : V ≃ₗ[ℝ] W) (H : Flats V) (x : V) :
    e x ∈ liftFlat e H ↔ x ∈ H :=
  AffineSubspace.mem_map_iff_mem_of_injective (f := e.toAffineMap) e.injective

theorem rankFlat (e : V ≃ₗ[ℝ] W) (H : Flats V) :
    Module.finrank ℝ (liftFlat e H).direction = Module.finrank ℝ H.direction := by
  change Module.finrank ℝ (H.map e.toAffineMap).direction = _
  rw [AffineSubspace.map_direction]
  exact e.finrank_map_eq _

theorem neEmpty (H : Flats V) {d : ℕ} (hd : 0 < d) (h : Module.finrank ℝ H.direction = d) :
    (H : Set V).Nonempty := by
  apply (AffineSubspace.nonempty_iff_ne_bot H).mpr
  intro he
  rw [he,AffineSubspace.direction_bot,finrank_bot] at h
  omega

noncomputable def ct (L : Finset (Flats V)) (x : V) : ℕ :=
  (L.filter fun l => x ∈ l).card

theorem ctLift (e : V ≃ₗ[ℝ] W) (L : Finset (Flats V)) (x : V) :
    ct (L.map (liftFlat e)) (e x) = ct L x := by
  unfold ct
  rw [filter_map,card_map]
  congr 1
  exact filter_congr fun a _ => onLine e a x

theorem allRank (e : V ≃ₗ[ℝ] W) (L : Finset (Flats V))
    (h : ∀ l ∈ L, Module.finrank ℝ l.direction = 1) :
    ∀ l ∈ L.map (liftFlat e), Module.finrank ℝ l.direction = 1 := by
  intro l hl
  obtain ⟨l,h',rfl⟩ := mem_map.mp hl
  exact (rankFlat e l).trans (h l h')

def cap (L : Finset (Flats V)) (B : ℕ) :=
  ∀ H : Flats V, Module.finrank ℝ H.direction = 2 → (L.filter fun l => l ≤ H).card ≤ B

theorem capLift (e : V ≃ₗ[ℝ] W) (L : Finset (Flats V)) (B : ℕ)
    (h : cap L B) : cap (L.map (liftFlat e)) B := by
  intro H p
  have hh := h (liftFlat e.symm H) ((rankFlat _ _).trans p)
  rw [filter_map,card_map]
  refine le_trans (le_of_eq (congrArg Finset.card (filter_congr ?_))) hh
  intro l _
  change l.map e.toAffineMap ≤ H ↔ l ≤ H.map e.symm.toAffineMap
  constructor
  · intro a x hx
    exact AffineSubspace.mem_map.mpr ⟨e x,a (AffineSubspace.mem_map_of_mem _ hx),e.symm_apply_apply x⟩
  · intro a y hy
    obtain ⟨x,hx,rfl⟩ := AffineSubspace.mem_map.mp hy
    obtain ⟨z,hz,he⟩ := AffineSubspace.mem_map.mp (a hx)
    change e.symm z = x at he
    change e x ∈ H
    rwa [← he,e.apply_symm_apply]

def Bound (V : Type) [AddCommGroup V] [Module ℝ V] : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : Finset (Flats V)) (S : Finset V) (B k : ℕ),
   (∀ l ∈ L, Module.finrank ℝ l.direction = 1) → 3 ≤ k → cap L B →
   (∀ x ∈ S, k ≤ ct L x ∧ ct L x ≤ 2*k) →
   (S.card : ℝ) ≤ C * ((L.card : ℝ)^((3:ℝ)/2) / (k:ℝ)^2 +
     (L.card:ℝ)*B/(k:ℝ)^3 + (L.card:ℝ)/k)

theorem transfer (e : V ≃ₗ[ℝ] W) (t : Bound W) : Bound V := by
  obtain ⟨C,hC,t⟩ := t
  refine ⟨C,hC,fun L S B k hL hk hB hS => ?_⟩
  have a := t _ (S.map e.toEquiv.toEmbedding) B k (allRank e L hL) hk (capLift e L B hB) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    change k ≤ ct _ (e x) ∧ ct _ (e x) ≤ 2*k
    rw [ctLift]
    exact hS x hx)
  simpa only [card_map] using a

open Audit.A4888s8

theorem solution : Audit.A4888.claim_8 ↔ Audit.A4888s8.claim_1 := by
  let e : Space 3 ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  constructor
  · intro h
    obtain ⟨C,hC,t⟩ := transfer e h
    exact ⟨C,hC,fun k L B S hk hl hb hs =>
      t L S B k (fun l a => (hl l a).2) hk
        (fun H a => hb H ⟨neEmpty H (by decide : 0 < 2) a,a⟩) hs⟩
  · rintro ⟨C,hC,t⟩
    apply transfer e.symm
    refine ⟨C,hC,fun L S B k hl hk hb hs => ?_⟩
    exact t k L B S hk (fun l a => ⟨neEmpty l (by decide : 0 < 1) (hl l a),hl l a⟩)
      (fun H a => hb H a.2) hs

end Sub.S5450
