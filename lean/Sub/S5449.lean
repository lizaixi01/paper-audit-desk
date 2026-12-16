import Audit.A4888
import Audit.A4888s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5449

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

def locus (L : Finset (Flats V)) (k : ℕ) : Set V := {x | k ≤ ct L x}

theorem locusLift (e : V ≃ₗ[ℝ] W) (L : Finset (Flats V)) (k : ℕ) :
    locus (L.map (liftFlat e)) k = e '' locus L k := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  change k ≤ ct _ (e x) ↔ k ≤ ct L x
  rw [ctLift]

theorem finite_many [FiniteDimensional ℝ V] (L : Finset (Flats V))
    (hl : ∀ l ∈ L, Module.finrank ℝ l.direction = 1) (k : ℕ) (hk : 2 ≤ k) :
    (locus L k).Finite := by
  let meets := fun a : Flats V × Flats V => (a.1 : Set V) ∩ (a.2 : Set V)
  have col (a : Flats V) (ha : a ∈ L) : Collinear ℝ (a : Set V) := by
    rw [collinear_iff_finrank_le_one, ← AffineSubspace.direction_eq_vectorSpan,hl a ha]
  have fin : (⋃ t ∈ (↑L.offDiag : Set (Flats V × Flats V)), meets t).Finite := by
    apply L.offDiag.finite_toSet.biUnion
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
    apply Set.Subsingleton.finite
    intro p hp q hq
    by_contra hpq
    have f := (col a ha).affineSpan_eq_of_ne hp.1 hq.1 hpq
    have g := (col b hb).affineSpan_eq_of_ne hp.2 hq.2 hpq
    rw [AffineSubspace.affineSpan_coe] at f g
    exact hne (f.symm.trans g)
  apply fin.subset
  intro x hx
  change k ≤ (L.filter fun l => x ∈ l).card at hx
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (hk.trans hx)
  obtain ⟨am,ap⟩ := mem_filter.mp ha
  obtain ⟨bm,bp⟩ := mem_filter.mp hb
  exact Set.mem_iUnion.mpr ⟨(a,b), Set.mem_iUnion.mpr
    ⟨mem_offDiag.mpr ⟨am,bm,hne⟩,ap,bp⟩⟩

theorem one_zero [FiniteDimensional ℝ V] (L : Finset (Flats V))
    (hl : ∀ l ∈ L, Module.finrank ℝ l.direction = 1) :
    (locus L 1).ncard = 0 := by
  by_cases h : L.Nonempty
  · obtain ⟨a,ha⟩ := h
    obtain ⟨x,hx⟩ := neEmpty a (by decide : 0 < 1) (hl a ha)
    have : Nontrivial a.direction := Module.finrank_pos_iff.mp (by rw [hl a ha]; decide)
    obtain ⟨v,hv⟩ := exists_ne (0 : a.direction)
    have vn : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
    have inj : Function.Injective (fun t : ℝ => t • (v : V) + x) :=
      fun _ _ h => smul_left_injective ℝ vn (add_right_cancel h)
    apply Set.Infinite.ncard
    apply (Set.infinite_range_of_injective inj).mono
    rintro y ⟨t,rfl⟩
    exact Finset.card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,
      AffineSubspace.vadd_mem_of_mem_direction (a.direction.smul_mem t v.property) hx⟩⟩
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [locus,ct]

def Planar (V : Type) [AddCommGroup V] [Module ℝ V] :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : Finset (Flats V)) (k : ℕ),
    (∀ l ∈ L, Module.finrank ℝ l.direction = 1) → 2 ≤ k →
    ((locus L k).ncard : ℝ) ≤ C * ((L.card : ℝ)^2 / (k:ℝ)^3 + (L.card:ℝ)/k)

theorem transfer (e : V ≃ₗ[ℝ] W) (h : Planar W) : Planar V := by
  obtain ⟨C,hC,t⟩ := h
  refine ⟨C,hC,fun L k hL hk => ?_⟩
  have q := t _ k (allRank e L hL) hk
  rwa [locusLift,Set.ncard_image_of_injective _ e.injective,card_map] at q

open Audit.A4888s2

theorem solution : Audit.A4888.claim_2 ↔ Audit.A4888s2.claim_1 := by
  let e : Space 2 ≃ₗ[ℝ] (Fin 2 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  constructor
  · rintro ⟨C,hC,t⟩
    have a : Planar (Fin 2 → ℝ) := ⟨C,hC,fun L k hl hk => t L k hl (by omega)⟩
    obtain ⟨D,hD,u⟩ := transfer e a
    exact ⟨D,hD,fun L k hk hl =>
      ⟨finite_many L (fun l h => (hl l h).2) k hk, u L k (fun l h => (hl l h).2) hk⟩⟩
  · rintro ⟨C,hC,t⟩
    have a : Planar (Space 2) := ⟨C,hC,fun L k hl hk =>
      (t L k hk (fun l h => ⟨neEmpty l (by decide : 0 < 1) (hl l h),hl l h⟩)).2⟩
    obtain ⟨D,hD,u⟩ := transfer e.symm a
    refine ⟨D,hD,fun L k hl hk => ?_⟩
    by_cases h : 2 ≤ k
    · exact u L k hl h
    · have h1 : k = 1 := by omega
      subst k
      have q : (richPoints 2 L 1).ncard = 0 := one_zero L hl
      rw [q,Nat.cast_zero]
      positivity

end Sub.S5449
