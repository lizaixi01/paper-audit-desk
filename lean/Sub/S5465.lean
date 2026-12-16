import Audit.A5435
import Audit.A5435s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5465

open Audit.A5435 Finset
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

def Three (V : Type) [AddCommGroup V] [Module ℝ V] :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (L : Finset (Flats V)), L.card = N^2 →
    (∀ l ∈ L, Module.finrank ℝ l.direction = 1) → cap L N → ∀ k : ℕ, 3 ≤ k → k ≤ N →
    ((locus L k).ncard : ℝ) ≤ C * (N : ℝ)^3 / (k : ℝ)^2

theorem transThree (e : V ≃ₗ[ℝ] W) (h : Three W) : Three V := by
  obtain ⟨C,hC,t⟩ := h
  refine ⟨C,hC,fun N L hc hl cp k hk hp => ?_⟩
  have z := t N _ (by rwa [card_map] : (L.map (liftFlat e)).card = _) (allRank e L hl)
    (capLift e L N cp) k hk hp
  rwa [locusLift,Set.ncard_image_of_injective _ e.injective] at z

open Audit.A5435s3

theorem solution : Audit.A5435.claim_3 ↔ Audit.A5435s3.claim_1 := by
  let e : Space 3 ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  constructor
  · intro s
    obtain ⟨C,hC,t⟩ := transThree e s
    refine ⟨C+1,by positivity,fun N k L hc hl cp hk hp => ⟨finite_many L
      (fun l h => (hl l h).2) k (by omega),?_⟩⟩
    have z := t N L hc (fun l h => (hl l h).2) (fun H a =>
      cp H ⟨neEmpty H (by decide : 0 < 2) a,a⟩) k hk hp
    rw [mul_div_assoc] at z
    have hn : 0 < N := by omega
    have h : 0 < k := by omega
    exact z.trans_lt (mul_lt_mul_of_pos_right (by linarith) (by positivity))
  · rintro ⟨C,hC,t⟩
    apply transThree e.symm
    refine ⟨C,hC,fun N L hc hl cp k hk hp => ?_⟩
    have z := (t N k L hc (fun l h => ⟨neEmpty l (by decide : 0 < 1) (hl l h),hl l h⟩)
      (fun H a => cp H a.2) hk hp).2
    rw [mul_div_assoc]
    exact z.le

end Sub.S5465
