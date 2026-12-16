import Audit.A5435
import Audit.A5435s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5472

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


theorem jb_dirs [FiniteDimensional ℝ V] {n : ℕ} (d : Fin n → Submodule ℝ V)
    (hd : ∀ i, Module.finrank ℝ (d i) = 1) :
    Module.finrank ℝ (⨆ i, d i : Submodule ℝ V) = n ↔
      ∃ v : Fin n → V, (∀ i, v i ∈ d i) ∧ LinearIndependent ℝ v := by
  have rel (v : Fin n → V) (hv : ∀ i, v i ∈ d i) (hne : ∀ i, v i ≠ 0) :
      LinearIndependent ℝ v ↔ Module.finrank ℝ (⨆ i, d i : Submodule ℝ V) = n := by
    have hs : Submodule.span ℝ (Set.range v) = ⨆ i, d i := by
      rw [Submodule.span_range_eq_iSup]
      apply iSup_congr
      intro i
      exact Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hv i))
        ((finrank_span_singleton (hne i)).trans (hd i).symm)
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, hs, eq_comm]
  constructor
  · intro h
    have hn (i) : ∃ x : V, x ∈ d i ∧ x ≠ 0 := by
      by_contra hx
      have he : d i = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x h
        by_contra hne
        exact hx ⟨x,h,hne⟩
      have ht := hd i
      rw [he,finrank_bot] at ht
      omega
    choose v hv hne using hn
    exact ⟨v,hv,(rel v hv hne).mpr h⟩
  · rintro ⟨v,hv,hi⟩
    exact (rel v hv hi.ne_zero).mp hi

def JJ (n : ℕ) (L : Finset (Flats V)) : Set V :=
  {p | ∃ (ls : Fin n ↪ Flats V) (v : Fin n → V),
    (∀ i, ls i ∈ L ∧ p ∈ ls i ∧ v i ∈ (ls i).direction) ∧ LinearIndependent ℝ v}

theorem sup_dirs {n : ℕ} (ls : Fin n ↪ Flats V) :
    (univ.map ls).sup (fun l => l.direction) = ⨆ i, (ls i).direction := by
  apply le_antisymm
  · apply Finset.sup_le
    intro l hl
    obtain ⟨i,_,rfl⟩ := mem_map.mp hl
    exact le_iSup (fun j => (ls j).direction) i
  · exact iSup_le fun i => le_sup (f := fun l : Flats V => l.direction)
      (mem_map.mpr ⟨i,mem_univ i,rfl⟩)

theorem asJJ {n : ℕ} (L : Finset (Flats (Fin n → ℝ))) (hl : ∀ l ∈ L, IsLineN n l) :
    jointsSet n L = JJ n L := by
  ext x
  constructor
  · rintro ⟨T, hT, hc, hm, he⟩
    let a : Fin n ≃ T := (Finset.equivFinOfCardEq hc).symm
    let ls : Fin n ↪ Flats (Fin n → ℝ) := a.toEmbedding.trans (Function.Embedding.subtype _)
    have hmem (i) : ls i ∈ T := (a i).property
    have hu : univ.map ls = T := by
      ext l
      constructor
      · intro h
        obtain ⟨i,_,rfl⟩ := mem_map.mp h
        exact hmem i
      · intro h
        obtain ⟨i, hi⟩ := a.surjective ⟨l,h⟩
        exact mem_map.mpr ⟨i,mem_univ i, congrArg Subtype.val hi⟩
    have q := sup_dirs ls
    rw [hu] at q
    rw [q] at he
    obtain ⟨v,hv,hi⟩ := (jb_dirs (fun i => (ls i).direction)
      (fun i => hl _ (hT (hmem i)))).mp he
    exact ⟨ls,v,fun i => ⟨hT (hmem i), hm _ (hmem i), hv i⟩, hi⟩
  · rintro ⟨ls,v,hv,hi⟩
    refine ⟨univ.map ls, ?_, by simp, ?_, ?_⟩
    · intro l h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (hv i).1
    · intro l h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (hv i).2.1
    · rw [sup_dirs]
      exact (jb_dirs _ (fun i => hl _ (hv i).1)).mpr ⟨v,fun i => (hv i).2.2,hi⟩

theorem pushJJ (e : V ≃ₗ[ℝ] W) {n : ℕ} (L : Finset (Flats V)) :
    e '' JJ n L ⊆ JJ n (L.map (liftFlat e)) := by
  rintro _ ⟨x,⟨ls,v,hv,hi⟩,rfl⟩
  refine ⟨ls.trans (liftFlat e), e ∘ v, fun i => ⟨mem_map.mpr ⟨ls i,(hv i).1,rfl⟩,
    (onLine e (ls i) x).mpr (hv i).2.1, ?_⟩, hi.map' e.toLinearMap e.ker⟩
  change e (v i) ∈ ((ls i).map e.toAffineMap).direction
  rw [AffineSubspace.map_direction]
  exact ⟨v i,(hv i).2.2,rfl⟩

theorem finiteJJ [FiniteDimensional ℝ V] {n : ℕ} (hn : 3 ≤ n)
    (L : Finset (Flats V)) (hl : ∀ l ∈ L, Module.finrank ℝ l.direction = 1) : (JJ n L).Finite := by
  apply (finite_many L hl 2 le_rfl).subset
  rintro x ⟨ls,v,hv,hi⟩
  have sub : univ.map ls ⊆ L.filter (fun l => x ∈ l) := by
    intro l h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨(hv i).1,(hv i).2.1⟩
  have hc := card_le_card sub
  rw [card_map,card_univ,Fintype.card_fin] at hc
  exact le_trans (show 2 ≤ n by omega) hc

def JB (V : Type) [AddCommGroup V] [Module ℝ V] (n : ℕ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : Finset (Flats V), (∀ l ∈ L, Module.finrank ℝ l.direction = 1) →
     ((JJ n L).ncard : ℝ) ≤ C * (L.card : ℝ) ^ (((n : ℝ) + 1) / n)

theorem transJB [FiniteDimensional ℝ W] (e : V ≃ₗ[ℝ] W) {n : ℕ} (hn : 3 ≤ n) (h : JB W n) :
    JB V n := by
  obtain ⟨C,hC,t⟩ := h
  refine ⟨C,hC,fun L hl => ?_⟩
  have f := allRank e L hl
  have a := t _ f
  rw [card_map] at a
  have z := Set.ncard_le_ncard (pushJJ e (n:=n) L) (finiteJJ hn _ f)
  rw [Set.ncard_image_of_injective _ e.injective] at z
  exact (Nat.cast_le.mpr z).trans a

open Audit.A5435s1

theorem solution : Audit.A5435.claim_1 ↔ Audit.A5435s1.claim_1 := by
  constructor
  · intro t n hn
    obtain ⟨C,hC,h⟩ := t n hn
    have hb : JB (Fin n → ℝ) n := by
      refine ⟨C,hC,fun L hl => ?_⟩
      rw [← asJJ L hl]
      exact h L hl
    obtain ⟨D,hD,q⟩ := transJB (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) hn hb
    exact ⟨D,hD,fun L hl => ⟨finiteJJ hn L (fun l x => (hl l x).2),
      q L (fun l x => (hl l x).2)⟩⟩
  · intro t n hn
    obtain ⟨C,hC,h⟩ := t n hn
    have hb : JB (Space n) n := ⟨C,hC,fun L hl =>
      (h L fun l x => ⟨neEmpty l (by decide : 0 < 1) (hl l x),hl l x⟩).2⟩
    obtain ⟨D,hD,q⟩ := transJB (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm hn hb
    refine ⟨D,hD,fun L hl => ?_⟩
    rw [asJJ L hl]
    exact q L hl

end Sub.S5472
