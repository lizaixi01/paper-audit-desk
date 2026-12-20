import Mathlib
import Audit.A3307
import Audit.A3307s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s3

open Filter Topology
open scoped Classical

universe u v

set_option maxHeartbeats 100000 in
private theorem density3307 (G : Type) [Group G] (F : ℕ → Finset G) (A : Set G) :
    Audit.A3307.upperD F A = Audit.A3307s3.upperDensityAlong G F A := by
  unfold Audit.A3307.upperD Audit.A3307s3.upperDensityAlong Audit.A3307.proportion
  congr 1
  funext n
  have h : (↑((F n).filter (· ∈ A)) : Set G) = A ∩ (F n : Set G) := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, and_comm]
  rw [← h, Set.ncard_coe_finset]

set_option maxHeartbeats 100000 in
private theorem gap3307 (G : Type) [Group G] (F : Finset G) (T : G → G) :
    Audit.A3307.gapSet F (F.image T) =
      ((((F : Set G) \ (T '' (F : Set G))) ∪ ((T '' (F : Set G)) \ (F : Set G))).ncard : ℝ) / F.card := by
  unfold Audit.A3307.gapSet
  rw [← Set.ncard_coe_finset ((F \ F.image T) ∪ (F.image T \ F))]
  rw [Finset.coe_union, Finset.coe_sdiff, Finset.coe_sdiff, Finset.coe_image]

set_option maxHeartbeats 100000 in
private theorem folner3307 (G : Type) [Group G] (F : ℕ → Finset G) :
    Audit.A3307.twoWin F ↔ Audit.A3307s3.IsTwoSidedFolnerSeq G F := by
  unfold Audit.A3307.twoWin Audit.A3307s3.IsTwoSidedFolnerSeq Audit.A3307.stableShifts
  constructor
  · rintro ⟨hn,hs⟩
    refine ⟨hn, ?_, ?_⟩
    · intro g
      simpa only [gap3307, Set.union_comm] using (hs g).1
    · intro g
      simpa only [gap3307] using (hs g).2
  · rintro ⟨hn,hr,hl⟩
    refine ⟨hn, fun g => ⟨?_, ?_⟩⟩
    · rw [show (fun n => Audit.A3307.gapSet (F n) ((F n).image (· * g))) =
          (fun n => (((((F n : Set G).image (· * g)) \ (F n : Set G)) ∪
              ((F n : Set G) \ ((F n : Set G).image (· * g)))).ncard : ℝ) / (F n).card) by
          funext n
          rw [gap3307, Set.union_comm]]
      exact hr g
    · simpa only [gap3307] using hl g

set_option maxHeartbeats 100000 in
private theorem shift3307 {G : Type u} {H : Type v} (e : G ≃ H)
    (S : Finset G) (T : G → G) (U : H → H) (he : ∀ x, e (T x) = U (e x)) :
    ((((S.map e.toEmbedding : Finset H) : Set H) \ U '' (S.map e.toEmbedding : Finset H)) ∪
       (U '' (S.map e.toEmbedding : Finset H) \ ((S.map e.toEmbedding : Finset H) : Set H))).ncard =
    (((S : Set G) \ T '' (S : Set G)) ∪ (T '' (S : Set G) \ (S : Set G))).ncard := by
  have him : U '' (e '' (S : Set G)) = e '' (T '' (S : Set G)) := by
    rw [← Set.image_comp, ← Set.image_comp]
    congr 1
    funext x
    exact (he x).symm
  simp only [Finset.coe_map, Equiv.coe_toEmbedding, him]
  rw [← Set.image_sdiff e.injective, ← Set.image_sdiff e.injective,
    ← Set.image_union, Set.ncard_image_of_injective _ e.injective]

set_option maxHeartbeats 100000 in
private theorem transferFolner3307 {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (F : ℕ → Finset G) (hf : Audit.A3307s3.IsTwoSidedFolnerSeq G F) :
    Audit.A3307s3.IsTwoSidedFolnerSeq H (fun n => (F n).map e.toEquiv.toEmbedding) := by
  rcases hf with ⟨hn,hr,hl⟩
  refine ⟨fun n => (hn n).map, ?_, ?_⟩
  · intro g
    have h := hr (e.symm g)
    have hs (n : ℕ) := shift3307 e.toEquiv (F n) (· * e.symm g) (· * g) (by
      intro x
      change e (x * e.symm g) = e x * g
      rw [map_mul, e.apply_symm_apply])
    convert h using 1
    funext n
    have eq := hs n
    rw [Finset.card_map]
    congr 1
    exact congrArg (fun k : ℕ => (k : ℝ)) (by simpa only [Set.union_comm] using eq)
  · intro g
    have h := hl (e.symm g)
    have hs (n : ℕ) := shift3307 e.toEquiv (F n) (e.symm g * ·) (g * ·) (by
      intro x
      change e (e.symm g * x) = g * e x
      rw [map_mul, e.apply_symm_apply])
    simp only [Finset.card_map, hs]
    exact h

set_option maxHeartbeats 100000 in
private theorem transferDensity3307 {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (F : ℕ → Finset G) (A : Set G) :
    Audit.A3307s3.upperDensityAlong H (fun n => (F n).map e.toEquiv.toEmbedding) (e '' A) =
      Audit.A3307s3.upperDensityAlong G F A := by
  unfold Audit.A3307s3.upperDensityAlong
  congr 1
  funext n
  simp only [Finset.card_map, Finset.coe_map, Equiv.coe_toEmbedding, MulEquiv.coe_toEquiv]
  change (((e : G → H) '' A ∩ (e : G → H) '' (F n : Set G)).ncard : ℝ) / (F n).card =
      ((A ∩ (F n : Set G)).ncard : ℝ) / (F n).card
  rw [← Set.image_inter e.injective, Set.ncard_image_of_injective _ e.injective]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3307.claim_3 ↔ Audit.A3307s3.claim_1.{u} := by
  unfold Audit.A3307.claim_3 Audit.A3307s3.claim_1
  constructor
  · intro h G _ _ F A hF hA
    let e : G ≃* Shrink.{0} G := (Shrink.mulEquiv : Shrink.{0} G ≃* G).symm
    let F' : ℕ → Finset (Shrink.{0} G) := fun n => (F n).map e.toEquiv.toEmbedding
    let A' : Set (Shrink.{0} G) := e '' A
    letI : Countable (Shrink.{0} G) := Countable.of_equiv G e.toEquiv
    have hF' : Audit.A3307.twoWin F' := (folner3307 _ _).mpr (transferFolner3307 e F hF)
    have hA' : 0 < Audit.A3307.upperD F' A' := by
      rw [density3307, transferDensity3307 e F A]
      exact hA
    obtain ⟨B,C,hB,hC,hBC⟩ := h (Shrink.{0} G) F' hF' A' hA'
    refine ⟨e.symm '' B, e.symm '' C, hB.image e.symm.injective.injOn, hC.image e.symm.injective.injOn, ?_⟩
    rintro x ⟨b,⟨b',hb,rfl⟩,c,⟨c',hc,rfl⟩,rfl⟩
    obtain ⟨a,ha,hea⟩ := hBC b' hb c' hc
    have he : e.symm b' * e.symm c' = a := by
      apply e.injective
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, hea]
    exact he.symm ▸ ha
  · intro h G _ _ F hF A hA
    have hF' := (folner3307 G F).mp hF
    have hA' : Audit.A3307s3.upperDensityAlong G F A > 0 := by
      rw [← density3307]
      exact hA
    let e : G ≃* ULift.{u} G := MulEquiv.ulift.symm
    let F' : ℕ → Finset (ULift.{u} G) := fun n => (F n).map e.toEquiv.toEmbedding
    let A' : Set (ULift.{u} G) := e '' A
    have hA'' : 0 < Audit.A3307s3.upperDensityAlong (ULift.{u} G) F' A' := by
      rw [show Audit.A3307s3.upperDensityAlong (ULift.{u} G) F' A' =
        Audit.A3307s3.upperDensityAlong G F A from transferDensity3307 e F A]
      exact hA'
    obtain ⟨B,C,hB,hC,hBC⟩ := h (ULift.{u} G) F' A' (transferFolner3307 e F hF') hA''
    refine ⟨e.symm '' B,e.symm '' C,hB.image e.symm.injective.injOn,hC.image e.symm.injective.injOn,?_⟩
    rintro b ⟨b',hb,rfl⟩ c ⟨c',hc,rfl⟩
    obtain ⟨a,ha,hea⟩ := hBC ⟨b',hb,c',hc,rfl⟩
    have he : e.symm b' * e.symm c' = a := by
      apply e.injective
      rw [map_mul,e.apply_symm_apply,e.apply_symm_apply,hea]
    exact he.symm ▸ ha

end Sub.S3307s3
