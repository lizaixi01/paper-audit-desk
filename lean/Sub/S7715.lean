import Mathlib
import Audit.A7116

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7715

open Audit.A7116

open Subgroup

theorem imageFinite {G T : Type} [Group G] [Group T] (f : G →* T) (K : Subgroup G)
    [Finite K] : Finite (K.map f) := by
  apply Finite.of_surjective (fun k : K => (⟨f k, k, k.property, rfl⟩ : K.map f))
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem imageComm {G T : Type} [Group G] [Group T] (f : G →* T) (A : Subgroup G)
    (h : ∀ x y : A, x * y = y * x) : ∀ x y : A.map f, x * y = y * x := by
  rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
  apply Subtype.ext
  change f x * f y = f y * f x
  rw [← map_mul, ← map_mul]
  exact congrArg (fun a : A => f a) (h ⟨x, hx⟩ ⟨y, hy⟩)

theorem prove_claim_3 : Audit.A7116.claim_3 := by
  rintro G _ H _ hH ⟨J, hJ, hj⟩
  refine ⟨J, hJ, ?_⟩
  intro K hK
  let π := QuotientGroup.mk' H
  let L := K.comap π
  have hk : π.ker = H := QuotientGroup.ker_mk' H
  have hs : L.map π = K := map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H) K
  have hl : π.ker ≤ L := by
    intro x hx
    change π x ∈ K
    rw [MonoidHom.mem_ker.mp hx]
    exact K.one_mem
  have hL : Finite L := by
    apply Nat.finite_of_card_ne_zero
    rw [← relIndex_mul_card π.ker L, relIndex_ker, hs, inf_eq_left.mpr hl, hk]
    exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne'
  obtain ⟨A, ha, hn, hc, hb⟩ := hj L hL
  rw [← hs]
  refine ⟨A.map π, map_mono ha, ?_, imageComm π A hc, ?_⟩
  · apply (normal_subgroupOf_iff_le_normalizer (map_mono ha)).mpr
    exact (map_mono ((normal_subgroupOf_iff_le_normalizer ha).mp hn)).trans (le_normalizer_map π)
  · rw [relIndex_map_map, sup_eq_left.mpr hl]
    exact (relIndex_le_of_le_left le_sup_left (index_ne_zero_of_finite (H := A.subgroupOf L))).trans hb

-- Pull an abelian normal subgroup back along a homomorphism. Commutativity is
-- asserted after applying the map, so this works for noninjective projections too.
theorem pullJordan {G T : Type} [Group G] [Group T] (f : G →* T)
    {J : ℕ} (hj : IsJordanGroupWith T J) (K : Subgroup G) [Finite K] :
    ∃ A : Subgroup G, A ≤ K ∧ K ≤ normalizer (A : Set G) ∧
      (∀ x y : A, f (x.val * y.val) = f (y.val * x.val)) ∧ A.relIndex K ≤ J := by
  obtain ⟨B, hb, hn, hc, hi⟩ := hj.2 (K.map f) (imageFinite f K)
  refine ⟨K ⊓ B.comap f, inf_le_left, ?_, ?_, ?_⟩
  · have hn' : K.map f ≤ normalizer (B : Set T) := (normal_subgroupOf_iff_le_normalizer hb).mp hn
    have hm : K ≤ normalizer (B.comap f : Set G) :=
      ((le_comap_map f K).trans (comap_mono hn')).trans (le_normalizer_comap f)
    exact (le_inf le_normalizer hm).trans inf_normalizer_le_normalizer_inf
  · intro x y
    rw [map_mul, map_mul]
    exact congrArg Subtype.val (hc ⟨f x, x.property.2⟩ ⟨f y, y.property.2⟩)
  · rwa [inf_relIndex_left, relIndex_comap]

theorem inheritJordan {G T : Type} [Group G] [Group T] (f : G →* T)
    (hf : ∀ K : Subgroup G, Finite K → ∀ x ∈ K, f x = 1 → x = 1)
    {J : ℕ} (hj : IsJordanGroupWith T J) : IsJordanGroupWith G J := by
  refine ⟨hj.1, ?_⟩
  intro K hK
  obtain ⟨A, ha, hn, hc, hi⟩ := pullJordan f hj K
  refine ⟨A, ha, (normal_subgroupOf_iff_le_normalizer ha).mpr hn, ?_, hi⟩
  intro x y
  apply Subtype.ext
  apply div_eq_one.mp
  apply hf K hK _ (ha (A.div_mem (x*y).property (y*x).property))
  rw [map_div, div_eq_one]
  exact hc x y

theorem prove_claim_4 : Audit.A7116.claim_4 := by
  intro G _ H _ _ J hj
  refine inheritJordan (QuotientGroup.mk' H) ?_ hj
  intro K hK x hx h
  have hxH : x ∈ H := by
    rw [← QuotientGroup.ker_mk' H]
    exact h
  have hx1 : (⟨x, hxH⟩ : H) ^ Nat.card K = 1 := by
    apply Subtype.ext
    change x ^ Nat.card K = 1
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : K)))
  have he : (⟨x, hxH⟩ : H) = 1 := by
    exact (pow_eq_one_iff_left (Nat.card_pos (α := K)).ne').mp hx1
  exact congrArg Subtype.val he

theorem prove_claim_5 : Audit.A7116.claim_5 := by
  rintro G T _ _ ⟨J, hj⟩ ⟨L, hl⟩
  refine ⟨J * L, Nat.mul_pos hj.1 hl.1, ?_⟩
  intro K hK
  obtain ⟨A, ha, hn, hc, hi⟩ := pullJordan (MonoidHom.fst G T) hj K
  obtain ⟨B, _, hm, hd, hb⟩ := pullJordan (MonoidHom.snd G T) hl K
  have hle : A ⊓ B ≤ K := inf_le_left.trans ha
  refine ⟨A ⊓ B, hle, ?_, ?_, relIndex_inf_le.trans (Nat.mul_le_mul hi hb)⟩
  · exact (normal_subgroupOf_iff_le_normalizer hle).mpr
      ((le_inf hn hm).trans inf_normalizer_le_normalizer_inf)
  · intro x y
    exact Subtype.ext (Prod.ext
      (hc ⟨x, x.property.1⟩ ⟨y, y.property.1⟩) (hd ⟨x, x.property.2⟩ ⟨y, y.property.2⟩))

-- The normal core of an abelian subgroup is abelian and its index is
-- at most the factorial of the original index.
theorem normalWitness {G : Type} [Group G] {A K : Subgroup G} (ha : A ≤ K)
    (hc : ∀ x y : A, x * y = y * x) {b : ℕ} (hi : A.relIndex K ≤ b) :
    ∃ B : Subgroup G, B ≤ K ∧ (B.subgroupOf K).Normal ∧
      (∀ x y : B, x * y = y * x) ∧ B.relIndex K ≤ b.factorial := by
  let C := (A.subgroupOf K).normalCore
  have he : (C.map K.subtype).subgroupOf K = C :=
    comap_map_eq_self_of_injective K.subtype_injective C
  have hca : C.map K.subtype ≤ A :=
    (map_mono (normalCore_le (A.subgroupOf K))).trans (map_subgroupOf_eq_of_le ha).le
  refine ⟨C.map K.subtype, map_subtype_le C, ?_, ?_, ?_⟩
  · rw [he]
    exact normalCore_normal _
  · intro x y
    exact Subtype.ext (congrArg (fun u : A => u.val) (hc ⟨x, hca x.property⟩ ⟨y, hca y.property⟩))
  · rw [relIndex, he]
    exact (index_normalCore_le_factorial_index _).trans (Nat.factorial_le hi)

theorem prove_claim_6 : Audit.A7116.claim_6 := by
  rintro G _ H _ ⟨b, _, hb⟩
  constructor
  · rintro ⟨J, hj⟩
    refine ⟨J, inheritJordan H.subtype ?_ hj⟩
    intro K _ x _ hx
    exact Subtype.ext hx
  · rintro ⟨J, hj⟩
    refine ⟨(J * b).factorial, Nat.factorial_pos _, ?_⟩
    intro K hK
    have hf : Finite (K.subgroupOf H) := by
      apply Finite.of_injective (fun x : K.subgroupOf H => (⟨x.val, x.property⟩ : K))
      intro x y he
      exact Subtype.ext (Subtype.ext (congrArg (fun u : K => u.val) he))
    obtain ⟨A, ha, _, hc, hi⟩ := hj.2 (K.subgroupOf H) hf
    have hle : A.map H.subtype ≤ K ⊓ H := by
      rw [← subgroupOf_map_subtype]
      exact map_mono ha
    refine normalWitness (hle.trans inf_le_left) (imageComm H.subtype A hc) ?_
    rw [← relIndex_mul_relIndex _ (K ⊓ H) _ hle inf_le_left]
    apply Nat.mul_le_mul
    · rw [← subgroupOf_map_subtype, relIndex_map_map_of_injective _ _ H.subtype_injective]
      exact hi
    · rw [inf_relIndex_left, ← QuotientGroup.ker_mk' H, relIndex_ker]
      exact hb _ (imageFinite _ _)

theorem prove_claim_7 : Audit.A7116.claim_7 := by
  rintro G _ H _ hf hz ⟨J, hj⟩
  let φ : G →* MulAut H := MulAut.conjNormal
  have hfin : Finite (G ⧸ φ.ker) := finite_quotient_of_finiteIndex
  have hb : IsBoundedGroup (G ⧸ φ.ker) :=
    ⟨Nat.card (G ⧸ φ.ker), Nat.card_pos, fun K _ => K.card_le_card_group⟩
  apply (prove_claim_6 G φ.ker hb).mpr
  refine ⟨J, inheritJordan ((QuotientGroup.mk' H).comp φ.ker.subtype) ?_ hj⟩
  intro K _ x _ hx
  have hxH : x.val ∈ H :=
    (QuotientGroup.ker_mk' H).le (show x.val ∈ (QuotientGroup.mk' H).ker from hx)
  let a : H := ⟨x, hxH⟩
  have ha : MulAut.conj a = 1 := by
    rw [← MulAut.conjNormal_val]
    exact x.property
  have hc : a ∈ center H := by
    apply mem_center_iff.mpr
    intro y
    have hy : a * y * a⁻¹ = y := DFunLike.congr_fun ha y
    exact (mul_inv_eq_iff_eq_mul.mp hy).symm
  rw [hz, mem_bot] at hc
  exact Subtype.ext (congrArg (fun u : H => u.val) hc)

end Sub.S7715
