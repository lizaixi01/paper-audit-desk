import Mathlib
import Audit.A2587
import Audit.A2587s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2587s7

theorem solution : Audit.A2587.claim_7 ↔ Audit.A2587s7.claim_1 := by
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨max 0 (min x 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have clamp_val : ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1), clamp x = ⟨x, hx⟩ := by
    intro x hx
    apply Subtype.ext
    show max 0 (min x 1) = x
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have clamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  have clamp_one : clamp 1 = Audit.A2587s7.unitOne := by
    apply Subtype.ext
    show max (0 : ℝ) (min (1 : ℝ) 1) = 1
    rw [min_self, max_eq_right zero_le_one]
  have hmem_ioo : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Iio 1), x ∈ Set.Ioi (0 : ℝ) ∩ Set.Iio 1 :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  have ht_val : Filter.Tendsto (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)
      (nhdsWithin Audit.A2587s7.unitOne (Set.Iio Audit.A2587s7.unitOne))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact (continuous_subtype_val.tendsto Audit.A2587s7.unitOne).mono_left nhdsWithin_le_nhds
    · exact Filter.Eventually.mono self_mem_nhdsWithin (fun _ hx => hx)
  have ht_clamp : Filter.Tendsto clamp
      (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhdsWithin Audit.A2587s7.unitOne (Set.Iio Audit.A2587s7.unitOne)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Filter.Tendsto clamp (nhds (1 : ℝ)) (nhds Audit.A2587s7.unitOne) := by
        rw [← clamp_one]
        exact clamp_cont.tendsto 1
      exact hc.mono_left nhdsWithin_le_nhds
    · refine hmem_ioo.mono fun x hx => ?_
      show max 0 (min x 1) < (1 : ℝ)
      rw [min_eq_left (le_of_lt hx.2), max_eq_right (le_of_lt hx.1)]
      exact hx.2
  constructor
  · intro h7 T F hGen
    rcases hGen with ⟨⟨hcomm, hassoc, hmono, hunit⟩, hhom⟩
    let tReal : ℝ → ℝ → ℝ := fun x y => (T (clamp x) (clamp y)).1
    let fReal : ℝ → ℝ → ℝ := fun x y => (F (clamp x) (clamp y)).1
    have hGenReal : Audit.A2587.GenPseudoHomog tReal fReal := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro x y _ _
        exact (T (clamp x) (clamp y)).2
      · intro x y _ _
        exact congrArg Subtype.val (hcomm (clamp x) (clamp y))
      · intro x y z _ _ _
        show (T (clamp x) (clamp (T (clamp y) (clamp z)).1)).1 =
          (T (clamp (T (clamp x) (clamp y)).1) (clamp z)).1
        rw [clamp_val (T (clamp y) (clamp z)).1 (T (clamp y) (clamp z)).2,
            clamp_val (T (clamp x) (clamp y)).1 (T (clamp x) (clamp y)).2]
        exact congrArg Subtype.val (hassoc (clamp x) (clamp y) (clamp z))
      · intro x y z _ hy hz hyz
        show (T (clamp x) (clamp y)).1 ≤ (T (clamp x) (clamp z)).1
        rw [clamp_val y hy, clamp_val z hz]
        exact hmono (clamp x) ⟨y, hy⟩ ⟨z, hz⟩ hyz
      · intro x hx
        show (T (clamp x) (clamp 1)).1 = x
        rw [clamp_one, hunit (clamp x), clamp_val x hx]
      · intro x y _ _
        exact (F (clamp x) (clamp y)).2
      · intro x y lam hx hy hlam
        have hmulx : lam * x ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hlam.1 hx.1,
            le_trans (mul_le_mul_of_nonneg_right hlam.2 hx.1) (by rw [one_mul]; exact hx.2)⟩
        have hmuly : lam * y ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hlam.1 hy.1,
            le_trans (mul_le_mul_of_nonneg_right hlam.2 hy.1) (by rw [one_mul]; exact hy.2)⟩
        show (T (clamp (lam * x)) (clamp (lam * y))).1 =
          (F (clamp lam) (clamp (T (clamp x) (clamp y)).1)).1
        rw [clamp_val _ hmulx, clamp_val _ hmuly, clamp_val lam hlam,
            clamp_val x hx, clamp_val y hy]
        rw [clamp_val _ (T ⟨x, hx⟩ ⟨y, hy⟩).2]
        exact congrArg Subtype.val (hhom ⟨x, hx⟩ ⟨y, hy⟩ ⟨lam, hlam⟩)
    rcases h7 tReal fReal hGenReal with h1 | h0
    · left
      have hcomp := h1.comp ht_val
      refine hcomp.congr fun x => ?_
      show (T (clamp x.1) (clamp x.1)).1 = (T x x).1
      rw [clamp_val x.1 x.2]
    · right
      have hcomp := h0.comp ht_val
      refine hcomp.congr fun x => ?_
      show (T (clamp x.1) (clamp x.1)).1 = (T x x).1
      rw [clamp_val x.1 x.2]
  · intro h1 T F hGen
    rcases hGen with ⟨⟨hMemT, hcomm, hassoc, hmono, hunit⟩, hMemF, hhom⟩
    let tSub : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
      fun x y => ⟨T x.1 y.1, hMemT x.1 y.1 x.2 y.2⟩
    let fSub : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
      fun x y => ⟨F x.1 y.1, hMemF x.1 y.1 x.2 y.2⟩
    have hGenSub : Audit.A2587s7.IsGenPseudoHomog tSub fSub := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro x y
        exact Subtype.ext (hcomm x.1 y.1 x.2 y.2)
      · intro x y z
        exact Subtype.ext (hassoc x.1 y.1 z.1 x.2 y.2 z.2)
      · intro x y z hyz
        exact hmono x.1 y.1 z.1 x.2 y.2 z.2 hyz
      · intro x
        exact Subtype.ext (hunit x.1 x.2)
      · intro x y lam
        exact Subtype.ext (hhom x.1 y.1 lam.1 x.2 y.2 lam.2)
    rcases h1 tSub fSub hGenSub with hlim1 | hlim0
    · left
      have hcomp := hlim1.comp ht_clamp
      refine hcomp.congr' (hmem_ioo.mono fun x hx => ?_)
      have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      show T (clamp x).1 (clamp x).1 = T x x
      rw [clamp_val x hxmem]
    · right
      have hcomp := hlim0.comp ht_clamp
      refine hcomp.congr' (hmem_ioo.mono fun x hx => ?_)
      have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      show T (clamp x).1 (clamp x).1 = T x x
      rw [clamp_val x hxmem]

end Sub.S2587s7
