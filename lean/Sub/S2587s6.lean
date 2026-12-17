import Mathlib
import Audit.A2587
import Audit.A2587s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2587s6

theorem solution : Audit.A2587.claim_6 ↔ Audit.A2587s6.claim_1 := by
  constructor
  · intro h T F hT hF x₀ hx0_pos hx0_lt1 htend
    classical
    let T' : ℝ → ℝ → ℝ := fun x y =>
      if hx : x ∈ Audit.A2587s6.unitInt then
        if hy : y ∈ Audit.A2587s6.unitInt then (T ⟨x, hx⟩ ⟨y, hy⟩).1 else 0
      else 0
    let F' : ℝ → ℝ → ℝ := fun x y =>
      if hx : x ∈ Audit.A2587s6.unitInt then
        if hy : y ∈ Audit.A2587s6.unitInt then (F ⟨x, hx⟩ ⟨y, hy⟩).1 else 0
      else 0
    have hT'_eq : ∀ x y : ↥Audit.A2587s6.unitInt, T' x.1 y.1 = (T x y).1 := by
      intro x y
      dsimp [T']
      rw [dif_pos x.2, dif_pos y.2]
    have hF'_eq : ∀ x y : ↥Audit.A2587s6.unitInt, F' x.1 y.1 = (F x y).1 := by
      intro x y
      dsimp [F']
      rw [dif_pos x.2, dif_pos y.2]
    have hGPH : Audit.A2587.GenPseudoHomog T' F' := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro x y hx hy
        rw [hT'_eq ⟨x, hx⟩ ⟨y, hy⟩]
        exact (T ⟨x, hx⟩ ⟨y, hy⟩).2
      · intro x y hx hy
        rw [hT'_eq ⟨x, hx⟩ ⟨y, hy⟩, hT'_eq ⟨y, hy⟩ ⟨x, hx⟩]
        exact congrArg Subtype.val (hT.1 ⟨x, hx⟩ ⟨y, hy⟩)
      · intro x y z hx hy hz
        rw [hT'_eq ⟨y, hy⟩ ⟨z, hz⟩, hT'_eq ⟨x, hx⟩ (T ⟨y, hy⟩ ⟨z, hz⟩),
            hT'_eq ⟨x, hx⟩ ⟨y, hy⟩, hT'_eq (T ⟨x, hx⟩ ⟨y, hy⟩) ⟨z, hz⟩]
        exact congrArg Subtype.val (hT.2.1 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)
      · intro x y z hx hy hz hyz
        rw [hT'_eq ⟨x, hx⟩ ⟨y, hy⟩, hT'_eq ⟨x, hx⟩ ⟨z, hz⟩]
        exact hT.2.2.1 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hyz
      · intro x hx
        change T' (⟨x, hx⟩ : ↥Audit.A2587s6.unitInt).1 Audit.A2587s6.unitInt1.1 = x
        rw [hT'_eq ⟨x, hx⟩ Audit.A2587s6.unitInt1]
        exact congrArg Subtype.val (hT.2.2.2 ⟨x, hx⟩)
      · intro x y hx hy
        rw [hF'_eq ⟨x, hx⟩ ⟨y, hy⟩]
        exact (F ⟨x, hx⟩ ⟨y, hy⟩).2
      · intro x y lam hx hy hlam
        change T' (Audit.A2587s6.unitIntMul ⟨lam, hlam⟩ ⟨x, hx⟩).1
            (Audit.A2587s6.unitIntMul ⟨lam, hlam⟩ ⟨y, hy⟩).1 = F' lam (T' x y)
        rw [hT'_eq (Audit.A2587s6.unitIntMul ⟨lam, hlam⟩ ⟨x, hx⟩)
              (Audit.A2587s6.unitIntMul ⟨lam, hlam⟩ ⟨y, hy⟩),
            hT'_eq ⟨x, hx⟩ ⟨y, hy⟩,
            hF'_eq ⟨lam, hlam⟩ (T ⟨x, hx⟩ ⟨y, hy⟩)]
        exact congrArg Subtype.val (hF ⟨x, hx⟩ ⟨y, hy⟩ ⟨lam, hlam⟩)
    have htend' : Filter.Tendsto (fun x : ℝ => T' x x)
        (nhdsWithin x₀.1 (Set.Ioi x₀.1)) (nhds x₀.1) := by
      rw [Metric.tendsto_nhdsWithin_nhds] at htend ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ_prop⟩ := htend ε hε
      refine ⟨min δ (1 - x₀.1), lt_min hδ (sub_pos.mpr hx0_lt1), fun x hx_mem hdist => ?_⟩
      have hx_lt1 : x < 1 := by
        have h1 : |x - x₀.1| < 1 - x₀.1 := by
          rw [← Real.dist_eq]
          exact lt_of_lt_of_le hdist (min_le_right _ _)
        linarith [(abs_lt.mp h1).2]
      have hx_icc : x ∈ Audit.A2587s6.unitInt :=
        ⟨le_of_lt (lt_trans hx0_pos hx_mem), le_of_lt hx_lt1⟩
      have hx_dist : dist (⟨x, hx_icc⟩ : ↥Audit.A2587s6.unitInt) x₀ < δ := by
        rw [Subtype.dist_eq]
        exact lt_of_lt_of_le hdist (min_le_left _ _)
      have hres := @hδ_prop ⟨x, hx_icc⟩ hx_mem hx_dist
      rw [hT'_eq ⟨x, hx_icc⟩ ⟨x, hx_icc⟩]
      exact hres
    obtain ⟨h1, h2, h3⟩ := h T' F' hGPH x₀.1 ⟨hx0_pos, hx0_lt1⟩ htend'
    refine ⟨?_, ?_, ?_⟩
    · intro x hx1 hx2
      apply Subtype.ext
      change (T x x).1 = x.1
      rw [← hT'_eq x x]
      exact h1 x.1 ⟨hx1, hx2⟩
    · intro x y hx hy
      apply Subtype.ext
      rw [← hT'_eq x y]
      have hmin : (min x y).1 = min x.1 y.1 := by
        rcases le_total x y with hxy | hyx
        · have hxy' : x.1 ≤ y.1 := hxy
          rw [min_eq_left hxy, min_eq_left hxy']
        · have hyx' : y.1 ≤ x.1 := hyx
          rw [min_eq_right hyx, min_eq_right hyx']
      rw [hmin]
      exact h2 x.1 y.1 ⟨hx, x.2.2⟩ ⟨hy, y.2.2⟩
    · rcases h3 with h3_min | ⟨h3_idemp, c, ⟨hc0, hc1⟩, h3_ord⟩
      · left
        funext x y
        apply Subtype.ext
        change (T x y).1 = (min x y).1
        rw [← hT'_eq x y]
        have hmin : (min x y).1 = min x.1 y.1 := by
          rcases le_total x y with hxy | hyx
          · have hxy' : x.1 ≤ y.1 := hxy
            rw [min_eq_left hxy, min_eq_left hxy']
          · have hyx' : y.1 ≤ x.1 := hyx
            rw [min_eq_right hyx, min_eq_right hyx']
        rw [hmin]
        exact h3_min x.1 y.1 x.2 y.2
      · right
        refine ⟨?_, c, hc0, hc1, ?_⟩
        · apply Subtype.ext
          rw [← hT'_eq x₀ x₀]
          exact h3_idemp
        · intro x y
          have hxy := h3_ord x.1 y.1 x.2 y.2
          constructor
          · intro hmem
            apply Subtype.ext
            rw [← hT'_eq x y]
            apply hxy.1
            simp only [Set.mem_diff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico] at hmem
            exact ⟨hmem.1.1.1, hmem.1.1.2, hmem.1.2.1, hmem.1.2.2,
              fun hc => hmem.2 ⟨⟨hc.1, hc.2.1⟩, hc.2.2.1, hc.2.2.2⟩⟩
          · intro hnotmem
            apply Subtype.ext
            rw [← hT'_eq x y]
            have hmin : (min x y).1 = min x.1 y.1 := by
              rcases le_total x y with hle | hle
              · have hle' : x.1 ≤ y.1 := hle
                rw [min_eq_left hle, min_eq_left hle']
              · have hle' : y.1 ≤ x.1 := hle
                rw [min_eq_right hle, min_eq_right hle']
            rw [hmin]
            apply hxy.2
            simp only [Set.mem_diff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico] at hnotmem
            rcases not_and_or.mp hnotmem with hA | hB
            · left
              exact fun h => hA ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩
            · right
              have hB' := not_not.mp hB
              exact ⟨hB'.1.1, hB'.1.2, hB'.2.1, hB'.2.2⟩
  · intro h T F hGPH x0 hx0 htend
    rcases hGPH with ⟨⟨hT_mem, hT_comm, hT_assoc, hT_mono, hT_id⟩, hF_mem, hTF_hom⟩
    let T' : ↥Audit.A2587s6.unitInt → ↥Audit.A2587s6.unitInt → ↥Audit.A2587s6.unitInt :=
      fun x y => ⟨T x.1 y.1, hT_mem x.1 y.1 x.2 y.2⟩
    let F' : ↥Audit.A2587s6.unitInt → ↥Audit.A2587s6.unitInt → ↥Audit.A2587s6.unitInt :=
      fun x y => ⟨F x.1 y.1, hF_mem x.1 y.1 x.2 y.2⟩
    have hT'_is : Audit.A2587s6.IsTNorm T' :=
      ⟨fun x y => Subtype.ext (hT_comm x.1 y.1 x.2 y.2),
       fun x y z => Subtype.ext (hT_assoc x.1 y.1 z.1 x.2 y.2 z.2),
       fun x y z hyz => hT_mono x.1 y.1 z.1 x.2 y.2 z.2 hyz,
       fun x => Subtype.ext (hT_id x.1 x.2)⟩
    have hF'_is : Audit.A2587s6.IsGeneralPseudoHomogeneous T' F' :=
      fun x y l => Subtype.ext (hTF_hom x.1 y.1 l.1 x.2 y.2 l.2)
    let x₀ : ↥Audit.A2587s6.unitInt := ⟨x0, le_of_lt hx0.1, le_of_lt hx0.2⟩
    have htend' : Filter.Tendsto
        (fun x : ↥Audit.A2587s6.unitInt => (Audit.A2587s6.diagonalFn T' x).1)
        (nhdsWithin x₀ (Set.Ioi x₀)) (nhds x₀.1) := by
      rw [Metric.tendsto_nhdsWithin_nhds] at htend ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ_prop⟩ := htend ε hε
      refine ⟨δ, hδ, fun x hx_mem hdist => ?_⟩
      rw [Subtype.dist_eq] at hdist
      exact @hδ_prop x.1 hx_mem hdist
    obtain ⟨h1, h2, h3⟩ := h T' F' hT'_is hF'_is x₀ hx0.1 hx0.2 htend'
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hx_icc : x ∈ Audit.A2587s6.unitInt :=
        ⟨le_of_lt (lt_trans hx0.1 hx.1), le_of_lt hx.2⟩
      exact congrArg Subtype.val (h1 ⟨x, hx_icc⟩ hx.1 hx.2)
    · intro x y hx hy
      have hx_icc : x ∈ Audit.A2587s6.unitInt :=
        ⟨le_of_lt (lt_trans hx0.1 hx.1), hx.2⟩
      have hy_icc : y ∈ Audit.A2587s6.unitInt :=
        ⟨le_of_lt (lt_trans hx0.1 hy.1), hy.2⟩
      have hmin : (min (⟨x, hx_icc⟩ : ↥Audit.A2587s6.unitInt) ⟨y, hy_icc⟩).1 = min x y := by
        rcases le_total x y with hxy | hyx
        · have hxy' : (⟨x, hx_icc⟩ : ↥Audit.A2587s6.unitInt) ≤ ⟨y, hy_icc⟩ := hxy
          rw [min_eq_left hxy', min_eq_left hxy]
        · have hyx' : (⟨y, hy_icc⟩ : ↥Audit.A2587s6.unitInt) ≤ ⟨x, hx_icc⟩ := hyx
          rw [min_eq_right hyx', min_eq_right hyx]
      rw [← hmin]
      exact congrArg Subtype.val (h2 ⟨x, hx_icc⟩ ⟨y, hy_icc⟩ hx.1 hy.1)
    · rcases h3 with h3_min | ⟨h3_idemp, c, hc0, hc1, h3_ord⟩
      · left
        intro x y hx hy
        have hmin : (min (⟨x, hx⟩ : ↥Audit.A2587s6.unitInt) ⟨y, hy⟩).1 = min x y := by
          rcases le_total x y with hxy | hyx
          · have hxy' : (⟨x, hx⟩ : ↥Audit.A2587s6.unitInt) ≤ ⟨y, hy⟩ := hxy
            rw [min_eq_left hxy', min_eq_left hxy]
          · have hyx' : (⟨y, hy⟩ : ↥Audit.A2587s6.unitInt) ≤ ⟨x, hx⟩ := hyx
            rw [min_eq_right hyx', min_eq_right hyx]
        rw [← hmin]
        exact congrArg Subtype.val (congrFun (congrFun h3_min ⟨x, hx⟩) ⟨y, hy⟩)
      · right
        refine ⟨congrArg Subtype.val h3_idemp, c, ⟨hc0, hc1⟩, fun x y hx hy => ?_⟩
        have hxy := h3_ord ⟨x, hx⟩ ⟨y, hy⟩
        constructor
        · intro hcond
          refine congrArg Subtype.val (hxy.1 ?_)
          simp only [Set.mem_diff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico]
          exact ⟨⟨⟨hcond.1, hcond.2.1⟩, hcond.2.2.1, hcond.2.2.2.1⟩,
            fun hc => hcond.2.2.2.2 ⟨hc.1.1, hc.1.2, hc.2.1, hc.2.2⟩⟩
        · intro hcond
          have hmin : (min (⟨x, hx⟩ : ↥Audit.A2587s6.unitInt) ⟨y, hy⟩).1 = min x y := by
            rcases le_total x y with hle | hle
            · have hle' : (⟨x, hx⟩ : ↥Audit.A2587s6.unitInt) ≤ ⟨y, hy⟩ := hle
              rw [min_eq_left hle', min_eq_left hle]
            · have hle' : (⟨y, hy⟩ : ↥Audit.A2587s6.unitInt) ≤ ⟨x, hx⟩ := hle
              rw [min_eq_right hle', min_eq_right hle]
          rw [← hmin]
          refine congrArg Subtype.val (hxy.2 ?_)
          simp only [Set.mem_diff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico]
          intro ⟨h1, h2⟩
          rcases hcond with hcond | hcond
          · exact hcond ⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2⟩
          · exact h2 ⟨⟨hcond.1, hcond.2.1⟩, hcond.2.2.1, hcond.2.2.2⟩

end Sub.S2587s6
