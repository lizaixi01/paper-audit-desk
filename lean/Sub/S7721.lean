import Mathlib
import Audit.A2587

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7721

open Audit.A2587

open Filter Topology

theorem prove_claim_7 : Audit.A2587.claim_7 := by
  rintro T F ⟨⟨hT, hcomm, hassoc, hmono, hid⟩, _, hhom⟩
  let I := Set.Ioo (0 : ℝ) 1
  let U := Set.Icc (0 : ℝ) 1
  let D (x : ℝ) := T x x
  let S := D '' I
  let a := sSup S
  have hsub : I ⊆ U := Set.Ioo_subset_Icc_self
  have h1 : (1 : ℝ) ∈ U := ⟨zero_le_one, le_rfl⟩
  have hm {x y z w : ℝ} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
      (hxz : x ≤ z) (hyw : y ≤ w) : T x y ≤ T z w := by
    apply (hmono x y w hx hy hw hyw).trans
    rw [hcomm x w hx hw, hcomm z w hz hw]
    exact hmono w x z hw hx hz hxz
  have hD {x : ℝ} (hx : x ∈ I) : D x ∈ U := hT x x (hsub hx) (hsub hx)
  have hS : S.Nonempty := ⟨D (1/2), 1/2, by norm_num [I], rfl⟩
  have hUpper : ∀ r ∈ S, r ≤ 1 := by
    rintro _ ⟨_, hx, rfl⟩
    exact (hD hx).2
  have ha {x : ℝ} (hx : x ∈ I) : D x ≤ a :=
    le_csSup (show BddAbove S from ⟨1, hUpper⟩) ⟨x, hx, rfl⟩
  have hau : a ∈ U := by
    have hh : (1/2 : ℝ) ∈ I := by norm_num [I]
    exact ⟨(hD hh).1.trans (ha hh), csSup_le hS hUpper⟩
  have ht : Tendsto D (𝓝[<] (1 : ℝ)) (𝓝 a) := by
    have hlt : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x < 1 := self_mem_nhdsWithin
    apply tendsto_order.mpr
    constructor
    · intro r hr
      obtain ⟨_, ⟨x, hx, rfl⟩, hrx⟩ := exists_lt_of_lt_csSup hS hr
      filter_upwards [hlt, (eventually_gt_nhds hx.2).filter_mono nhdsWithin_le_nhds] with y hy hxy
      have hy' : y ∈ U := hsub ⟨hx.1.trans hxy, hy⟩
      exact hrx.trans_le (hm (hsub hx) (hsub hx) hy' hy' hxy.le hxy.le)
    · intro r hr
      filter_upwards [hlt, (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds] with y hy hyp
      exact (ha ⟨hyp, hy⟩).trans_lt hr
  rcases hau.2.eq_or_lt with he | hlt
  · exact Or.inl (he ▸ ht)
  right
  suffices a = 0 by exact this ▸ ht
  by_contra hne
  have hap := hau.1.lt_of_ne (Ne.symm hne)
  have hai : a ∈ I := ⟨hap, hlt⟩
  -- Factoring x = z * (x/z) gives this bound without assuming continuity of T.
  have hscale {x z : ℝ} (hx : x ∈ I) (hz : z ∈ I) (hxz : x < z) :
      D x ≤ T z (z*a) := by
    have hr : x/z ∈ I := ⟨div_pos hx.1 hz.1, (div_lt_one hz.1).mpr hxz⟩
    have hh := hhom (x/z) (x/z) z (hsub hr) (hsub hr) (hsub hz)
    have hh' := hhom 1 (D (x/z)) z h1 (hD hr) (hsub hz)
    rw [hcomm 1 _ h1 (hD hr), hid _ (hD hr), mul_one] at hh'
    rw [mul_div_cancel₀ _ hz.1.ne'] at hh
    calc
      D x = T z (z * D (x/z)) := hh.trans hh'.symm
      _ ≤ _ := hmono _ _ _ (hsub hz) (icc01_mul_mem (hsub hz) (hD hr))
        (icc01_mul_mem (hsub hz) hau) (mul_le_mul_of_nonneg_left (ha hr) hz.1.le)
  have hprod {z : ℝ} (hz : z ∈ I) : z*a < a := mul_lt_of_lt_one_left hap hz.2
  have hltD : D a < a := by
    obtain ⟨z, haz, hz1⟩ := exists_between hlt
    have hz : z ∈ I := ⟨hap.trans haz, hz1⟩
    have hza := icc01_mul_mem (hsub hz) hau
    calc
      D a ≤ T z (z*a) := hscale hai hz haz
      _ = T (z*a) z := hcomm _ _ (hsub hz) hza
      _ ≤ T (z*a) 1 := hmono _ _ _ hza (hsub hz) h1 hz1.le
      _ = z*a := hid _ hza
      _ < a := hprod hz
  apply hltD.not_ge
  apply csSup_le hS
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hxz, hz1⟩ := exists_between hx.2
  have hz : z ∈ I := ⟨hx.1.trans hxz, hz1⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hzw⟩ := exists_lt_of_lt_csSup hS (hprod hz)
  let y := max z w
  have hy : y ∈ I := ⟨hz.1.trans_le (le_max_left _ _), max_lt hz.2 hw.2⟩
  have hwy : w ≤ y := le_max_right _ _
  have hzy : z*a ≤ D y :=
    hzw.le.trans (hm (hsub hw) (hsub hw) (hsub hy) (hsub hy) hwy hwy)
  obtain ⟨t, hyt, ht1⟩ := exists_between hy.2
  have hti : t ∈ I := ⟨hy.1.trans hyt, ht1⟩
  have hta := icc01_mul_mem (hsub hti) hau
  calc
    D x ≤ T z (z*a) := hscale hx hz hxz
    _ ≤ T y (D y) := hm (hsub hz) (icc01_mul_mem (hsub hz) hau)
      (hsub hy) (hD hy) (le_max_left _ _) hzy
    _ ≤ T t (T t (t*a)) := hm (hsub hy) (hD hy) (hsub hti)
      (hT _ _ (hsub hti) hta) hyt.le (hscale hy hti hyt)
    _ = T (D t) (t*a) := hassoc _ _ _ (hsub hti) (hsub hti) hta
    _ ≤ D a := hm (hD hti) hta hau hau (ha hti) (hprod hti).le

end Sub.S7721
