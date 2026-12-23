import Mathlib
import Audit.A2694
import Audit.A2694s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2694s5

private lemma boxAt_iff_unitCube (d : ℕ) (a x : Fin d → ℝ) :
    x ∈ Audit.A2694.boxAt a ↔
      x ∈ Audit.A2694s5.unitCube d a := by
  rfl

private lemma tiles_iff_cubeTiling (d : ℕ) (T : Set (Fin d → ℝ)) :
    Audit.A2694.tiles T ↔ Audit.A2694s5.cubeTiling d T := by
  constructor
  · intro h
    constructor
    · intro a ha b hb hab z hz
      rcases h z with ⟨t, ht, huniq⟩
      have hza : z ∈ Audit.A2694.boxAt a :=
        (boxAt_iff_unitCube d a z).2 hz.1
      have hzb : z ∈ Audit.A2694.boxAt b :=
        (boxAt_iff_unitCube d b z).2 hz.2
      have ha' : a = t := huniq a ⟨ha, hza⟩
      have hb' : b = t := huniq b ⟨hb, hzb⟩
      exact hab (ha'.trans hb'.symm)
    · intro z
      rcases h z with ⟨t, ht, _⟩
      exact ⟨t, ht.1, (boxAt_iff_unitCube d t z).1 ht.2⟩
  · intro h z
    rcases h.2 z with ⟨a, ha, hz⟩
    refine ⟨a, ⟨ha, (boxAt_iff_unitCube d a z).2 hz⟩, ?_⟩
    intro b hb
    by_contra hne
    have hcontra :
        z ∈ Audit.A2694s5.unitCube d a ∧
          z ∈ Audit.A2694s5.unitCube d b :=
      ⟨hz, (boxAt_iff_unitCube d b z).1 hb.2⟩
    exact (h.1 a ha b hb.1 (Ne.symm hne)) z hcontra

private lemma shares_iff_cubesFaceshare (d : ℕ) (x y : Fin d → ℝ) :
    Audit.A2694.shares x y ↔
      Audit.A2694s5.cubesFaceshare d x y := by
  constructor
  · rintro ⟨i, hi, heq⟩
    have hdiff : x i = y i + 1 ∨ y i = x i + 1 := by
      by_cases hnonneg : 0 ≤ x i - y i
      · left
        have habs : |x i - y i| = x i - y i := abs_of_nonneg hnonneg
        linarith
      · right
        have hneg : x i - y i < 0 := lt_of_not_ge hnonneg
        have habs : |x i - y i| = -(x i - y i) := abs_of_neg hneg
        linarith
    have hdisj : Audit.A2694s5.cubesDisjoint d x y := by
      intro z hz
      rcases hz with ⟨hzx, hzy⟩
      rcases hzx i with ⟨hx1, hx2⟩
      rcases hzy i with ⟨hy1, hy2⟩
      rcases hdiff with hxy | hyx
      · linarith
      · linarith
    exact ⟨hdisj, i, hdiff, heq⟩
  · rintro ⟨_, i, hdiff, heq⟩
    refine ⟨i, ?_, heq⟩
    rcases hdiff with hxy | hyx
    · have hsub : x i - y i = 1 := by linarith
      rw [hsub]
      norm_num
    · have hsub : x i - y i = -1 := by linarith
      rw [hsub]
      norm_num

private lemma faceshare_self_false (d : ℕ) (x : Fin d → ℝ) :
    ¬ Audit.A2694s5.cubesFaceshare d x x := by
  intro hf
  have hmem : x ∈ Audit.A2694s5.unitCube d x := by
    intro i
    exact ⟨le_rfl, by linarith⟩
  exact hf.1 x ⟨hmem, hmem⟩

private lemma free_iff_no_faceshare (d : ℕ) (T : Set (Fin d → ℝ)) :
    Audit.A2694.freeT T ↔
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        ¬ Audit.A2694s5.cubesFaceshare d x y := by
  constructor
  · intro h x hx y hy hxy hfaces
    exact h x hx y hy ((shares_iff_cubesFaceshare d x y).2 hfaces)
  · intro h a ha b hb hshares
    by_cases hab : a = b
    · rw [hab] at hshares
      exact faceshare_self_false d b
        ((shares_iff_cubesFaceshare d b b).1 hshares)
    · exact h a ha b hb hab
        ((shares_iff_cubesFaceshare d a b).1 hshares)

private lemma period2_iff_periodic (d : ℕ) (T : Set (Fin d → ℝ)) :
    Audit.A2694.period2 T ↔ Audit.A2694s5.periodic d T := by
  constructor
  · intro h t ht z
    exact h t ht z
  · intro h a ha z
    exact h a ha z

private lemma exists_facefree_iff (d : ℕ) :
    (∃ T : Set (Fin d → ℝ),
        Audit.A2694.tiles T ∧ Audit.A2694.freeT T) ↔
      ∃ T : Set (Fin d → ℝ),
        Audit.A2694s5.faceshareFree d T := by
  constructor
  · rintro ⟨T, hTile, hFree⟩
    refine ⟨T, ?_⟩
    refine ⟨?_, ?_⟩
    · exact (tiles_iff_cubeTiling d T).1 hTile
    · exact (free_iff_no_faceshare d T).1 hFree
  · rintro ⟨T, hFaceFree⟩
    exact ⟨T,
      (tiles_iff_cubeTiling d T).2 hFaceFree.1,
      (free_iff_no_faceshare d T).2 hFaceFree.2⟩

private lemma exists_periodic_facefree_iff (d : ℕ) :
    (∃ T : Set (Fin d → ℝ),
        Audit.A2694.tiles T ∧
          Audit.A2694.period2 T ∧
            Audit.A2694.freeT T) ↔
      ∃ T : Set (Fin d → ℝ),
        Audit.A2694s5.faceshareFree d T ∧
          Audit.A2694s5.periodic d T := by
  constructor
  · rintro ⟨T, hTile, hPer, hFree⟩
    refine ⟨T, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · exact (tiles_iff_cubeTiling d T).1 hTile
      · exact (free_iff_no_faceshare d T).1 hFree
    · exact (period2_iff_periodic d T).1 hPer
  · rintro ⟨T, hFaceFree, hPer⟩
    exact ⟨T,
      (tiles_iff_cubeTiling d T).2 hFaceFree.1,
      (period2_iff_periodic d T).2 hPer,
      (free_iff_no_faceshare d T).2 hFaceFree.2⟩

theorem solution : Audit.A2694.claim_5 ↔ Audit.A2694s5.claim_1 := by
  constructor
  · intro h5 d hd hSperiodic
    have hAperiodic :
        ¬ ∃ T : Set (Fin d → ℝ),
          Audit.A2694.tiles T ∧
            Audit.A2694.period2 T ∧
              Audit.A2694.freeT T := by
      intro h
      exact hSperiodic ((exists_periodic_facefree_iff d).1 h)
    have hAdim : Audit.A2694.kellerIn d := h5 d hd hAperiodic
    intro hSfree
    exact hAdim ((exists_facefree_iff d).2 hSfree)
  · intro h1 d hd hAperiodic
    have hSperiodic : Audit.A2694s5.kellerTruePeriodic d := by
      intro h
      exact hAperiodic ((exists_periodic_facefree_iff d).2 h)
    have hSdim : Audit.A2694s5.kellerTrueDimension d :=
      h1 d hd hSperiodic
    intro hAfree
    exact hSdim ((exists_facefree_iff d).1 hAfree)

end Sub.S2694s5
