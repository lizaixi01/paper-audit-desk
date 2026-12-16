import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Audit.A1640

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5210

open Audit.A1640

theorem lattice_eq_bases {N : ℕ} (M : FinMatroid N) :
    ehrhartCount (matroidPolytope M) 1 = (basesFinset M).card := by
  let f : Finset (Fin N) → Fin N → ℤ := fun B i => if i ∈ B then 1 else 0
  have hinj : Function.Injective f := by
    intro B C h
    ext i
    have he := congrFun h i
    by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;> simp [f, hB, hC] at he ⊢
  have hbound : matroidPolytope M ⊆ Set.Icc (0 : Fin N → ℝ) 1 := by
    refine convexHull_min ?_ (convex_Icc _ _)
    rintro _ ⟨B, _, rfl⟩
    constructor <;> intro i <;> by_cases hi : i ∈ B <;> simp [basisVec, hi]
  unfold ehrhartCount
  have heq : {z : Fin N → ℤ | ∃ x ∈ matroidPolytope M,
        ∀ j, (z j : ℝ) = ((1 : ℕ) : ℝ) * x j} = f '' (↑(basesFinset M) : Set _) := by
    ext z
    constructor
    · rintro ⟨x, hx, hz⟩
      simp only [Nat.cast_one, one_mul] at hz
      have hext : x ∈ (matroidPolytope M).extremePoints ℝ := by
        refine mem_extremePoints_iff_left.mpr ⟨hx, ?_⟩
        rintro y hy w hw ⟨a, b, ha, hb, hab, hxy⟩
        funext i
        have hl : 0 ≤ x i := (hbound hx).1 i
        have hu : x i ≤ 1 := (hbound hx).2 i
        have hl' : (0:ℤ) ≤ z i := by exact_mod_cast (show (0:ℝ) ≤ z i by rw [hz i]; exact hl)
        have hu' : z i ≤ (1:ℤ) := by exact_mod_cast (show (z i:ℝ) ≤ 1 by rw [hz i]; exact hu)
        have yl : 0 ≤ y i := (hbound hy).1 i
        have yu : y i ≤ 1 := (hbound hy).2 i
        have wl : 0 ≤ w i := (hbound hw).1 i
        have wu : w i ≤ 1 := (hbound hw).2 i
        have he : a * y i + b * w i = x i := congrFun hxy i
        have hh := hz i
        rcases (show z i = 0 ∨ z i = 1 by omega) with hi | hi
        · rw [hi, Int.cast_zero] at hh
          refine le_antisymm ?_ (hh ▸ yl)
          by_contra! h
          linarith only [he, hh, mul_pos ha (show 0 < y i by linarith), mul_nonneg hb.le wl]
        · rw [hi, Int.cast_one] at hh
          refine le_antisymm (hh ▸ yu) ?_
          by_contra! h
          linarith only [he, hh, hab, mul_lt_mul_of_pos_left (show y i < 1 by linarith) ha,
            mul_le_mul_of_nonneg_left wu hb.le]
      obtain ⟨B,hB,rfl⟩ := extremePoints_convexHull_subset hext
      refine ⟨B, by simpa [basesFinset] using hB, ?_⟩
      funext i
      have hh := hz i
      by_cases hi : i ∈ B <;> simp [basisVec, hi] at hh <;> simp [f, hi, hh]
    · rintro ⟨B, hB, rfl⟩
      refine ⟨basisVec B, subset_convexHull ℝ _ ⟨B, ?_, rfl⟩, ?_⟩
      · simpa [basesFinset] using hB
      · intro j
        by_cases hj : j ∈ B <;> simp [f, basisVec, hj]
  rw [heq, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

theorem count_schubert (S : Finset (Fin 5)) :
    (basesFinset (schubertMatroid 5 S)).card =
    (Finset.univ.filter (fun B : Finset (Fin 5) => B.card = S.card ∧
        ∀ x : Fin 5, (B.filter (fun y => x ≤ y)).card ≤
          (S.filter (fun y => x ≤ y)).card)).card := by
  let M := schubertMatroid 5 S
  have hS : M.indep S := fun _ => le_rfl
  have ub : ∀ B, M.indep B → B.card ≤ S.card := by
    intro B h
    have hz : ∀ i : Fin 5, (0 : Fin 5) ≤ i := by decide
    have hh : (B.filter (fun y => 0 ≤ y)).card ≤ (S.filter (fun y => 0 ≤ y)).card := h 0
    simpa [hz] using hh
  apply congrArg Finset.card
  ext B
  simp only [basesFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  change isBasis M B ↔ B.card = S.card ∧ M.indep B
  constructor
  · rintro ⟨h,hmax⟩
    refine ⟨le_antisymm (ub B h) ?_, h⟩
    by_contra! hlt
    obtain ⟨j,hj,hj'⟩ := M.exchange h hS hlt
    have he := hmax _ hj' (Finset.subset_insert _ _)
    exact (Finset.mem_sdiff.mp hj).2 (he ▸ Finset.mem_insert_self j B)
  · rintro ⟨h,hB⟩
    refine ⟨hB, fun I hI hs => (Finset.eq_of_subset_of_card_le hs ?_).symm⟩
    exact (ub I hI).trans h.ge

theorem solution : ¬ Audit.A1640.claim_11 := by
  intro h
  have he := (h 1 2 1 le_rfl (by decide) le_rfl).1
  rw [lattice_eq_bases, lattice_eq_bases] at he
  unfold notchedMatroid at he
  rw [count_schubert, count_schubert] at he
  have hn := Nat.cast_injective (R := ℚ) he
  revert hn
  decide +kernel

end Sub.S5210
