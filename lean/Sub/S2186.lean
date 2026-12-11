import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S2186

open Classical in
theorem char_bridge {K : Type} [Field K] [Fintype K] (x : K) :
    Audit.A1633.quadChar x = quadraticChar K x := by
  classical
  simp only [Audit.A1633.quadChar, quadraticChar_apply, quadraticCharFun]
  split_ifs <;> rfl

open Classical in
theorem char_neg {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (x : K) :
    quadraticChar K (-x) = -quadraticChar K x := by
  rw [← neg_one_mul x, map_mul, hm]
  ring

open Classical in
theorem char_opposite {K : Type} [Field K] [Fintype K] (x y : K) :
    quadraticChar K (x * y) = -1 ↔
      (quadraticChar K y = 1 ∧ quadraticChar K x = -1) ∨
      (quadraticChar K y = -1 ∧ quadraticChar K x = 1) := by
  classical
  rw [map_mul]
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rcases quadraticChar_dichotomy hx with hx | hx <;>
    rcases quadraticChar_dichotomy hy with hy | hy <;> simp [hx, hy]

open Classical in
theorem quadratic_filter_bound {K : Type} [Field K] [Fintype K]
    (l c : K) (P : K → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : K => x ^ 2 + l * x + c = 0 ∧ P x)).card ≤ 2 := by
  classical
  by_cases hh : ∃ z : K, z ^ 2 + l * z + c = 0
  · obtain ⟨z, hz⟩ := hh
    have hsub : Finset.univ.filter (fun x : K => x ^ 2 + l * x + c = 0 ∧ P x) ⊆
        {z, -l - z} := by
      intro x hx
      have he := (Finset.mem_filter.mp hx).2.1
      have hf : (x - z) * (x + z + l) = 0 := by linear_combination he - hz
      rcases mul_eq_zero.mp hf with h | h
      · have : x = z := by linear_combination h
        simp [this]
      · have : x = -l - z := by linear_combination h
        simp [this]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have he : Finset.univ.filter (fun x : K => x ^ 2 + l * x + c = 0 ∧ P x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hh ⟨x, (Finset.mem_filter.mp hx).2.1⟩
    simp [he]

open Classical in
theorem selected_quadratic_count {K : Type} [Field K] [Fintype K]
    (a l c : K) (htwo : (2 : K) ≠ 0)
    (hp : quadraticChar K c * quadraticChar K (c - a * l + a ^ 2) = -1) :
    (Finset.univ.filter (fun x : K => x ^ 2 + l * x + c = 0 ∧
      quadraticChar K (x * (x + a)) = -1)).card =
      if quadraticChar K (l ^ 2 - 4 * c) = 1 then 1 else 0 := by
  classical
  let : NeZero (2 : K) := ⟨htwo⟩
  have hpair : ∀ x : K, x ^ 2 + l * x + c = 0 →
      quadraticChar K (x * (x + a)) *
        quadraticChar K ((-l - x) * (-l - x + a)) = -1 := by
    intro x hx
    rw [← map_mul]
    have he : x * (x + a) * ((-l - x) * (-l - x + a)) =
        c * (c - a * l + a ^ 2) := by
      linear_combination (x ^ 2 + l * x + a * l - a ^ 2 - c) * hx
    rw [he, map_mul]
    exact hp
  have hnecessary : ∀ x : K, x ^ 2 + l * x + c = 0 →
      quadraticChar K (l ^ 2 - 4 * c) = 1 := by
    intro x hx
    have hn : 2 * x + l ≠ 0 := by
      intro he
      have hz : -l - x = x := by linear_combination -he
      have hp' := hpair x hx
      rw [hz] at hp'
      nlinarith [sq_nonneg (quadraticChar K (x * (x + a)))]
    have hd : l ^ 2 - 4 * c = (2 * x + l) ^ 2 := by
      linear_combination -4 * hx
    rw [hd]
    exact quadraticChar_sq_one' hn
  by_cases hd : quadraticChar K (l ^ 2 - 4 * c) = 1
  · rw [ite_eq_left hd]
    have hd0 : l ^ 2 - 4 * c ≠ 0 := by
      intro h
      simp [h] at hd
    obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare hd0).mp hd
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (a := (1 : K)) (b := l) (c := c)
      one_ne_zero ⟨r, by simpa [discrim] using hr⟩
    simp only [one_mul, ← pow_two] at hx
    have hp' := hpair x hx
    have hex : ∃ z : K, z ^ 2 + l * z + c = 0 ∧
        quadraticChar K (z * (z + a)) = -1 := by
      have hx0 : x * (x + a) ≠ 0 := by
        intro h
        simp [h] at hp'
      rcases quadraticChar_dichotomy hx0 with hh | hh
      · refine ⟨-l - x, ?_, ?_⟩
        · linear_combination hx
        · rw [hh, one_mul] at hp'
          exact hp'
      · exact ⟨x, hx, hh⟩
    obtain ⟨z, hz, hzc⟩ := hex
    apply Finset.card_eq_one.mpr
    refine ⟨z, ?_⟩
    apply Finset.ext
    intro y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hyc⟩
      have hf : (y - z) * (y + z + l) = 0 := by linear_combination hy - hz
      rcases mul_eq_zero.mp hf with h | h
      · linear_combination h
      · have he : y = -l - z := by linear_combination h
        have hp' := hpair z hz
        rw [hzc, ← he, hyc] at hp'
        norm_num at hp'
    · rintro rfl
      exact ⟨hz, hzc⟩
  · rw [ite_eq_right hd]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hd (hnecessary x (Finset.mem_filter.mp hx).2.1)

open Classical in
theorem solution : Audit.A1633.claim_10 := by
  classical
  intro K _ _ p n hp hn hcard hmod hsize u a b ha hb
  have hm : quadraticChar K (-1) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    rw [FiniteField.isSquare_neg_one_iff, hcard, hmod]
    simp
  have htwo : (2 : K) ≠ 0 := by
    intro h
    have he : (-1 : K) = 1 := by linear_combination -h
    have : (-1 : ℤ) = 1 := by simpa [he] using hm.symm
    norm_num at this
  have heq : ∀ x : K, Audit.A1633.redEqCase2 u a b x ↔
      Audit.A1633.redEqCase3 u a b (-(x + a)) := by
    intro x
    unfold Audit.A1633.redEqCase2 Audit.A1633.redEqCase3
    constructor <;> intro h <;> linear_combination h
  let l : K := a - 2 * u / b
  let c : K := -(a * (u - 1)) / b
  have hnorm : ∀ x : K, Audit.A1633.redEqCase2 u a b x ↔
      x ^ 2 + l * x + c = 0 := by
    intro x
    have he : b * (x ^ 2 + l * x + c) =
        b * x ^ 2 + (a * b - 2 * u) * x - a * (u - 1) := by
      dsimp [l, c]
      field_simp; ring
    rw [Audit.A1633.redEqCase2, ← he, mul_eq_zero, or_iff_right hb]
  let S : Finset K := Finset.univ.filter (fun x : K =>
    x ^ 2 + l * x + c = 0 ∧ quadraticChar K (x * (x + a)) = -1)
  have hcount : Audit.A1633.desiredCountCase2 u a b +
      Audit.A1633.desiredCountCase3 u a b = S.card := by
    let A : Finset K := Finset.univ.filter (fun x : K =>
      x ^ 2 + l * x + c = 0 ∧
      quadraticChar K (x + a) = 1 ∧ quadraticChar K x = -1)
    let B : Finset K := Finset.univ.filter (fun x : K =>
      x ^ 2 + l * x + c = 0 ∧
      quadraticChar K (x + a) = -1 ∧ quadraticChar K x = 1)
    have hc2 : Audit.A1633.desiredCountCase2 u a b = A.card := by
      simp only [Audit.A1633.desiredCountCase2, Audit.A1633.isDesiredCase2,
        char_bridge, hnorm, A]
    have hc3 : Audit.A1633.desiredCountCase3 u a b = B.card := by
      unfold Audit.A1633.desiredCountCase3
      apply Finset.card_bij (fun x _ => -(x + a))
      · intro x hx
        obtain ⟨hx, hxa, hxc⟩ := (Finset.mem_filter.mp hx).2
        have hi : -(-(x + a) + a) = x := by ring
        have hr := (heq (-(x + a))).mpr (by simpa [hi] using hx)
        have hia : -(x + a) + a = -x := by ring
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(hnorm _).mp hr, ?_, ?_⟩
        · rw [hia, char_neg hm, ← char_bridge, hxc]
        · rw [char_neg hm, ← char_bridge, hxa]
          norm_num
      · intro x hx y hy he
        exact add_right_cancel (neg_injective he)
      · intro y hy
        obtain ⟨hyr, hya, hyc⟩ := (Finset.mem_filter.mp hy).2
        refine ⟨-(y + a), ?_, by ring⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change Audit.A1633.redEqCase3 u a b (-(y + a)) ∧
          Audit.A1633.quadChar (-(y + a) + a) = -1 ∧
          Audit.A1633.quadChar (-(y + a)) = 1
        refine ⟨(heq y).mp ((hnorm y).mpr hyr), ?_, ?_⟩
        · have he : -(y + a) + a = -y := by ring
          rw [he, char_bridge, char_neg hm, hyc]
        · rw [char_bridge, char_neg hm, hya]
          norm_num
    have hdis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hx' := (Finset.mem_filter.mp hx).2.2.1
      have hy' := (Finset.mem_filter.mp hy).2.2.1
      omega
    have hu : A ∪ B = S := by
      ext x
      simp only [A, B, S, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, char_opposite]
      tauto
    rw [hc2, hc3, ← Finset.card_union_of_disjoint hdis, hu]
  constructor
  · refine ⟨heq, ?_, ?_⟩
    · intro x hx
      have h1 := hx.1.2.2
      have h2 := hx.2.2.1
      have he : -(x + a) + a = -x := by ring
      rw [he, char_bridge, char_neg hm, ← char_bridge, h1] at h2
      norm_num at h2
    · rw [hcount]
      simpa only [S] using
        quadratic_filter_bound l c (fun x => quadraticChar K (x * (x + a)) = -1)
  · intro hu
    have huc : quadraticChar K (u + 1) = quadraticChar K (u - 1) := by
      simpa only [Audit.A1633.setU1, Finset.mem_filter, Finset.mem_univ,
        true_and, char_bridge] using hu
    have hum : u - 1 ≠ 0 := by
      intro he
      have hz : u + 1 = 0 := quadraticChar_eq_zero_iff.mp (by simpa [he] using huc)
      apply htwo
      linear_combination hz - he
    have hprod : quadraticChar K c * quadraticChar K (c - a * l + a ^ 2) = -1 := by
      have he : c * (c - a * l + a ^ 2) =
          -((a / b) ^ 2 * ((u - 1) * (u + 1))) := by
        dsimp [c, l]
        field_simp; ring
      rw [← map_mul, he, char_neg hm, map_mul,
        quadraticChar_sq_one' (div_ne_zero ha hb), one_mul, map_mul, huc]
      have hh := quadraticChar_sq_one hum
      nlinarith
    have hd : quadraticChar K (a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2) =
        quadraticChar K (l ^ 2 - 4 * c) := by
      have he : a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 = b ^ 2 * (l ^ 2 - 4 * c) := by
        dsimp [l, c]
        field_simp; ring
      rw [he, map_mul, quadraticChar_sq_one' hb, one_mul]
    rw [hcount, char_bridge, hd]
    exact selected_quadratic_count a l c htwo hprod

end Sub.S2186
