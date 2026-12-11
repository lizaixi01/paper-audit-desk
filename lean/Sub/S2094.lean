import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S2094

open Audit.A1633
open Classical

theorem char_bridge {K : Type} [Field K] [Fintype K] (x : K) :
    quadChar x = quadraticChar K x := by
  classical
  simp only [quadChar, quadraticChar_apply, quadraticCharFun]
  split_ifs <;> rfl

theorem char_neg {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (x : K) :
    quadraticChar K (-x) = -quadraticChar K x := by
  rw [← neg_one_mul x, map_mul, hm]
  ring

theorem char_two_ne_zero {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) : (2 : K) ≠ 0 := by
  intro h
  have he : (-1 : K) = 1 := by linear_combination -h
  have : (-1 : ℤ) = 1 := by simpa [he] using hm.symm
  norm_num at this

theorem nh_frac {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) (u : K) {x : K} (hx : x ≠ 0) :
    genNessHelleseth u x = (u * (quadraticChar K x : K) + 1) / x := by
  have hcard := Fintype.one_lt_card (α := K)
  have hchar : ringChar K ≠ 2 := by
    intro h
    have he := FiniteField.even_card_of_char_two h
    omega
  have hexp : (Fintype.card K - 1) / 2 - 1 + 1 = Fintype.card K / 2 := by omega
  have heuler : (quadraticChar K x : K) = x ^ (Fintype.card K / 2) :=
    quadraticChar_eq_pow_of_char_ne_two' hchar x
  have hinv : x ^ (Fintype.card K - 2) * x = 1 := by
    rw [← pow_succ, show Fintype.card K - 2 + 1 = Fintype.card K - 1 by omega]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  apply (eq_div_iff hx).mpr
  unfold genNessHelleseth
  rw [add_mul, mul_assoc, ← pow_succ, hexp, ← heuler, hinv]

theorem quadratic_count {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (a c : K) (s : ℤ)
    (hs : s = 1 ∨ s = -1) :
    (Finset.univ.filter (fun x : K => x ^ 2 + a * x + c = 0 ∧
      quadraticChar K (x + a) = s ∧ quadraticChar K x = s)).card =
      if quadraticChar K (a ^ 2 - 4 * c) = 1 ∧ quadraticChar K c = -1
      then 1 else 0 := by
  classical
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsneg : -s ≠ s := by rcases hs with rfl | rfl <;> norm_num
  have htwo := char_two_ne_zero hm
  have hnecessary : ∀ x : K, x ^ 2 + a * x + c = 0 →
      quadraticChar K (x + a) = s → quadraticChar K x = s →
      quadraticChar K (a ^ 2 - 4 * c) = 1 ∧ quadraticChar K c = -1 := by
    intro x he hy hx
    have ht : 2 * x + a ≠ 0 := by
      intro ht
      have heq : x + a = -x := by linear_combination ht
      rw [heq, char_neg hm, hx] at hy
      exact hsneg hy
    have hd : a ^ 2 - 4 * c = (2 * x + a) ^ 2 := by linear_combination -4 * he
    have hc : c = -(x * (x + a)) := by linear_combination he
    constructor
    · rw [hd]
      exact quadraticChar_sq_one' ht
    · rw [hc, char_neg hm, map_mul, hx, hy, hss]
  by_cases hc : quadraticChar K (a ^ 2 - 4 * c) = 1 ∧ quadraticChar K c = -1
  · rw [ite_eq_left hc]
    have hd0 : a ^ 2 - 4 * c ≠ 0 := by intro h; simpa [h] using hc.1
    obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare hd0).mp hc.1
    let x : K := (r - a) / 2
    have he : x ^ 2 + a * x + c = 0 := by
      dsimp [x]
      field_simp
      linear_combination -hr
    have hprod : quadraticChar K x * quadraticChar K (x + a) = 1 := by
      rw [← map_mul]
      have hh : x * (x + a) = -c := by linear_combination he
      rw [hh, char_neg hm, hc.2]
      norm_num
    have hx0 : x ≠ 0 := by intro h; simp [h] at hprod
    have hxy : quadraticChar K (x + a) = quadraticChar K x := by
      rcases quadraticChar_dichotomy hx0 with h | h <;>
        rw [h] at hprod ⊢ <;> linarith
    have hex : ∃ z : K, z ^ 2 + a * z + c = 0 ∧
        quadraticChar K (z + a) = s ∧ quadraticChar K z = s := by
      by_cases hx : quadraticChar K x = s
      · exact ⟨x, he, hxy.trans hx, hx⟩
      · have hn : quadraticChar K x = -s := by
          rcases quadraticChar_dichotomy hx0 with h | h <;>
            rcases hs with rfl | rfl <;> omega
        refine ⟨-(x + a), ?_, ?_, ?_⟩
        · linear_combination he
        · rw [show -(x + a) + a = -x by ring, char_neg hm, hn, neg_neg]
        · rw [char_neg hm, hxy, hn, neg_neg]
    obtain ⟨z, hz, hza, hzx⟩ := hex
    apply Finset.card_eq_one.mpr
    refine ⟨z, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hya, hyx⟩
      have hf : (y - z) * (y + z + a) = 0 := by linear_combination hy - hz
      rcases mul_eq_zero.mp hf with h | h
      · linear_combination h
      · have hh : y = -(z + a) := by linear_combination h
        rw [hh, char_neg hm, hza] at hyx
        exact (hsneg hyx).elim
    · rintro rfl
      exact ⟨hz, hza, hzx⟩
  · rw [ite_eq_right hc]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hc (hnecessary x hx.1 hx.2.1 hx.2.2)

theorem quadratic_count_scaled {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (a b d : K) (s : ℤ)
    (hb : b ≠ 0) (hs : s = 1 ∨ s = -1) :
    (Finset.univ.filter (fun x : K => b * x ^ 2 + b * a * x + d = 0 ∧
      quadraticChar K (x + a) = s ∧ quadraticChar K x = s)).card =
      if quadraticChar K (a ^ 2 * b ^ 2 - 4 * d * b) = 1 ∧
        quadraticChar K (d / b) = -1 then 1 else 0 := by
  classical
  have he : ∀ x : K, b * x ^ 2 + b * a * x + d = 0 ↔
      x ^ 2 + a * x + d / b = 0 := by
    intro x
    have h : b * (x ^ 2 + a * x + d / b) = b * x ^ 2 + b * a * x + d := by
      field_simp
    rw [← h, mul_eq_zero, or_iff_right hb]
  have hd : quadraticChar K (a ^ 2 * b ^ 2 - 4 * d * b) =
      quadraticChar K (a ^ 2 - 4 * (d / b)) := by
    have h : a ^ 2 * b ^ 2 - 4 * d * b = b ^ 2 * (a ^ 2 - 4 * (d / b)) := by
      field_simp
    rw [h, map_mul, quadraticChar_sq_one' hb, one_mul]
  simp_rw [he, hd]
  exact quadratic_count hm a (d / b) s hs

theorem same_counts {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (u a b : K) (hb : b ≠ 0) :
    desiredCountCase1 u a b =
      (if quadraticChar K (a ^ 2 * b ^ 2 - 4 * (u + 1) * a * b) = 1 ∧
        quadraticChar K (a * (u + 1) / b) = -1 then 1 else 0) ∧
    desiredCountCase4 u a b =
      (if quadraticChar K (a ^ 2 * b ^ 2 + 4 * (u - 1) * a * b) = 1 ∧
        quadraticChar K (a * (u - 1) / b) = 1 then 1 else 0) := by
  constructor
  · have h := quadratic_count_scaled hm a b (a * (u + 1)) 1 hb (Or.inl rfl)
    have hd : a ^ 2 * b ^ 2 - 4 * (a * (u + 1)) * b =
        a ^ 2 * b ^ 2 - 4 * (u + 1) * a * b := by ring
    simpa only [desiredCountCase1, isDesiredCase1, redEqCase1, char_bridge, hd] using h
  · have h := quadratic_count_scaled hm a b (-(a * (u - 1))) (-1) hb (Or.inr rfl)
    have hd : a ^ 2 * b ^ 2 - 4 * (-(a * (u - 1))) * b =
        a ^ 2 * b ^ 2 + 4 * (u - 1) * a * b := by ring
    have hc : quadraticChar K (-(a * (u - 1)) / b) = -1 ↔
        quadraticChar K (a * (u - 1) / b) = 1 := by
      rw [neg_div, char_neg hm]
      omega
    simp only [hd, hc] at h
    simpa only [desiredCountCase4, isDesiredCase4, redEqCase4,
      char_bridge, sub_eq_add_neg] using h

theorem char_opposite {K : Type} [Field K] [Fintype K] (x y : K) :
    quadraticChar K (x * y) = -1 ↔
      (quadraticChar K y = 1 ∧ quadraticChar K x = -1) ∨
      (quadraticChar K y = -1 ∧ quadraticChar K x = 1) := by
  rw [map_mul]
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rcases quadraticChar_dichotomy hx with hx | hx <;>
    rcases quadraticChar_dichotomy hy with hy | hy <;> simp [hx, hy]

theorem combined_count {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (u a b : K) :
    desiredCountCase2 u a b + desiredCountCase3 u a b =
      (Finset.univ.filter (fun x : K => redEqCase2 u a b x ∧
        quadraticChar K (x * (x + a)) = -1)).card := by
  classical
  let S := Finset.univ.filter (fun x : K => redEqCase2 u a b x ∧
    quadraticChar K (x + a) = 1 ∧ quadraticChar K x = -1)
  let T := Finset.univ.filter (fun x : K => redEqCase2 u a b x ∧
    quadraticChar K (x + a) = -1 ∧ quadraticChar K x = 1)
  have hS : desiredCountCase2 u a b = S.card := by
    simp only [desiredCountCase2, isDesiredCase2, char_bridge, S]
  have hT : desiredCountCase3 u a b = T.card := by
    unfold desiredCountCase3
    apply Finset.card_bij (fun x _ => -(x + a))
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        isDesiredCase3, char_bridge] at hx
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · dsimp [redEqCase2, redEqCase3] at *
        linear_combination hx.1
      · rw [show -(x + a) + a = -x by ring, char_neg hm, hx.2.2]
      · rw [char_neg hm, hx.2.1]
        norm_num
    · intro x hx y hy he
      linear_combination -he
    · intro y hy
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨-(y + a), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          isDesiredCase3, char_bridge]
        refine ⟨?_, ?_, ?_⟩
        · dsimp [redEqCase2, redEqCase3] at *
          linear_combination hy.1
        · rw [show -(y + a) + a = -y by ring, char_neg hm, hy.2.2]
        · rw [char_neg hm, hy.2.1]
          norm_num
      · ring
  rw [hS, hT, ← Finset.card_union_of_disjoint]
  · apply congrArg Finset.card
    ext x
    simp only [Finset.mem_union, S, T, Finset.mem_filter, Finset.mem_univ,
      true_and, char_opposite]
    tauto
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    omega

theorem count_via_disc {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (u a b : K) (hb : b ≠ 0) :
    desiredCountCase2 u a b + desiredCountCase3 u a b =
      (Finset.univ.filter (fun r : K =>
        r ^ 2 = a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 ∧
        quadraticChar K (2 * u ^ 2 - a * b + u * r) = -1)).card := by
  classical
  rw [combined_count hm]
  have h2 := char_two_ne_zero hm
  have hb2 := quadraticChar_sq_one' hb
  apply Finset.card_bij (fun x _ => 2 * b * x + a * b - 2 * u)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have he := hx.1
    dsimp [redEqCase2] at he
    refine ⟨?_, ?_⟩
    · linear_combination 4 * b * he
    · have ht : 2 * u ^ 2 - a * b + u * (2 * b * x + a * b - 2 * u) =
          b ^ 2 * (x * (x + a)) := by linear_combination -b * he
      rw [ht, map_mul, hb2, one_mul, hx.2]
  · intro x hx y hy he
    apply mul_left_cancel₀ (mul_ne_zero h2 hb)
    linear_combination he
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    let x : K := (r - a * b + 2 * u) / (2 * b)
    have he : redEqCase2 u a b x := by
      dsimp [redEqCase2, x]
      field_simp
      linear_combination hr.1
    have hx : 2 * b * x + a * b - 2 * u = r := by
      dsimp [x]
      field_simp
      ring
    refine ⟨x, ?_, hx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨he, ?_⟩
    have ht : 2 * u ^ 2 - a * b + u * r = b ^ 2 * (x * (x + a)) := by
      rw [← hx]
      dsimp [redEqCase2] at he
      linear_combination -b * he
    simpa only [ht, map_mul, hb2, one_mul] using hr.2

theorem filtered_square_roots {K : Type} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) (d : K) (P : K → Prop)
    (hP : ∀ r s : K, r ^ 2 = d → s ^ 2 = d → (P r ↔ P s)) :
    (Finset.univ.filter (fun r : K => r ^ 2 = d ∧ P r)).card =
      if quadraticChar K d = 1 ∧ ∀ r : K, r ^ 2 = d → P r then 2
      else if d = 0 ∧ ∀ r : K, r ^ 2 = d → P r then 1 else 0 := by
  classical
  by_cases hd : d = 0
  · subst d
    have hc : quadraticChar K (0 : K) ≠ 1 := by simp
    simp only [hc, false_and, ite_false, true_and]
    by_cases hp : P 0
    · have hall : ∀ r : K, r ^ 2 = 0 → P r := by
        intro r hr
        have : r = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hr
        simpa [this] using hp
      rw [ite_eq_left hall]
      have he : Finset.univ.filter (fun r : K => r ^ 2 = 0 ∧ P r) = {0} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)]
        exact ⟨And.left, fun h => ⟨h, h ▸ hp⟩⟩
      rw [he, Finset.card_singleton]
    · simp [pow_eq_zero_iff, hp]
  · by_cases hs : IsSquare d
    · obtain ⟨r, hr⟩ := hs
      have hr2 : r ^ 2 = d := by rw [pow_two]; exact hr.symm
      have hr0 : r ≠ 0 := by intro h; simp [h] at hr2; exact hd hr2.symm
      have hc : quadraticChar K d = 1 :=
        (quadraticChar_one_iff_isSquare hd).mpr ⟨r, hr⟩
      have hne : r ≠ -r := by
        intro h
        apply mul_ne_zero h2 hr0
        linear_combination h
      have hroots : ∀ s : K, s ^ 2 = d ↔ s = r ∨ s = -r := by
        intro s
        rw [← hr2, sq_eq_sq_iff_eq_or_eq_neg]
      by_cases hp : P r
      · have hall : ∀ s : K, s ^ 2 = d → P s := fun s hs => (hP r s hr2 hs).mp hp
        rw [ite_eq_left ⟨hc, hall⟩]
        have he : Finset.univ.filter (fun s : K => s ^ 2 = d ∧ P s) = {r, -r} := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => (hroots s).mp h.1,
            fun h => ⟨(hroots s).mpr h, hall s ((hroots s).mpr h)⟩⟩
        rw [he, Finset.card_pair hne]
      · have hall : ¬ ∀ s : K, s ^ 2 = d → P s := fun h => hp (h r hr2)
        simp only [hc, hall, and_false, ite_false, hd]
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact hp ((hP r s hr2 hs.1).mpr hs.2)
    · have hc : quadraticChar K d ≠ 1 := fun h => hs ((quadraticChar_one_iff_isSquare hd).mp h)
      simp only [hc, hd, false_and, ite_false]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact hs ⟨r, by simpa [pow_two] using hr.1.symm⟩

theorem u0_square {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (u : K)
    (hu : quadraticChar K (u + 1) ≠ quadraticChar K (u - 1))
    (hu1 : u ≠ 1) (hum : u ≠ -1) : quadraticChar K (1 - u ^ 2) = 1 := by
  have hup : u + 1 ≠ 0 := by intro h; apply hum; linear_combination h
  have humi : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  rw [show 1 - u ^ 2 = -((u + 1) * (u - 1)) by ring, char_neg hm, map_mul]
  rcases quadraticChar_dichotomy hup with hp | hp <;>
    rcases quadraticChar_dichotomy humi with hn | hn <;> simp_all

theorem mixed_count {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (u a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : quadraticChar K (1 - u ^ 2) = 1) :
    desiredCountCase2 u a b + desiredCountCase3 u a b =
      if quadraticChar K (a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2) = 1 ∧
          ∀ r : K, r ^ 2 = a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 →
            quadraticChar K (2 * u ^ 2 - a * b + u * r) = -1 then 2
      else if a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 = 0 ∧
          ∀ r : K, r ^ 2 = a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 →
            quadraticChar K (2 * u ^ 2 - a * b + u * r) = -1 then 1 else 0 := by
  classical
  rw [count_via_disc hm u a b hb]
  have hP : ∀ r s : K,
      r ^ 2 = a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 →
      s ^ 2 = a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 →
      (quadraticChar K (2 * u ^ 2 - a * b + u * r) = -1 ↔
       quadraticChar K (2 * u ^ 2 - a * b + u * s) = -1) := by
    intro r s hr hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hr.symm) with he | he
    · rw [he]
    · rw [he]
      have ht : (2 * u ^ 2 - a * b + u * r) * (2 * u ^ 2 - a * b + u * -r) =
          (a * b) ^ 2 * (1 - u ^ 2) := by linear_combination -u ^ 2 * hr
      have htchar : quadraticChar K (2 * u ^ 2 - a * b + u * r) *
          quadraticChar K (2 * u ^ 2 - a * b + u * -r) = 1 := by
        rw [← map_mul, ht, map_mul, quadraticChar_sq_one' (mul_ne_zero ha hb), hc]
        norm_num
      constructor <;> intro h <;> rw [h] at htchar <;> linarith
  have hcount := filtered_square_roots (char_two_ne_zero hm)
    (a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2)
    (fun r : K => quadraticChar K (2 * u ^ 2 - a * b + u * r) = -1) hP
  convert hcount using 1
  · apply congrArg Finset.card
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · split_ifs <;> rfl

theorem char_neg_square_criterion {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (x : K) :
    quadraticChar K x = -1 ↔ IsSquare (-x) ∧ x ≠ 0 := by
  constructor
  · intro h
    have hx : x ≠ 0 := by intro hx; simp [hx] at h
    refine ⟨(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hx)).mp ?_, hx⟩
    rw [char_neg hm, h]
    norm_num
  · rintro ⟨hs, hx⟩
    have h := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hx)).mpr hs
    rw [char_neg hm] at h
    linarith

set_option maxHeartbeats 800000 in
theorem char_algebra_criterion {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (h2 : (2 : K) ≠ 0)
    (u s t r : K) (hu : u ≠ 0) (hs0 : s ≠ 0) (hr0 : r ≠ 0)
    (hs : s ^ 2 = 1 - u ^ 2) (hr : r ^ 2 = t ^ 2 - 4 * t + 4 * u ^ 2) :
    (quadraticChar K (2 * u ^ 2 - t + u * r) = -1 ∧
      quadraticChar K (2 * u ^ 2 - t - u * r) = -1) ↔
      quadraticChar K (2 * t * (1 + s) - 4 * u ^ 2) = 1 := by
  classical
  let w := 2 * t * (1 + s) - 4 * u ^ 2
  have hwprod : w * (2 * t * (1 - s) - 4 * u ^ 2) = (2 * u * r) ^ 2 := by
    dsimp [w]
    linear_combination -4 * t ^ 2 * hs - 4 * u ^ 2 * hr
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_mul] at hwprod
    exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero h2 hu) hr0)) hwprod.symm
  have hwiff : quadraticChar K w = 1 ↔ IsSquare w := quadraticChar_one_iff_isSquare hw0
  rw [hwiff]
  constructor
  · rintro ⟨hp, hn⟩
    obtain ⟨x, hx⟩ := ((char_neg_square_criterion hm _).mp hp).1.exists_sq
    obtain ⟨y, hy⟩ := ((char_neg_square_criterion hm _).mp hn).1.exists_sq
    have hf : (w - (x + y) ^ 2) * (w - (x - y) ^ 2) = 0 := by
      dsimp [w]
      linear_combination (4 * t ^ 2) * hs + (4 * u ^ 2) * hr -
        (x ^ 2 - y ^ 2 - 2 * u * r) * (hx - hy) + 2 * w * (hx + hy)
    rcases mul_eq_zero.mp hf with h | h
    · exact (isSquare_iff_exists_sq _).mpr ⟨x + y, sub_eq_zero.mp h⟩
    · exact (isSquare_iff_exists_sq _).mpr ⟨x - y, sub_eq_zero.mp h⟩
  · intro hw
    obtain ⟨z, hz⟩ := hw.exists_sq
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz; exact hw0 hz
    have ht : t ≠ 0 := by
      intro ht
      have hneg : quadraticChar K w = -1 := by
        apply (char_neg_square_criterion hm w).mpr
        refine ⟨?_, hw0⟩
        apply (isSquare_iff_exists_sq _).mpr
        refine ⟨2 * u, ?_⟩
        dsimp [w]
        rw [ht]
        ring
      have hone := hwiff.mpr hw
      omega
    have hv (e : K) (he : e = r ∨ e = -r) :
        quadraticChar K (2 * u ^ 2 - t + u * e) = -1 := by
      have he2 : e ^ 2 = t ^ 2 - 4 * t + 4 * u ^ 2 := by
        rcases he with h | h <;> simp [h, hr]
      have hv0 : 2 * u ^ 2 - t + u * e ≠ 0 := by
        intro hv
        have hp : (2 * u ^ 2 - t + u * e) * (2 * u ^ 2 - t - u * e) = (s * t) ^ 2 := by
          linear_combination -t ^ 2 * hs - u ^ 2 * he2
        rw [hv, zero_mul] at hp
        exact (pow_ne_zero 2 (mul_ne_zero hs0 ht)) hp.symm
      apply (char_neg_square_criterion hm _).mpr
      refine ⟨?_, hv0⟩
      apply (isSquare_iff_exists_sq _).mpr
      refine ⟨(w - 2 * u * e) / (2 * z), ?_⟩
      field_simp
      linear_combination 4 * (2 * u ^ 2 - t + u * e) * hz +
        -4 * t ^ 2 * hs - 4 * u ^ 2 * he2
    exact ⟨hv r (Or.inl rfl), by simpa only [mul_neg, sub_eq_add_neg] using hv (-r) (Or.inr rfl)⟩

theorem disc_criterion {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (u a b s : K)
    (hu : u ≠ 0) (hu1 : u ≠ 1) (hum : u ≠ -1)
    (hs : s ^ 2 = 1 - u ^ 2)
    (hd : quadraticChar K (a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2) = 1) :
    (∀ r : K, r ^ 2 = a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 →
      quadraticChar K (2 * u ^ 2 - a * b + u * r) = -1) ↔
      quadraticChar K (-4 * u ^ 2 + 2 * a * b + 2 * a * b * s) = 1 := by
  have hs0 : s ≠ 0 := by
    intro h
    have hu2 : u ^ 2 = 1 := by rw [h] at hs; linear_combination hs
    exact (sq_eq_one_iff.mp hu2).elim hu1 hum
  have hd0 : a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 ≠ 0 := by
    intro h
    simp [h] at hd
  have hds := (quadraticChar_one_iff_isSquare hd0).mp hd
  obtain ⟨r, hr⟩ := hds.exists_sq
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr; exact hd0 hr
  have hr' : r ^ 2 = (a * b) ^ 2 - 4 * (a * b) + 4 * u ^ 2 := by rw [← hr]; ring
  have he : -4 * u ^ 2 + 2 * a * b + 2 * a * b * s =
      2 * (a * b) * (1 + s) - 4 * u ^ 2 := by ring
  rw [he]
  constructor
  · intro h
    apply (char_algebra_criterion hm (char_two_ne_zero hm) u s (a * b) r hu hs0 hr0 hs hr').mp
    refine ⟨h r hr.symm, ?_⟩
    simpa only [mul_neg, sub_eq_add_neg] using
      (h (-r) (by simpa only [neg_sq] using hr.symm))
  · intro h r' hr'
    have hr0' : r' ≠ 0 := by intro hz; exact hd0 (by simpa [hz] using hr'.symm)
    have he' : r' ^ 2 = (a * b) ^ 2 - 4 * (a * b) + 4 * u ^ 2 := by rw [hr']; ring
    exact ((char_algebra_criterion hm (char_two_ne_zero hm) u s (a * b) r'
      hu hs0 hr0' hs he').mpr h).1

theorem derivative_cases {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) (u a b x : K)
    (hx : x ≠ 0) (hy : x + a ≠ 0) :
    genNessHelleseth u (x + a) - genNessHelleseth u x = b ↔
      isDesiredCase1 u a b x ∨ isDesiredCase2 u a b x ∨
      isDesiredCase3 u a b x ∨ isDesiredCase4 u a b x := by
  have he : genNessHelleseth u (x + a) - genNessHelleseth u x = b ↔
      b * x ^ 2 + (a * b - u * ((quadraticChar K (x + a) : K) -
        (quadraticChar K x : K))) * x + a * (u * (quadraticChar K x : K) + 1) = 0 := by
    rw [nh_frac hq u hy, nh_frac hq u hx]
    constructor <;> intro h <;> field_simp at h ⊢ <;> linear_combination -h
  rw [he]
  rcases quadraticChar_dichotomy hy with h1 | h1 <;>
    rcases quadraticChar_dichotomy hx with h0 | h0 <;>
    simp only [isDesiredCase1, isDesiredCase2, isDesiredCase3, isDesiredCase4,
      char_bridge, h0, h1, Int.cast_one, Int.cast_neg, and_true,
      and_false, or_false, false_or,
      show ¬ (1 : ℤ) = -1 by omega, show ¬ (-1 : ℤ) = 1 by omega] <;>
    dsimp [redEqCase1, redEqCase2, redEqCase3, redEqCase4] <;>
    ring_nf

theorem nh_zero {K : Type} [Field K] [Fintype K]
    (h7 : 7 ≤ Fintype.card K) (u : K) : genNessHelleseth u 0 = 0 := by
  have hd : (Fintype.card K - 1) / 2 - 1 ≠ 0 := by omega
  have he : Fintype.card K - 2 ≠ 0 := by omega
  simp [genNessHelleseth, hd, he]

theorem full_count {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) (h7 : 7 ≤ Fintype.card K)
    (u a b : K) (ha : a ≠ 0) :
    diffCount (genNessHelleseth u) a b =
      (if b = genNessHelleseth u a then 1 else 0) +
      (if b = -genNessHelleseth u (-a) then 1 else 0) +
      desiredCountCase1 u a b + desiredCountCase2 u a b +
      desiredCountCase3 u a b + desiredCountCase4 u a b := by
  classical
  have hpoint (x : K) :
      (if genNessHelleseth u (x + a) - genNessHelleseth u x = b then 1 else 0) =
      (if x = 0 then (if b = genNessHelleseth u a then 1 else 0) else 0) +
      (if x = -a then (if b = -genNessHelleseth u (-a) then 1 else 0) else 0) +
      (if isDesiredCase1 u a b x then 1 else 0) +
      (if isDesiredCase2 u a b x then 1 else 0) +
      (if isDesiredCase3 u a b x then 1 else 0) +
      (if isDesiredCase4 u a b x then 1 else 0) := by
    by_cases hx : x = 0
    · subst x
      simp [nh_zero h7, ha, eq_comm, isDesiredCase1, isDesiredCase2,
        isDesiredCase3, isDesiredCase4, char_bridge]
    by_cases hy : x = -a
    · subst x
      simp [nh_zero h7, ha, eq_comm, isDesiredCase1, isDesiredCase2,
        isDesiredCase3, isDesiredCase4, char_bridge]
    have hya : x + a ≠ 0 := by simpa only [ne_eq, add_eq_zero_iff_eq_neg] using hy
    rw [derivative_cases hq u a b x hx hya]
    rcases quadraticChar_dichotomy hya with h1 | h1 <;>
      rcases quadraticChar_dichotomy hx with h0 | h0 <;>
      simp [hx, hy, isDesiredCase1, isDesiredCase2, isDesiredCase3,
        isDesiredCase4, char_bridge, h0, h1]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset K)) rfl (fun x _ => hpoint x)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  simpa only [diffCount, desiredCountCase1, desiredCountCase2,
    desiredCountCase3, desiredCountCase4, Finset.card_filter] using hsum

theorem count_zero {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) (h7 : 7 ≤ Fintype.card K)
    (hm : quadraticChar K (-1) = -1) (u a : K) (hu : u ≠ 0)
    (hu1 : u ≠ 1) (hum : u ≠ -1) (ha : a ≠ 0)
    (hc : quadraticChar K (1 - u ^ 2) = 1) :
    diffCount (genNessHelleseth u) a 0 = 0 := by
  classical
  have h2 := char_two_ne_zero hm
  have hup : u + 1 ≠ 0 := by intro h; apply hum; linear_combination h
  have hmi : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hbound (z : K) (hz : z ≠ 0) : genNessHelleseth u z ≠ 0 := by
    rw [nh_frac hq u hz]
    apply div_ne_zero _ hz
    rcases quadraticChar_dichotomy hz with h | h <;>
      simp only [h, Int.cast_one, Int.cast_neg] <;>
      intro he
    · exact hup (by linear_combination he)
    · exact hu1 (by linear_combination -he)
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have he := (Finset.mem_filter.mp hx).2
  by_cases hx0 : x = 0
  · rw [hx0, zero_add, nh_zero h7, sub_zero] at he
    exact hbound a ha he
  by_cases hxa : x = -a
  · rw [hxa, neg_add_cancel, nh_zero h7, zero_sub, neg_eq_zero] at he
    exact hbound (-a) (neg_ne_zero.mpr ha) he
  have hya : x + a ≠ 0 := by simpa only [ne_eq, add_eq_zero_iff_eq_neg] using hxa
  rcases (derivative_cases hq u a 0 x hx0 hya).mp he with h | h | h | h
  · have he := h.1
    simp only [redEqCase1, zero_mul, zero_add] at he
    exact mul_ne_zero ha hup he
  · have he := h.1
    dsimp [redEqCase2] at he
    have hp : (2 * u) ^ 2 * (x * (x + a)) = a ^ 2 * (1 - u ^ 2) := by
      linear_combination -(2 * u * x + a * (u + 1)) * he
    have ht := congrArg (quadraticChar K) hp
    have h1 := h.2.1
    have h0 := h.2.2
    rw [char_bridge] at h1 h0
    simp only [map_mul, quadraticChar_sq_one' (mul_ne_zero h2 hu),
      quadraticChar_sq_one' ha, h1, h0, hc] at ht
    norm_num at ht
  · have he := h.1
    dsimp [redEqCase3] at he
    have hp : (2 * u) ^ 2 * (x * (x + a)) = a ^ 2 * (1 - u ^ 2) := by
      linear_combination (2 * u * x + a * (u - 1)) * he
    have ht := congrArg (quadraticChar K) hp
    have h1 := h.2.1
    have h0 := h.2.2
    rw [char_bridge] at h1 h0
    simp only [map_mul, quadraticChar_sq_one' (mul_ne_zero h2 hu),
      quadraticChar_sq_one' ha, h1, h0, hc] at ht
    norm_num at ht
  · have he := h.1
    simp only [redEqCase4, zero_mul, zero_add, zero_sub, neg_eq_zero] at he
    exact mul_ne_zero ha hmi he

theorem boundary_count {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) (hm : quadraticChar K (-1) = -1)
    (u a b : K) (hu : u ≠ 0) (ha : a ≠ 0) :
    (if b = genNessHelleseth u a then 1 else 0) +
      (if b = -genNessHelleseth u (-a) then 1 else 0) =
      (if b = a⁻¹ * (1 + u) ∨ b = a⁻¹ * (1 - u) then 1 else 0 : ℕ) := by
  have h2 := char_two_ne_zero hm
  have hne : a⁻¹ * (1 + u) ≠ a⁻¹ * (1 - u) := by
    intro h
    have he : (2 : K) * u = 0 := by
      have hh := congrArg (fun z : K => a * z) h
      field_simp at hh
      linear_combination hh
    exact mul_ne_zero h2 hu he
  rw [nh_frac hq u ha, nh_frac hq u (neg_ne_zero.mpr ha), char_neg hm]
  rcases quadraticChar_dichotomy ha with hc | hc
  · simp only [hc, Int.cast_one, Int.cast_neg, mul_one]
    have hA : (u + 1) / a = a⁻¹ * (1 + u) := by ring
    have hB : -((u * -1 + 1) / -a) = a⁻¹ * (1 - u) := by ring
    rw [hA, hB]
    by_cases h : b = a⁻¹ * (1 + u)
    · have hn : b ≠ a⁻¹ * (1 - u) := h ▸ hne
      rw [ite_eq_left h, ite_eq_right hn, ite_eq_left (Or.inl h)]
    · by_cases hn : b = a⁻¹ * (1 - u)
      · rw [ite_eq_right h, ite_eq_left hn, ite_eq_left (Or.inr hn)]
      · rw [ite_eq_right h, ite_eq_right hn, ite_eq_right (not_or.mpr ⟨h, hn⟩)]
  · simp only [hc, Int.cast_one, Int.cast_neg, neg_neg, mul_one]
    have hA : (u * -1 + 1) / a = a⁻¹ * (1 - u) := by ring
    have hB : -((u + 1) / -a) = a⁻¹ * (1 + u) := by ring
    rw [hA, hB]
    by_cases h : b = a⁻¹ * (1 + u)
    · have hn : b ≠ a⁻¹ * (1 - u) := h ▸ hne
      rw [ite_eq_right hn, ite_eq_left h, ite_eq_left (Or.inl h)]
    · by_cases hn : b = a⁻¹ * (1 - u)
      · rw [ite_eq_left hn, ite_eq_right h, ite_eq_left (Or.inr hn)]
      · rw [ite_eq_right hn, ite_eq_right h, ite_eq_right (not_or.mpr ⟨h, hn⟩)]

theorem ratio_facts {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (u a b : K)
    (hu1 : u ≠ 1) (hum : u ≠ -1) (ha : a ≠ 0) (hb : b ≠ 0)
    (_hu : quadraticChar K (u + 1) ≠ quadraticChar K (u - 1))
    (hc : quadraticChar K (1 - u ^ 2) = 1) :
    (quadraticChar K (a * (u + 1) / b) = 1 ∨
      quadraticChar K (a * (u + 1) / b) = -1) ∧
    (quadraticChar K (a * (u - 1) / b) = 1 ↔
      quadraticChar K (a * (u + 1) / b) = -1) ∧
    ((b = a⁻¹ * (1 + u) ∨ b = a⁻¹ * (1 - u)) →
      quadraticChar K (a * (u + 1) / b) = 1) ∧
    (a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 = 0 →
      quadraticChar K (a * (u + 1) / b) = 1) := by
  have hup : u + 1 ≠ 0 := by intro h; apply hum; linear_combination h
  have humi : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hsign := quadraticChar_dichotomy (div_ne_zero (mul_ne_zero ha hup) hb)
  have hprod : quadraticChar K (a * (u + 1) / b) *
      quadraticChar K (a * (u - 1) / b) = -1 := by
    rw [← map_mul]
    have he : a * (u + 1) / b * (a * (u - 1) / b) =
        -((a / b) ^ 2 * (1 - u ^ 2)) := by ring
    rw [he, char_neg hm, map_mul, quadraticChar_sq_one' (div_ne_zero ha hb), hc]
    norm_num
  refine ⟨hsign, ?_, ?_, ?_⟩
  · rcases hsign with h | h <;> rw [h] at hprod ⊢ <;> omega
  · intro hbound
    have hscale : quadraticChar K (a * (u + 1) / b) = quadraticChar K (a * b * (u + 1)) := by
      have he : b ^ 2 * (a * (u + 1) / b) = a * b * (u + 1) := by field_simp
      have hh := congrArg (quadraticChar K) he
      simpa only [map_mul, quadraticChar_sq_one' hb, one_mul] using hh
    rw [hscale]
    rcases hbound with h | h
    · have he : a * b * (u + 1) = (u + 1) ^ 2 := by rw [h]; field_simp; ring
      rw [he, quadraticChar_sq_one' hup]
    · have he : a * b * (u + 1) = 1 - u ^ 2 := by rw [h]; field_simp; ring
      rw [he, hc]
  · intro hd
    apply (quadraticChar_one_iff_isSquare (div_ne_zero (mul_ne_zero ha hup) hb)).mpr
    refine ⟨(a * b + 2 * u) / (2 * b), ?_⟩
    have h2 := char_two_ne_zero hm
    rw [← pow_two]
    field_simp
    linear_combination -hd

set_option maxHeartbeats 800000 in
theorem nonzero_counts {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 3) (h7 : 7 ≤ Fintype.card K)
    (hm : quadraticChar K (-1) = -1) (u a b s : K)
    (hu : u ≠ 0) (hu1 : u ≠ 1) (hum : u ≠ -1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hU : quadraticChar K (u + 1) ≠ quadraticChar K (u - 1))
    (hs : s ^ 2 = 1 - u ^ 2) :
    diffCount (genNessHelleseth u) a b ≤ 4 ∧
    (diffCount (genNessHelleseth u) a b = 4 ↔
      quadraticChar K (a * (u + 1) / b) = -1 ∧
      quadraticChar K (a ^ 2 * b ^ 2 - 4 * (u + 1) * a * b) = 1 ∧
      quadraticChar K (a ^ 2 * b ^ 2 + 4 * (u - 1) * a * b) = 1 ∧
      quadraticChar K (4 * u ^ 2 + a ^ 2 * b ^ 2 - 4 * a * b) = 1 ∧
      quadraticChar K (-4 * u ^ 2 + 2 * a * b + 2 * a * b * s) = 1) ∧
    (diffCount (genNessHelleseth u) a b = 3 ↔
      ((b = a⁻¹ * (1 + u) ∨ b = a⁻¹ * (1 - u)) ∧
        quadraticChar K (4 * u ^ 2 + a ^ 2 * b ^ 2 - 4 * a * b) = 1 ∧
        quadraticChar K (-4 * u ^ 2 + 2 * a * b + 2 * a * b * s) = 1) ∨
      (quadraticChar K (a * (u + 1) / b) = -1 ∧
        quadraticChar K (a ^ 2 * b ^ 2 - 4 * (u + 1) * a * b) = 1 ∧
        quadraticChar K (a ^ 2 * b ^ 2 + 4 * (u - 1) * a * b) ≠ 1 ∧
        quadraticChar K (4 * u ^ 2 + a ^ 2 * b ^ 2 - 4 * a * b) = 1 ∧
        quadraticChar K (-4 * u ^ 2 + 2 * a * b + 2 * a * b * s) = 1) ∨
      (quadraticChar K (a * (u + 1) / b) = -1 ∧
        quadraticChar K (a ^ 2 * b ^ 2 - 4 * (u + 1) * a * b) ≠ 1 ∧
        quadraticChar K (a ^ 2 * b ^ 2 + 4 * (u - 1) * a * b) = 1 ∧
        quadraticChar K (4 * u ^ 2 + a ^ 2 * b ^ 2 - 4 * a * b) = 1 ∧
        quadraticChar K (-4 * u ^ 2 + 2 * a * b + 2 * a * b * s) = 1)) := by
  classical
  have hc := u0_square hm u hU hu1 hum
  obtain ⟨hcsign, hcratio, hboundary, hdisc0⟩ := ratio_facts hm u a b hu1 hum ha hb hU hc
  have hfull := full_count hq h7 u a b ha
  rw [boundary_count hq hm u a b hu ha] at hfull
  obtain ⟨hfirst, hfourth⟩ := same_counts hm u a b hb
  simp only [hcratio] at hfourth
  have hmixed := mixed_count hm u a b ha hb hc
  let M := desiredCountCase2 u a b + desiredCountCase3 u a b
  have hMle : M ≤ 2 := by
    dsimp [M]
    rw [hmixed]
    split_ifs <;> omega
  have hM2 : M = 2 ↔
      quadraticChar K (a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2) = 1 ∧
      quadraticChar K (-4 * u ^ 2 + 2 * a * b + 2 * a * b * s) = 1 := by
    dsimp [M]
    rw [hmixed]
    by_cases hd : quadraticChar K (a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2) = 1
    · simp only [disc_criterion hm u a b s hu hu1 hum hs hd]
      split_ifs <;> simp_all
    · simp only [hd, false_and, ite_false]
      split_ifs <;> norm_num
  have hM1 : M = 1 → quadraticChar K (a * (u + 1) / b) = 1 := by
    intro h
    have he : a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 = 0 := by
      dsimp [M] at h
      rw [hmixed] at h
      split_ifs at h with hA hB <;> first | omega | exact hB.1
    exact hdisc0 he
  have hdisceq : 4 * u ^ 2 + a ^ 2 * b ^ 2 - 4 * a * b =
      a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 := by ring
  simp only [hdisceq, ← hM2]
  have htotal : diffCount (genNessHelleseth u) a b =
      (if b = a⁻¹ * (1 + u) ∨ b = a⁻¹ * (1 - u) then 1 else 0) +
      (if quadraticChar K (a ^ 2 * b ^ 2 - 4 * (u + 1) * a * b) = 1 ∧
        quadraticChar K (a * (u + 1) / b) = -1 then 1 else 0) +
      (if quadraticChar K (a ^ 2 * b ^ 2 + 4 * (u - 1) * a * b) = 1 ∧
        quadraticChar K (a * (u + 1) / b) = -1 then 1 else 0) + M := by
    rw [hfirst, hfourth] at hfull
    dsimp [M]
    omega
  have hBC : ¬ ((b = a⁻¹ * (1 + u) ∨ b = a⁻¹ * (1 - u)) ∧
      quadraticChar K (a * (u + 1) / b) = -1) := by
    rintro ⟨hB, hC⟩
    have := hboundary hB
    omega
  have hMC : ¬ (M = 1 ∧ quadraticChar K (a * (u + 1) / b) = -1) := by
    rintro ⟨hM, hC⟩
    have := hM1 hM
    omega
  clear hM2 hmixed hfull hfirst hfourth hM1 hboundary hdisc0 hcsign hcratio
  by_cases hB : b = a⁻¹ * (1 + u) ∨ b = a⁻¹ * (1 - u) <;>
    by_cases hC : quadraticChar K (a * (u + 1) / b) = -1 <;>
    by_cases hI : quadraticChar K (a ^ 2 * b ^ 2 - 4 * (u + 1) * a * b) = 1 <;>
    by_cases hIV : quadraticChar K (a ^ 2 * b ^ 2 + 4 * (u - 1) * a * b) = 1 <;>
    simp only [hB, hC, hI, hIV, true_and, and_true, false_and,
      and_false, or_false, false_or, ite_true, ite_false,
      ne_eq, not_true_eq_false, not_false_eq_true] at hBC hMC htotal ⊢ <;>
    (clear * - htotal hMle hMC
     constructor
     · omega
     · constructor <;> constructor <;> intro h <;> first | exact h.elim | omega)

theorem solution : Audit.A1633.claim_14 := by
  classical
  intro K _ _ p n hp hn hcard hmod hsize u hU hu hu1 hum
  have hq : Fintype.card K % 4 = 3 := by omega
  have h7 : 7 ≤ Fintype.card K := by omega
  have hm : quadraticChar K (-1) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    rw [FiniteField.isSquare_neg_one_iff, hq]
    simp
  have hU' : quadraticChar K (u + 1) ≠ quadraticChar K (u - 1) := by
    simpa only [setU0, Finset.mem_filter, Finset.mem_univ, true_and, char_bridge] using hU
  have hc := u0_square hm u hU' hu1 hum
  have hcz : 1 - u ^ 2 ≠ 0 := by intro h; simp [h] at hc
  obtain ⟨s₀, hs₀⟩ := ((quadraticChar_one_iff_isSquare hcz).mp hc).exists_sq
  constructor
  · unfold diffUniformity
    apply Finset.sup_le
    intro ab hab
    have ha : ab.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hab).1).2
    by_cases hb : ab.2 = 0
    · rw [hb, count_zero hq h7 hm u ab.1 hu hu1 hum ha hc]
      omega
    · exact (nonzero_counts hq h7 hm u ab.1 ab.2 s₀ hu hu1 hum ha hb hU' hs₀.symm).1
  · intro a b ha s hs
    simp only [char_bridge]
    by_cases hb : b = 0
    · subst b
      have hup : 1 + u ≠ 0 := by intro h; apply hum; linear_combination h
      have hmi : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
      have hb1 : (0 : K) ≠ a⁻¹ * (1 + u) := Ne.symm (mul_ne_zero (inv_ne_zero ha) hup)
      have hb2 : (0 : K) ≠ a⁻¹ * (1 - u) := Ne.symm (mul_ne_zero (inv_ne_zero ha) hmi)
      simp [count_zero hq h7 hm u a hu hu1 hum ha hc, hb1, hb2]
    · obtain ⟨hle, hfour, hthree⟩ := nonzero_counts hq h7 hm u a b s hu hu1 hum ha hb hU' hs
      constructor
      · simpa only [ne_eq, hb, not_false_eq_true, true_and] using hfour
      · simpa only [ne_eq, hb, not_false_eq_true, true_and] using hthree

end Sub.S2094
