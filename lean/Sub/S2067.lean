import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S2067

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
theorem char_two_ne_zero {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) : (2 : K) ≠ 0 := by
  intro h
  have he : (-1 : K) = 1 := by linear_combination -h
  have : (-1 : ℤ) = 1 := by simpa [he] using hm.symm
  norm_num at this

open Classical in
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

open Classical in
theorem combined_count {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (u a b : K) :
    Audit.A1633.desiredCountCase2 u a b + Audit.A1633.desiredCountCase3 u a b =
      (Finset.univ.filter (fun x : K => Audit.A1633.redEqCase2 u a b x ∧
        quadraticChar K (x * (x + a)) = -1)).card := by
  classical
  let S := Finset.univ.filter (fun x : K => Audit.A1633.redEqCase2 u a b x ∧
    quadraticChar K (x + a) = 1 ∧ quadraticChar K x = -1)
  let T := Finset.univ.filter (fun x : K => Audit.A1633.redEqCase2 u a b x ∧
    quadraticChar K (x + a) = -1 ∧ quadraticChar K x = 1)
  have hS : Audit.A1633.desiredCountCase2 u a b = S.card := by
    simp only [Audit.A1633.desiredCountCase2, Audit.A1633.isDesiredCase2,
      char_bridge, S]
  have hT : Audit.A1633.desiredCountCase3 u a b = T.card := by
    unfold Audit.A1633.desiredCountCase3
    apply Finset.card_bij (fun x _ => -(x + a))
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Audit.A1633.isDesiredCase3, char_bridge] at hx
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · dsimp [Audit.A1633.redEqCase2, Audit.A1633.redEqCase3] at *
        linear_combination hx.1
      · have he : -(x + a) + a = -x := by ring
        rw [he, char_neg hm, hx.2.2]
      · rw [char_neg hm, hx.2.1]
        norm_num
    · intro x hx y hy he
      linear_combination -he
    · intro y hy
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨-(y + a), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Audit.A1633.isDesiredCase3, char_bridge]
        refine ⟨?_, ?_, ?_⟩
        · dsimp [Audit.A1633.redEqCase2, Audit.A1633.redEqCase3] at *
          linear_combination hy.1
        · have he : -(y + a) + a = -y := by ring
          rw [he, char_neg hm, hy.2.2]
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

open Classical in
theorem count_via_disc {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (u a b : K) (hb : b ≠ 0) :
    Audit.A1633.desiredCountCase2 u a b + Audit.A1633.desiredCountCase3 u a b =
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
    dsimp [Audit.A1633.redEqCase2] at he
    refine ⟨?_, ?_⟩
    · linear_combination 4 * b * he
    · have ht : 2 * u ^ 2 - a * b + u * (2 * b * x + a * b - 2 * u) =
          b ^ 2 * (x * (x + a)) := by linear_combination -b * he
      rw [ht, map_mul, hb2, one_mul, hx.2]
  · intro x hx y hy he
    apply (mul_left_cancel₀ (mul_ne_zero h2 hb))
    linear_combination he
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    let x : K := (r - a * b + 2 * u) / (2 * b)
    have he : Audit.A1633.redEqCase2 u a b x := by
      dsimp [Audit.A1633.redEqCase2, x]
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
      dsimp [Audit.A1633.redEqCase2] at he
      linear_combination -b * he
    simpa only [ht, map_mul, hb2, one_mul] using hr.2

open Classical in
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
    · have hall : ¬ ∀ r : K, r ^ 2 = 0 → P r := by
        intro h
        exact hp (h 0 (by simp))
      simp [pow_eq_zero_iff, hp]
  · by_cases hs : IsSquare d
    · obtain ⟨r, hr⟩ := hs
      have hr2 : r ^ 2 = d := by rw [pow_two]; exact hr.symm
      have hr0 : r ≠ 0 := by intro h; simp [h] at hr2; exact hd hr2.symm
      have hc : quadraticChar K d = 1 :=
        (quadraticChar_one_iff_isSquare hd).mpr ⟨r, hr⟩
      have hne : r ≠ -r := by
        intro h
        apply (mul_ne_zero h2 hr0)
        linear_combination h
      have hroots : ∀ s : K, s ^ 2 = d ↔ s = r ∨ s = -r := by
        intro s
        rw [← hr2, sq_eq_sq_iff_eq_or_eq_neg]
      by_cases hp : P r
      · have hall : ∀ s : K, s ^ 2 = d → P s := by
          intro s hs
          exact (hP r s hr2 hs).mp hp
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
    · have hc : quadraticChar K d ≠ 1 := by
        intro h
        exact hs ((quadraticChar_one_iff_isSquare hd).mp h)
      simp only [hc, hd, false_and, ite_false]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact hs ⟨r, by simpa [pow_two] using hr.1.symm⟩

open Classical in
theorem u0_count {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (u a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : quadraticChar K (u + 1) ≠ quadraticChar K (u - 1))
    (hu1 : u ≠ 1) (hum : u ≠ -1) :
    Audit.A1633.desiredCountCase2 u a b + Audit.A1633.desiredCountCase3 u a b =
      if quadraticChar K (a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2) = 1 ∧
          ∀ r : K, r ^ 2 = a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 →
            quadraticChar K (2 * u ^ 2 - a * b + u * r) = -1 then 2
      else if quadraticChar K (a * (u + 1) / b) = 1 ∧
          a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 = 0 ∧
          ∀ r : K, r ^ 2 = a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 →
            quadraticChar K (2 * u ^ 2 - a * b + u * r) = -1 then 1 else 0 := by
  classical
  have h2 := char_two_ne_zero hm
  have hup : u + 1 ≠ 0 := by intro h; apply hum; linear_combination h
  have humi : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hc : quadraticChar K (1 - u ^ 2) = 1 := by
    have he : 1 - u ^ 2 = -((u + 1) * (u - 1)) := by ring
    rw [he, char_neg hm, map_mul]
    rcases quadraticChar_dichotomy hup with hp | hp <;>
      rcases quadraticChar_dichotomy humi with hn | hn <;> simp_all
  have hP : ∀ r s : K,
      r ^ 2 = a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 →
      s ^ 2 = a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 →
      (quadraticChar K (2 * u ^ 2 - a * b + u * r) = -1 ↔
       quadraticChar K (2 * u ^ 2 - a * b + u * s) = -1) := by
    intro r s hr hs
    have he : s ^ 2 = r ^ 2 := hs.trans hr.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
    · rw [he]
    · rw [he]
      have ht : (2 * u ^ 2 - a * b + u * r) *
          (2 * u ^ 2 - a * b + u * -r) = (a * b) ^ 2 * (1 - u ^ 2) := by
        linear_combination -u ^ 2 * hr
      have htchar : quadraticChar K (2 * u ^ 2 - a * b + u * r) *
          quadraticChar K (2 * u ^ 2 - a * b + u * -r) = 1 := by
        rw [← map_mul, ht, map_mul, quadraticChar_sq_one' (mul_ne_zero ha hb), hc]
        norm_num
      constructor <;> intro h <;> rw [h] at htchar <;> linarith
  have hd0 : a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 = 0 →
      quadraticChar K (a * (u + 1) / b) = 1 := by
    intro hd
    apply (quadraticChar_one_iff_isSquare (div_ne_zero (mul_ne_zero ha hup) hb)).mpr
    refine ⟨(a * b + 2 * u) / (2 * b), ?_⟩
    rw [← pow_two]
    field_simp
    linear_combination -hd
  rw [count_via_disc hm u a b hb]
  have he : (a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 = 0 ∧
      ∀ r : K, r ^ 2 = a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 →
        quadraticChar K (2 * u ^ 2 - a * b + u * r) = -1) ↔
      (quadraticChar K (a * (u + 1) / b) = 1 ∧
       a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 = 0 ∧
       ∀ r : K, r ^ 2 = a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 →
        quadraticChar K (2 * u ^ 2 - a * b + u * r) = -1) := by
    exact ⟨fun h => ⟨hd0 h.1, h⟩, fun h => h.2⟩
  have hcount := filtered_square_roots h2
    (a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2)
    (fun r : K => quadraticChar K (2 * u ^ 2 - a * b + u * r) = -1) hP
  simp only [← he] at hcount ⊢
  convert hcount using 1
  · apply congrArg Finset.card
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · split_ifs <;> rfl

open Classical in
theorem single_choice_count {K : Type} [Field K] [Fintype K]
    (E : K → Prop) (G : K → Prop) (e z : K)
    (hE : ∀ x : K, E x ↔ x = e ∨ x = z) (he : ¬ G e) :
    (Finset.univ.filter (fun x : K => E x ∧ G x)).card =
      if G z then 1 else 0 := by
  classical
  by_cases hz : G z
  · rw [ite_eq_left hz]
    have hset : Finset.univ.filter (fun x : K => E x ∧ G x) = {z} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hE]
      constructor
      · rintro ⟨hx, hg⟩
        rcases hx with rfl | rfl
        · exact (he hg).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hz⟩
    rw [hset, Finset.card_singleton]
  · rw [ite_eq_right hz]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hE] at hx
    rcases hx.1 with rfl | rfl
    · exact he hx.2
    · exact hz hx.2

open Classical in
theorem special_count_A {K : Type} [Field K] [Fintype K]
    (a b : K) (hb : b ≠ 0) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (Finset.univ.filter (fun x : K =>
      b * x ^ 2 + (a * b - 2) * x = 0 ∧
      quadraticChar K (x + a) = s ∧ quadraticChar K x = -s)).card =
      if quadraticChar K (4 - 2 * a * b) = -1 ∧ quadraticChar K (2 * b) = s
      then 1 else 0 := by
  classical
  let z : K := 2 / b - a
  have hE : ∀ x : K, b * x ^ 2 + (a * b - 2) * x = 0 ↔ x = 0 ∨ x = z := by
    intro x
    have he : b * x ^ 2 + (a * b - 2) * x = x * (b * x + a * b - 2) := by ring
    rw [he, mul_eq_zero]
    have heq : b * x + a * b - 2 = 0 ↔ x = z := by
      dsimp [z]
      constructor <;> intro h
      · apply (mul_left_cancel₀ hb)
        field_simp
        linear_combination h
      · rw [h]
        field_simp
        ring
    rw [heq]
  have he : ¬ (quadraticChar K ((0 : K) + a) = s ∧ quadraticChar K 0 = -s) := by
    rcases hs with rfl | rfl <;> simp
  have hcount := single_choice_count (fun x : K => b * x ^ 2 + (a * b - 2) * x = 0)
    (fun x : K => quadraticChar K (x + a) = s ∧ quadraticChar K x = -s) 0 z hE he
  have hy : quadraticChar K (z + a) = quadraticChar K (2 * b) := by
    have hid : b ^ 2 * (z + a) = 2 * b := by
      dsimp [z]
      field_simp
      ring
    have h := congrArg (quadraticChar K) hid
    simpa only [map_mul, quadraticChar_sq_one' hb, one_mul] using h
  have hp : quadraticChar K (z * (z + a)) = quadraticChar K (4 - 2 * a * b) := by
    have hid : b ^ 2 * (z * (z + a)) = 4 - 2 * a * b := by
      dsimp [z]
      field_simp
      ring
    have h := congrArg (quadraticChar K) hid
    simpa only [map_mul, quadraticChar_sq_one' hb, one_mul] using h
  have hiff : (quadraticChar K (z + a) = s ∧ quadraticChar K z = -s) ↔
      quadraticChar K (4 - 2 * a * b) = -1 ∧ quadraticChar K (2 * b) = s := by
    rw [← hp, char_opposite, ← hy]
    rcases hs with rfl | rfl <;> omega
  simp only [hiff] at hcount
  convert hcount using 1
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
theorem special_count_B {K : Type} [Field K] [Fintype K]
    (hm : quadraticChar K (-1) = -1) (a b : K) (hb : b ≠ 0)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (Finset.univ.filter (fun x : K =>
      b * x ^ 2 + (a * b + 2) * x + 2 * a = 0 ∧
      quadraticChar K (x + a) = s ∧ quadraticChar K x = -s)).card =
      if quadraticChar K (4 - 2 * a * b) = -1 ∧ quadraticChar K (2 * b) = s
      then 1 else 0 := by
  classical
  let z : K := -(2 / b)
  have hE : ∀ x : K, b * x ^ 2 + (a * b + 2) * x + 2 * a = 0 ↔
      x = -a ∨ x = z := by
    intro x
    have he : b * x ^ 2 + (a * b + 2) * x + 2 * a = (x + a) * (b * x + 2) := by ring
    rw [he, mul_eq_zero]
    have heq : b * x + 2 = 0 ↔ x = z := by
      dsimp [z]
      constructor <;> intro h
      · apply (mul_left_cancel₀ hb)
        field_simp
        linear_combination h
      · rw [h]
        field_simp
        ring
    have hea : x + a = 0 ↔ x = -a := by constructor <;> intro h <;> linear_combination h
    rw [heq, hea]
  have he : ¬ (quadraticChar K (-a + a) = s ∧ quadraticChar K (-a) = -s) := by
    rcases hs with rfl | rfl <;> simp
  have hcount := single_choice_count (fun x : K => b * x ^ 2 + (a * b + 2) * x + 2 * a = 0)
    (fun x : K => quadraticChar K (x + a) = s ∧ quadraticChar K x = -s) (-a) z hE he
  have hx : quadraticChar K z = -quadraticChar K (2 * b) := by
    have hid : b ^ 2 * z = -(2 * b) := by dsimp [z]; field_simp
    have h := congrArg (quadraticChar K) hid
    simpa only [map_mul, quadraticChar_sq_one' hb, one_mul, char_neg hm] using h
  have hp : quadraticChar K (z * (z + a)) = quadraticChar K (4 - 2 * a * b) := by
    have hid : b ^ 2 * (z * (z + a)) = 4 - 2 * a * b := by
      dsimp [z]
      field_simp
      ring
    have h := congrArg (quadraticChar K) hid
    simpa only [map_mul, quadraticChar_sq_one' hb, one_mul] using h
  have hiff : (quadraticChar K (z + a) = s ∧ quadraticChar K z = -s) ↔
      quadraticChar K (4 - 2 * a * b) = -1 ∧ quadraticChar K (2 * b) = s := by
    rw [← hp, char_opposite]
    rcases hs with rfl | rfl <;> simp only [hx] <;> omega
  simp only [hiff] at hcount
  convert hcount using 1
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
theorem solution : Audit.A1633.claim_11 := by
  classical
  intro K _ _ p n hp hn hcard hmod hsize u a b ha hb
  have hm : quadraticChar K (-1) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    rw [FiniteField.isSquare_neg_one_iff, hcard, hmod]
    simp
  constructor
  · intro hu hu1 hum
    simp only [Audit.A1633.setU0, Finset.mem_filter, Finset.mem_univ,
      true_and, char_bridge] at hu
    simpa only [char_bridge] using u0_count hm u a b ha hb hu hu1 hum
  · intro hu
    have hA1 := special_count_A a b hb 1 (Or.inl rfl)
    have hAm := special_count_A a b hb (-1) (Or.inr rfl)
    have hB1 := special_count_B hm a b hb 1 (Or.inl rfl)
    have hBm := special_count_B hm a b hb (-1) (Or.inr rfl)
    rcases hu with rfl | rfl
    · constructor
      · simpa only [Audit.A1633.desiredCountCase2, Audit.A1633.isDesiredCase2,
          Audit.A1633.redEqCase2, char_bridge, mul_one, sub_self,
          mul_zero, sub_zero, neg_one_mul] using hA1
      · simpa only [Audit.A1633.desiredCountCase3, Audit.A1633.isDesiredCase3,
          Audit.A1633.redEqCase3, char_bridge, mul_one, one_add_one_eq_two,
          mul_comm a 2, neg_neg] using hBm
    · constructor
      · simpa only [Audit.A1633.desiredCountCase2, Audit.A1633.isDesiredCase2,
          Audit.A1633.redEqCase2, char_bridge, mul_neg_one, sub_neg_eq_add,
          show (-1 : K) - 1 = -2 by ring, mul_neg, mul_comm a 2, mul_one] using hB1
      · simpa only [Audit.A1633.desiredCountCase3, Audit.A1633.isDesiredCase3,
          Audit.A1633.redEqCase3, char_bridge, mul_neg_one, neg_add_cancel,
          mul_zero, add_zero, neg_neg, ← sub_eq_add_neg] using hAm

end Sub.S2067
