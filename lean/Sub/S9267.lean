import Audit.A8666

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9267

open Audit.A8666 Finset
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def r40 (A B : Finset G) (x : G) : ℝ :=
  ∑ b ∈ B, if x+b ∈ A then (1:ℝ) else 0

theorem total40 (A B : Finset G) : ∑ x : G, r40 A B x = (A.card:ℝ) * B.card := by
  unfold r40
  rw [sum_comm]
  calc
    _ = ∑ _b ∈ B, (A.card : ℝ) := by
      apply sum_congr rfl
      intro b _
      have h := Equiv.sum_comp (Equiv.addRight b) (fun x => if x ∈ A then (1:ℝ) else 0)
      exact h.trans (by simp)
    _ = _ := by simp [mul_comm]

omit [Fintype G] in
theorem restricted40 (A B D : Finset G) :
    ∑ x ∈ D, r40 A B x = (((B ×ˢ D).filter (fun p => p.1+p.2 ∈ A)).card:ℝ) := by
  unfold r40
  rw [sum_comm, ← Finset.sum_boole, Finset.sum_product]
  simp only [add_comm]

theorem size40 (A : Finset G) (hs : ∀ x : G, x ≠ 0 → repCount A A x ≤ 1) :
    (A.card : ℝ) < Real.sqrt (Fintype.card G : ℝ) + 1 := by
  have total : (∑ x : G, repCount A A x) = A.card ^ 2 := by
    unfold repCount
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a ∈ A, A.card := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
        simp
      _ = _ := by simp [pow_two]
  have diag : repCount A A 0 = A.card := by
    unfold repCount
    calc
      _ = ∑ _a ∈ A, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro a ha
        simp [sub_eq_zero, ha]
      _ = _ := by simp
  have bound : A.card ^ 2 ≤ Fintype.card G + A.card := by
    rw [← total]
    calc
      _ ≤ ∑ x : G, (1 + if x = 0 then A.card else 0) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : x = 0
        · subst x
          simp [diag]
        · simpa [hx] using hs x hx
      _ = _ := by simp [Finset.sum_add_distrib]
  have h : (A.card : ℝ) ^ 2 ≤ (Fintype.card G : ℝ) + A.card := by exact_mod_cast bound
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hp := Real.sqrt_pos.2 hn
  by_contra! hle
  nlinarith [Real.sq_sqrt hn.le, mul_le_mul_of_nonneg_right hle hp.le,
    mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) A.card)]

theorem pair40 (A : Finset G) (hs : ∀ x : G, x ≠ 0 → repCount A A x ≤ 1) (b c : G) :
    (∑ x : G, (if x+b ∈ A then (1:ℝ) else 0) * (if x+c ∈ A then (1:ℝ) else 0)) ≤
      if b=c then (A.card:ℝ) else 1 := by
  let S := Finset.univ.filter (fun x : G => x + b ∈ A ∧ x + c ∈ A)
  have sumS : (∑ x : G, (if x+b ∈ A then (1:ℝ) else 0) *
      (if x+c ∈ A then (1:ℝ) else 0)) = (S.card : ℝ) := by
    calc
      _ = ∑ _x ∈ S, (1 : ℝ) := by
        unfold S
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : x + b ∈ A <;> simp [h]
      _ = _ := by simp
  rw [sumS]
  split
  · have bound : S.card ≤ A.card := by
      apply Finset.card_le_card_of_injOn (fun x : G => x + b)
      · intro x hx
        exact (Finset.mem_filter.mp hx).2.1
      · intro x _ y _ h
        exact add_right_cancel h
    exact_mod_cast bound
  · rename_i hbc
    let R := (A ×ˢ A).filter (fun p => p.1 - p.2 = b - c)
    have count : R.card = repCount A A (b - c) := by
      calc
        _ = ∑ _p ∈ R, (1 : ℕ) := by simp
        _ = _ := by
          unfold R repCount
          rw [Finset.sum_filter, Finset.sum_product]
    have inj : S.card ≤ R.card := by
      apply Finset.card_le_card_of_injOn (fun x : G => (x + b, x + c))
      · intro x hx
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr (Finset.mem_filter.mp hx).2, add_sub_add_left_eq_sub b c x⟩
      · intro x _ y _ h
        exact add_right_cancel (congrArg Prod.fst h)
    have bound : S.card ≤ 1 := inj.trans (count.le.trans (hs _ (sub_ne_zero.mpr hbc)))
    exact_mod_cast bound

theorem moment40 (A B : Finset G)
    (hs : ∀ x : G, x ≠ 0 → repCount A A x ≤ 1) :
    ∑ x : G, (r40 A B x)^2 ≤
      (B.card : ℝ) * (A.card : ℝ) + (B.card : ℝ) * ((B.card : ℝ) - 1) := by
  let f (x b : G) : ℝ := if x + b ∈ A then 1 else 0
  have row (b : G) (hb : b ∈ B) :
      (∑ c ∈ B, if b = c then (A.card : ℝ) else 1) =
        (A.card : ℝ) - 1 + B.card := by
    calc
      _ = ∑ c ∈ B, ((if b = c then (A.card : ℝ) - 1 else 0) + 1) := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases h : b = c <;> simp [h]
      _ = _ := by simp [Finset.sum_add_distrib, hb]
  calc
    _ = ∑ x : G, ∑ b ∈ B, ∑ c ∈ B, f x b * f x c := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [r40, f, pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ b ∈ B, ∑ c ∈ B, ∑ x : G, f x b * f x c := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ ≤ ∑ b ∈ B, ∑ c ∈ B, if b = c then (A.card : ℝ) else 1 := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro c _
      exact pair40 A hs b c
    _ = ∑ _b ∈ B, ((A.card : ℝ) - 1 + B.card) := Finset.sum_congr rfl row
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

theorem theta40 (s a b c δ y : ℝ) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 < b)
    (hc : 0 < c) (hδ : a = s - δ) (hlt : a < s + 1)
    (hy : y^2 ≤ c * (b * a + b * (b-1) - (a*b)^2 / s^2)) :
    ∃ θ : ℝ, |θ| < 1 + b / s^2 * max 0 δ ∧ y = θ * Real.sqrt (b*c) * Real.sqrt s := by
  let z := b / s^2 * max 0 δ
  have hz : 0 ≤ z := mul_nonneg (by positivity) (le_max_left _ _)
  have hdiff : s^2 - a^2 ≤ 2*s*max 0 δ := by
    by_cases h : a ≤ s
    · have hle : s - a ≤ max 0 δ := by
        rw [show s - a = δ by linarith]
        exact le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_left hle hs.le, sq_nonneg (s-a)]
    · have hnon := mul_nonneg (show 0 ≤ 2*s by positivity) (le_max_left (0:ℝ) δ)
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (add_nonneg ha hs.le)]
  have haux : b*b - (a*b)^2 / s^2 ≤ b*s*(2*z) := by
    calc
      _ = (b^2 / s^2) * (s^2 - a^2) := by field_simp
      _ ≤ (b^2 / s^2) * (2*s*max 0 δ) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = b*s*(2*z) := by unfold z; ring
  have hvar : b*a + b*(b-1) - (a*b)^2 / s^2 < b*s*(1+z)^2 := by
    have hstrict := mul_lt_mul_of_pos_left hlt hb
    have hextra := mul_nonneg (show 0 ≤ b*s by positivity) (sq_nonneg z)
    linarith only [hstrict, haux, hextra]
  let d := Real.sqrt (b*c) * Real.sqrt s
  have hd : 0 < d := by unfold d; positivity
  have hd2 : d^2 = b*c*s := by
    unfold d
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hs.le]
  have hy2 : y^2 < ((1+z)*d)^2 := by
    refine lt_of_le_of_lt hy ?_
    rw [mul_pow (1+z) d, hd2]
    linarith only [mul_lt_mul_of_pos_left hvar hc]
  refine ⟨y/d, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hd]
    apply (div_lt_iff₀ hd).mpr
    change |y| < (1+z)*d
    have hpos : 0 < (1+z)*d := by positivity
    apply lt_of_not_ge
    intro h
    have hsq := mul_self_le_mul_self hpos.le h
    rw [← sq, ← sq, sq_abs] at hsq
    exact hy2.not_ge hsq
  · rw [mul_assoc]
    exact (div_mul_cancel₀ y hd.ne').symm

theorem centered40 (A B D : Finset G) (hs : ∀ x : G, x ≠ 0 → repCount A A x ≤ 1) :
    let a := (A.card:ℝ)
    let b := (B.card:ℝ)
    let c := (D.card:ℝ)
    let N := (Fintype.card G:ℝ)
    ((∑ x ∈ D, r40 A B x) - a / N * b * c)^2 ≤
      c * (b*a + b*(b-1) - (a*b)^2 / N) := by
  intro a b c N
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos (α := G)
  let μ := a*b/N
  let f : G → ℝ := fun x => r40 A B x - μ
  have hsum : ∑ x ∈ D, f x = (∑ x ∈ D, r40 A B x) - a / N * b * c := by
    dsimp only [f, μ, c]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [← hsum]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∑ x : G, (f x)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun x _ _ => sq_nonneg _)
    _ = (∑ x : G, (r40 A B x)^2) - (a*b)^2/N := by
      simp only [f, sub_sq, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, total40, sum_const, card_univ, nsmul_eq_mul]
      change _ - 2 * (a*b) * μ + N * μ^2 = _
      unfold μ
      field_simp
      ring
    _ ≤ _ := by linarith only [show (∑ x : G, (r40 A B x)^2) ≤ b*a + b*(b-1) from moment40 A B hs]
     
theorem prove_claim_1 : Audit.A8666.claim_1 := by
  intro H _ _ _ A B D δ hs hδ
  have hn : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos (α := H)
  have hbound : 0 < 1 + (B.card : ℝ) / (Fintype.card H : ℝ) * max 0 δ := by positivity
  by_cases hb : B = ∅
  · subst B
    exact ⟨0, by rwa [abs_zero], by simp⟩
  by_cases hc : D = ∅
  · subst D
    exact ⟨0, by rwa [abs_zero], by simp⟩
  have bp : 0 < (B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr hb)
  have cp : 0 < (D.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr hc)
  have h := centered40 A B D hs
  dsimp only at h
  rw [restricted40] at h
  obtain ⟨θ, hθ, he⟩ := theta40 (Real.sqrt (Fintype.card H : ℝ)) A.card B.card D.card δ
    ((((B ×ˢ D).filter (fun p => p.1 + p.2 ∈ A)).card : ℝ) -
      (A.card : ℝ) / (Fintype.card H : ℝ) * B.card * D.card)
    (Real.sqrt_pos.2 hn) (by positivity) bp cp hδ (size40 A hs)
    (by rw [Real.sq_sqrt hn.le]; exact h)
  rw [Real.sq_sqrt hn.le] at hθ
  exact ⟨θ, hθ, by rw [add_comm]; exact sub_eq_iff_eq_add.mp he⟩

end Sub.S9267
