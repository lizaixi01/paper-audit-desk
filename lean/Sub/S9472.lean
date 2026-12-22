import Mathlib
import Audit.A7766

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9472

open Audit.A7766

instance aux7766_fact : Fact (Nat.Prime 2) := ⟨by norm_num⟩

noncomputable instance aux7766_fintype (m : ℕ) : Fintype (F2m m) :=
  Fintype.ofFinite (F2m m)

theorem aux7766_finrank (m : ℕ) (hm : m ≠ 0) :
    Module.finrank (ZMod 2) (F2m m) = m := by
  have h1 : 2 ^ Module.finrank (ZMod 2) (F2m m) = Fintype.card (F2m m) :=
    FiniteField.pow_finrank_eq_card 2 (F2m m)
  have h2 : Fintype.card (F2m m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m hm
  exact Nat.pow_right_injective (by norm_num) (h1.trans h2)

theorem aux7766_eps_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by
  revert s
  decide

theorem aux7766_eps_sum (m : ℕ) (s t : ZMod 2) :
    algebraMap (ZMod 2) (F2m m) s + algebraMap (ZMod 2) (F2m m) t = 0 ∨
    algebraMap (ZMod 2) (F2m m) s + algebraMap (ZMod 2) (F2m m) t = 1 := by
  rcases aux7766_eps_cases s with rfl | rfl <;>
    rcases aux7766_eps_cases t with rfl | rfl <;>
    simp only [map_zero, map_one, zero_add, add_zero] <;> grind

theorem aux7766_eps_pow (m i : ℕ) (s : ZMod 2) :
    (algebraMap (ZMod 2) (F2m m) s) ^ (2 ^ i) =
      algebraMap (ZMod 2) (F2m m) s := by
  rcases aux7766_eps_cases s with rfl | rfl <;> simp

theorem aux7766_eps_mul_self (m : ℕ) (s : ZMod 2) :
    algebraMap (ZMod 2) (F2m m) s * algebraMap (ZMod 2) (F2m m) s =
      algebraMap (ZMod 2) (F2m m) s := by
  rcases aux7766_eps_cases s with rfl | rfl <;> simp

theorem aux7766_tr_add (m : ℕ) (x y : F2m m) : tr2 (x + y) = tr2 x + tr2 y :=
  map_add _ _ _

theorem aux7766_tr_pow (m i : ℕ) (hm : m ≠ 0) (x : F2m m) :
    tr2 (x ^ (2 ^ i)) = tr2 x := by
  have key : ∀ z : F2m m, algebraMap (ZMod 2) (F2m m) (tr2 z) =
      ∑ j ∈ Finset.range m, z ^ (2 ^ j) := by
    intro z
    unfold tr2
    rw [FiniteField.algebraMap_trace_eq_sum_pow]
    simp [Nat.card_eq_fintype_card, aux7766_finrank m hm]
  apply (algebraMap (ZMod 2) (F2m m)).injective
  rw [key, ← aux7766_eps_pow m i (tr2 x), key x, sum_pow_char_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul, ← pow_mul, Nat.mul_comm (2 ^ i) (2 ^ j)]

theorem aux7766_tr_one (m : ℕ) (hm : m ≠ 0) (he : Even m) :
    tr2 (1 : F2m m) = 0 := by
  have h : tr2 (1 : F2m m) = Module.finrank (ZMod 2) (F2m m) • (1 : ZMod 2) := by
    rw [← map_one (algebraMap (ZMod 2) (F2m m))]
    exact Algebra.trace_algebraMap 1
  rw [h, aux7766_finrank m hm]
  obtain ⟨k, rfl⟩ := he
  simp only [add_smul]
  exact CharTwo.add_self_eq_zero _

theorem aux7766_tr_u (m i : ℕ) (hm : m ≠ 0) (he : Even m) (z : F2m m) :
    tr2 (z ^ (2 ^ i) + z + 1) = 0 := by
  rw [aux7766_tr_add, aux7766_tr_add, aux7766_tr_pow m i hm z,
    aux7766_tr_one m hm he]
  grind

theorem aux7766_pow_add_eps (m i : ℕ) (z : F2m m) (s : ZMod 2) :
    (z + algebraMap (ZMod 2) (F2m m) s) ^ (2 ^ i + 1) =
      z ^ (2 ^ i + 1) + (z ^ (2 ^ i) + z + 1) * algebraMap (ZMod 2) (F2m m) s := by
  have hq : (z + algebraMap (ZMod 2) (F2m m) s) ^ (2 ^ i) =
      z ^ (2 ^ i) + algebraMap (ZMod 2) (F2m m) s := by
    rw [add_pow_char_pow, aux7766_eps_pow]
  have he : algebraMap (ZMod 2) (F2m m) s * algebraMap (ZMod 2) (F2m m) s =
      algebraMap (ZMod 2) (F2m m) s := aux7766_eps_mul_self m s
  rw [pow_succ, pow_succ, hq]
  grind

theorem aux7766_pow_add_one (m i : ℕ) (z : F2m m) :
    (z + 1) ^ (2 ^ i + 1) = z ^ (2 ^ i + 1) + (z ^ (2 ^ i) + z + 1) := by
  have h := aux7766_pow_add_eps m i z 1
  simpa using h

noncomputable def aux7766_eps (m i : ℕ) (z : F2m m) : F2m m :=
  algebraMap (ZMod 2) (F2m m) (tr2 (z ^ (2 ^ i + 1)))

noncomputable def aux7766_fun (m i : ℕ) (z : F2m m) : F2m m :=
  z ^ (2 ^ i + 1) + (z ^ (2 ^ i) + z + 1) * aux7766_eps m i z

theorem aux7766_fun_eq (m i : ℕ) (z : F2m m) :
    aux7766_fun m i z = (z + aux7766_eps m i z) ^ (2 ^ i + 1) := by
  unfold aux7766_fun aux7766_eps
  rw [aux7766_pow_add_eps]

theorem aux7766_tr_fun (m i : ℕ) (hm : m ≠ 0) (he : Even m) (z : F2m m) :
    tr2 (aux7766_fun m i z) = tr2 (z ^ (2 ^ i + 1)) := by
  unfold aux7766_fun aux7766_eps
  rw [aux7766_tr_add]
  have h0 : tr2 ((z ^ (2 ^ i) + z + 1) *
      algebraMap (ZMod 2) (F2m m) (tr2 (z ^ (2 ^ i + 1)))) = 0 := by
    have hsmul : (z ^ (2 ^ i) + z + 1) *
        algebraMap (ZMod 2) (F2m m) (tr2 (z ^ (2 ^ i + 1))) =
        tr2 (z ^ (2 ^ i + 1)) • (z ^ (2 ^ i) + z + 1) := by
      rw [Algebra.smul_def, mul_comm]
    rw [hsmul]
    have htr : tr2 (tr2 (z ^ (2 ^ i + 1)) • (z ^ (2 ^ i) + z + 1)) =
        tr2 (z ^ (2 ^ i + 1)) • tr2 (z ^ (2 ^ i) + z + 1) := map_smul _ _ _
    rw [htr, aux7766_tr_u m i hm he z, smul_zero]
  rw [h0, add_zero]

theorem aux7766_eps_add_one (m i : ℕ) (hm : m ≠ 0) (he : Even m) (z : F2m m) :
    aux7766_eps m i (z + 1) = aux7766_eps m i z := by
  unfold aux7766_eps
  congr 1
  rw [aux7766_pow_add_one, aux7766_tr_add, aux7766_tr_u m i hm he z, add_zero]

theorem aux7766_eq_one_of_pow_sub_one (m i : ℕ) (hm : m ≠ 0)
    (hg : Nat.gcd m i = 1) (z : F2m m) (hz : z ≠ 0)
    (h : z ^ (2 ^ i - 1) = 1) : z = 1 := by
  have hcard : Fintype.card (F2m m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m hm
  have h2 : z ^ (2 ^ m - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one z hz
  have hdvd : orderOf z ∣ Nat.gcd (2 ^ i - 1) (2 ^ m - 1) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one h2)
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_comm i m, hg] at hdvd
  simpa using hdvd

theorem aux7766_fixed (m i : ℕ) (hm : m ≠ 0) (hg : Nat.gcd m i = 1)
    (z : F2m m) (h : z ^ (2 ^ i) = z) : z = 0 ∨ z = 1 := by
  rcases eq_or_ne z 0 with hz | hz
  · exact Or.inl hz
  right
  apply aux7766_eq_one_of_pow_sub_one m i hm hg z hz
  have hq : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
  have hmul : z ^ (2 ^ i - 1) * z = 1 * z := by
    rw [← pow_succ, Nat.sub_add_cancel hq, h, one_mul]
  exact mul_right_cancel₀ hz hmul

theorem aux7766_cross (m i : ℕ) (hm : m ≠ 0) (hg : Nat.gcd m i = 1)
    (p r : F2m m) (h : p * r ^ (2 ^ i) + p ^ (2 ^ i) * r = 0) :
    p = 0 ∨ r = 0 ∨ p = r := by
  rcases eq_or_ne p 0 with hp | hp
  · exact Or.inl hp
  rcases eq_or_ne r 0 with hr | hr
  · exact Or.inr (Or.inl hr)
  right
  right
  have heq : p * r ^ (2 ^ i) = p ^ (2 ^ i) * r := by grind
  have hq : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
  have hpow : (p / r) ^ (2 ^ i - 1) = 1 := by
    have hpr : r ^ (2 ^ i - 1) = p ^ (2 ^ i - 1) := by
      apply mul_left_cancel₀ (a := p * r) (mul_ne_zero hp hr)
      calc (p * r) * r ^ (2 ^ i - 1) = p * r ^ (2 ^ i) := by
            rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hq]
        _ = p ^ (2 ^ i) * r := heq
        _ = (p * r) * p ^ (2 ^ i - 1) := by
            rw [mul_comm p r, mul_assoc, ← pow_succ', Nat.sub_add_cancel hq,
              mul_comm]
    rw [div_pow, ← hpr, div_self (pow_ne_zero _ hr)]
  have h1 : p / r = 1 :=
    aux7766_eq_one_of_pow_sub_one m i hm hg (p / r) (div_ne_zero hp hr) hpow
  exact (div_eq_one_iff_eq hr).mp h1

theorem aux7766_second (m i : ℕ) (z p r : F2m m) :
    (z + p + r) ^ (2 ^ i + 1) + (z + p) ^ (2 ^ i + 1) +
        (z + r) ^ (2 ^ i + 1) + z ^ (2 ^ i + 1) =
      p * r ^ (2 ^ i) + p ^ (2 ^ i) * r := by
  have h1 : (z + p + r) ^ (2 ^ i) = z ^ (2 ^ i) + p ^ (2 ^ i) + r ^ (2 ^ i) := by
    rw [add_pow_char_pow, add_pow_char_pow]
  have h2 : (z + p) ^ (2 ^ i) = z ^ (2 ^ i) + p ^ (2 ^ i) :=
    add_pow_char_pow z p 2 i
  have h3 : (z + r) ^ (2 ^ i) = z ^ (2 ^ i) + r ^ (2 ^ i) :=
    add_pow_char_pow z r 2 i
  rw [pow_succ, pow_succ, pow_succ, pow_succ, h1, h2, h3]
  grind

theorem aux7766_deriv_one (m i : ℕ) (hm : m ≠ 0) (he : Even m) (x : F2m m) :
    aux7766_fun m i (x + 1) + aux7766_fun m i x =
      (x + aux7766_eps m i x) ^ (2 ^ i) + (x + aux7766_eps m i x) + 1 := by
  rw [aux7766_fun_eq, aux7766_fun_eq, aux7766_eps_add_one m i hm he x]
  have harg : x + 1 + aux7766_eps m i x = (x + aux7766_eps m i x) + 1 := by grind
  rw [harg, aux7766_pow_add_one]
  grind

theorem aux7766_no_collision_one (m i : ℕ) (hm : m ≠ 0) (he : Even m)
    (hg : Nat.gcd m i = 1) (b x : F2m m) (hb : b ≠ 0) (hb1 : b ≠ 1) :
    aux7766_fun m i (x + 1) + aux7766_fun m i x ≠
      aux7766_fun m i (x + b + 1) + aux7766_fun m i (x + b) := by
  intro hEq
  rw [aux7766_deriv_one m i hm he x, aux7766_deriv_one m i hm he (x + b)] at hEq
  set X := x + aux7766_eps m i x with hX
  set Y := x + b + aux7766_eps m i (x + b) with hY
  have hsum : (X + Y) ^ (2 ^ i) + (X + Y) = 0 := by
    rw [add_pow_char_pow]
    grind
  have hfixed : (X + Y) ^ (2 ^ i) = X + Y := by grind
  rcases aux7766_fixed m i hm hg (X + Y) hfixed with hv | hv
  · have hδ := aux7766_eps_sum m (tr2 (x ^ (2 ^ i + 1)))
      (tr2 ((x + b) ^ (2 ^ i + 1)))
    unfold aux7766_eps at hX hY
    rcases hδ with hδ | hδ <;> grind
  · have hδ := aux7766_eps_sum m (tr2 (x ^ (2 ^ i + 1)))
      (tr2 ((x + b) ^ (2 ^ i + 1)))
    unfold aux7766_eps at hX hY
    rcases hδ with hδ | hδ <;> grind

theorem aux7766_no_collision (m i : ℕ) (hm : m ≠ 0) (he : Even m)
    (hg : Nat.gcd m i = 1) (a b x : F2m m) (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : b ≠ a) :
    aux7766_fun m i (x + a) + aux7766_fun m i x ≠
      aux7766_fun m i (x + b + a) + aux7766_fun m i (x + b) := by
  intro hEq
  rcases eq_or_ne a 1 with rfl | ha1
  · exact aux7766_no_collision_one m i hm he hg b x hb hba hEq
  rcases eq_or_ne b 1 with rfl | hb1
  · apply aux7766_no_collision_one m i hm he hg a x ha ha1
    grind
  rcases eq_or_ne (a + b) 1 with hab | hab
  · apply aux7766_no_collision_one m i hm he hg a x ha ha1
    grind
  set X1 := x + aux7766_eps m i x with hX1
  set X2 := x + a + aux7766_eps m i (x + a) with hX2
  set X3 := x + b + aux7766_eps m i (x + b) with hX3
  set X4 := x + b + a + aux7766_eps m i (x + b + a) with hX4
  have hF : X2 ^ (2 ^ i + 1) + X1 ^ (2 ^ i + 1) =
      X4 ^ (2 ^ i + 1) + X3 ^ (2 ^ i + 1) := by
    have e1 : aux7766_fun m i (x + a) = X2 ^ (2 ^ i + 1) := aux7766_fun_eq m i _
    have e2 : aux7766_fun m i x = X1 ^ (2 ^ i + 1) := aux7766_fun_eq m i _
    have e3 : aux7766_fun m i (x + b + a) = X4 ^ (2 ^ i + 1) :=
      aux7766_fun_eq m i _
    have e4 : aux7766_fun m i (x + b) = X3 ^ (2 ^ i + 1) := aux7766_fun_eq m i _
    rw [e1, e2, e3, e4] at hEq
    exact hEq
  have htr : tr2 ((x + a) ^ (2 ^ i + 1)) + tr2 (x ^ (2 ^ i + 1)) =
      tr2 ((x + b + a) ^ (2 ^ i + 1)) + tr2 ((x + b) ^ (2 ^ i + 1)) := by
    have h := congrArg tr2 hEq
    rw [aux7766_tr_add, aux7766_tr_add, aux7766_tr_fun m i hm he,
      aux7766_tr_fun m i hm he, aux7766_tr_fun m i hm he,
      aux7766_tr_fun m i hm he] at h
    exact h
  have hsumX : X1 + X2 + X3 + X4 = 0 := by
    have hscalar : tr2 (x ^ (2 ^ i + 1)) + tr2 ((x + a) ^ (2 ^ i + 1)) +
        tr2 ((x + b) ^ (2 ^ i + 1)) + tr2 ((x + b + a) ^ (2 ^ i + 1)) = 0 := by
      grind
    have heps : aux7766_eps m i x + aux7766_eps m i (x + a) +
        aux7766_eps m i (x + b) + aux7766_eps m i (x + b + a) = 0 := by
      unfold aux7766_eps
      rw [← map_add, ← map_add, ← map_add, hscalar, map_zero]
    grind
  have hX4eq : X4 = X1 + X2 + X3 := by grind
  have hsecond := aux7766_second m i X1 (X1 + X2) (X1 + X3)
  have hz1 : X1 + (X1 + X2) = X2 := by grind
  have hz2 : X1 + (X1 + X3) = X3 := by grind
  have hz3 : X1 + (X1 + X2) + (X1 + X3) = X4 := by grind
  rw [hz3, hz1, hz2] at hsecond
  have hcross : (X1 + X2) * (X1 + X3) ^ (2 ^ i) +
      (X1 + X2) ^ (2 ^ i) * (X1 + X3) = 0 := by grind
  rcases aux7766_cross m i hm hg (X1 + X2) (X1 + X3) hcross with hp | hr | hpr
  · have hδ := aux7766_eps_sum m (tr2 (x ^ (2 ^ i + 1)))
      (tr2 ((x + a) ^ (2 ^ i + 1)))
    unfold aux7766_eps at hX1 hX2
    rcases hδ with hδ | hδ <;> grind
  · have hδ := aux7766_eps_sum m (tr2 (x ^ (2 ^ i + 1)))
      (tr2 ((x + b) ^ (2 ^ i + 1)))
    unfold aux7766_eps at hX1 hX3
    rcases hδ with hδ | hδ <;> grind
  · have hδ := aux7766_eps_sum m (tr2 ((x + a) ^ (2 ^ i + 1)))
      (tr2 ((x + b) ^ (2 ^ i + 1)))
    unfold aux7766_eps at hX1 hX2 hX3
    have hab0 : a + b ≠ 0 := by grind
    rcases hδ with hδ | hδ <;> grind

theorem prove_claim_1 : claim_1 := by
  intro m i hm4 he hg a ha y
  have hm : m ≠ 0 := by omega
  show Nat.card {x : F2m m // aux7766_fun m i (x + a) + aux7766_fun m i x = y} = 0 ∨
    Nat.card {x : F2m m // aux7766_fun m i (x + a) + aux7766_fun m i x = y} = 2
  rcases Classical.em (∃ x0 : F2m m,
      aux7766_fun m i (x0 + a) + aux7766_fun m i x0 = y) with ⟨x0, hx0⟩ | hnone
  · right
    have hx0a : aux7766_fun m i (x0 + a + a) + aux7766_fun m i (x0 + a) = y := by
      have harg : x0 + a + a = x0 := by grind
      rw [harg]
      grind
    rw [Nat.card_eq_two_iff]
    refine ⟨⟨x0, hx0⟩, ⟨x0 + a, hx0a⟩, ?_, ?_⟩
    · intro hcon
      apply ha
      have hval : x0 = x0 + a := congrArg Subtype.val hcon
      grind
    · ext ⟨x, hx⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]
      have hxcase : x = x0 ∨ x = x0 + a := by
        rcases eq_or_ne (x + x0) 0 with hb | hb
        · left
          grind
        rcases eq_or_ne (x + x0) a with hba | hba
        · right
          grind
        exfalso
        have hcol := aux7766_no_collision m i hm he hg a (x + x0) x0 ha hb hba
        apply hcol
        have e1 : x0 + (x + x0) = x := by grind
        have e2 : x0 + (x + x0) + a = x + a := by grind
        rw [e2, e1, hx, hx0]
      rcases hxcase with rfl | rfl
      · left
        rfl
      · right
        rfl
  · left
    rw [Nat.card_eq_zero]
    left
    exact ⟨fun ⟨x, hx⟩ => hnone ⟨x, hx⟩⟩

end Sub.S9472
